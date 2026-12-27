import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s33957 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6198817656675055681552) (lf 90117) (lf 90117)) (node (lf 33538661834789) (lf 8043708259921224646714) (lf 33538661834789) (lf 33538661834789)) (node (lf 130856783577295) (lf 1157562558757945448) (lf 130856783577295) (lf 130856783577295)) (node (lf 69276749652014) (lf 8707601877799440515098) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 12147990681) (lf 8043492070646436053020) (lf 12147990681) (lf 12147990681)) (node (lf 67624059232283) (lf 141303082745889) (lf 67624059232283) (lf 67624059232283)) (node (lf 5839151127) (lf 1098955282677284876) (lf 5839151127) (lf 5839151127)) (node (lf 66528440393833) (lf 7231925407792333471780) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 34636696870927) (lf 9371783745845017919518) (lf 34636696870927) (lf 34636696870927)) (node (lf 516129) (lf 137449758998542) (lf 516129) (lf 516129)) (node (lf 9224371956933029675210) (lf 90162503909390) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204310388927) (lf 1062964968028782630) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3020201997) (lf 9371765739143089799212) (lf 3020201997) (lf 3020201997)) (node (lf 50033081278475) (lf 1157540563961659428) (lf 50033081278475) (lf 50033081278475)) (node (lf 1826977) (lf 84664945688598) (lf 1826977) (lf 1826977)) (node (lf 3547567) (lf 9076861041537218084932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109962438312080) (lf 9298077826646756917264) (lf 109962438312080) (lf 109962438312080)) (node (lf 12685058213) (lf 8855365006862502707272) (lf 12685058213) (lf 12685058213)) (node (lf 14027448465) (lf 738667307118739468) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991998988336) (lf 7453286331179692605466) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47282624118807) (lf 6863008536317934354460) (lf 47282624118807) (lf 47282624118807)) (node (lf 138001260109979) (lf 88520081588236) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973401625) (lf 9224254819355742208012) (lf 5973401625) (lf 5973401625)) (node (lf 2056315) (lf 9224254832549881741348) (lf 2056315) (lf 2056315))) (node (node (lf 270353) (lf 9372080983420424912926) (lf 270353) (lf 270353)) (node (lf 1548473) (lf 134151224066070) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 129749620146190) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 1126034055449444390) (lf 3482023) (lf 3482023))) (node (node (lf 1433647) (lf 9150548925446248644652) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 127552006717478) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941701) (lf 1071946878649925654) (lf 1941701) (lf 1941701)) (node (lf 3408225) (lf 9224471026222716846154) (lf 3408225) (lf 3408225)))) (node (node (node (lf 42333143965709) (lf 7379409281792660979736) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407855638) (lf 9371900864724097204300) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14631485651) (lf 945832893064855564) (lf 14631485651) (lf 14631485651)) (node (lf 68177774944340) (lf 8707773014585280905242) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 50031738707979) (lf 8043708243428550230044) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107741) (lf 17247158286) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 8781713105571002810380) (lf 16711884953) (lf 16711884953)) (node (lf 139654822838458) (lf 8781713118765142343716) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 12148088997) (lf 9150503887250951602216) (lf 12148088997) (lf 12148088997)) (node (lf 46184589230149) (lf 1157532866709061658) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376054815) (lf 1062957271447273486) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 8560235103986494619698) (lf 3375389) (lf 3375389))) (node (node (lf 15973466287) (lf 9371846805035894243374) (lf 15973466287) (lf 15973466287)) (node (lf 121509793849485) (lf 1157536168062566468) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175145129) (lf 945853783786012694) (lf 16175145129) (lf 16175145129)) (lf 3449251))) (node (node (node (lf 43433863553039) (lf 8043618169236979400728) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825541145) (lf 9298276022413756923988) (lf 3825541145) (lf 3825541145)) (node (lf 14832804051) (lf 7231862344203410636812) (lf 14832804051) (lf 14832804051)) (node (lf 66528440148023) (lf 8781713113267584204826) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 51129237069837) (lf 7600842271570151194654) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228309023) (lf 111059332055054) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439179) (lf 130849265860622) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104127525053) (lf 909834881834975270) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10920940896786848227364) (lf 6862972516317008347180) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 5436416069) (lf 1157559254988521498) (lf 5436416069) (lf 5436416069)) (node (lf 778321) (lf 1108000964973576206) (lf 778321) (lf 778321)) (node (lf 3506479) (lf 9002920942854914785348) (lf 3506479) (lf 3506479))) (node (node (lf 11879686289) (lf 9372026952319524274228) (lf 11879686289) (lf 11879686289)) (node (lf 5436465167) (lf 1157555959674814538) (lf 5436465167) (lf 5436465167)) (node (lf 68177036410924) (lf 1107996566926999574) (lf 68177036410924) (lf 68177036410924)) (lf 3506559)))) (node (node (node (node (lf 4630814725) (lf 6862900443329807499280) (lf 4630814725) (lf 4630814725)) (node (lf 64325524299813) (lf 8043744288718243676218) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465225) (lf 1126029660020228204) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735727) (lf 9224110711864247484442) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12080873624) (lf 9371657643955939688476) (lf 12080873624) (lf 12080873624)) (node (lf 67624193450011) (lf 76968028651532) (lf 67624193450011) (lf 67624193450011)) (node (lf 7986667543) (lf 7453286323483111211020) (lf 7986667543) (lf 7986667543)) (node (lf 113643749955258445950943320) (lf 8707664933691781955620) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86441664369572614550798358) (lf 8043699237328807100446) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499745) (lf 2550407190) (lf 499745) (lf 499745)) (node (lf 1810525) (lf 945846087204503566) (lf 1810525) (lf 1810525)) (node (lf 9445881518900173848766) (lf 1126015363751493670) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 90673421238059478307602444) (lf 7527172396562072010796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 49483258355722) (lf 1157555957124677668) (lf 49483258355722) (lf 49483258355722)) (node (lf 1810593) (lf 945840589646282774) (lf 1810593) (lf 1810593)) (node (lf 3490125) (lf 8560235117180634153034) (lf 3490125) (lf 3490125)))) (node (node (node (lf 5033271307) (lf 9372080975723843518480) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 9150539933640156676168) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 909804095508955148) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107217) (lf 9002812833374113513498) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028833030774806) (lf 7527109337371195686940) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1126004373065261210) (lf 882782501436162060) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901705) (lf 8781559983183671934988) (lf 8120901705) (lf 8120901705)) (node (lf 69827243499579) (lf 9002920925262728740900) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319057) (lf 7379481348182792060968) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 738675003700289562) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 137447141064718) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 8560172053591711318066) (lf 3375377) (lf 3375377))) (node (node (lf 3154436111) (lf 9372026947921477763116) (lf 3154436111) (lf 3154436111)) (node (lf 59929625468997) (lf 130849265991713) (lf 59929625468997) (lf 59929625468997)) (node (lf 1613989) (lf 97859890626582) (lf 1613989) (lf 1613989)) (node (lf 3514795) (lf 9076861049233799479378) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2804103272981491433476) (lf 6862963498122637312024) (lf 2804103272981491433476) (lf 2804103272981491433476)) (node (lf 104465954169010) (lf 9298276018015710412876) (lf 104465954169010) (lf 104465954169010)) (node (lf 64327672045651) (lf 6051225687487578062860) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028053) (lf 9224281848650087874586) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 405355854314037258) (lf 9150566931048665137180) (lf 405355854314037258) (lf 405355854314037258)) (node (lf 16980091067) (lf 90168610816014) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978075) (lf 9003083041655174840332) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084797) (lf 9003083054849314373668) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 29689901285415) (lf 9150512894450206359592) (lf 29689901285415) (lf 29689901285415)) (node (lf 117111747322053) (lf 945840589646340122) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 1126007667169984526) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 9076743938051301589042) (lf 3490077) (lf 3490077))) (node (node (lf 7583703087) (lf 8855392014166615818286) (lf 7583703087) (lf 7583703087)) (node (lf 121509793800333) (lf 1062957275004371012) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803241) (lf 1098976173398310934) (lf 136905372803241) (lf 136905372803241)) (lf 3375485))) (node (node (node (lf 351306060776202250) (lf 9372080980121890029592) (lf 351306060776202250) (lf 351306060776202250)) (node (lf 12416639145) (lf 9372081014206750490710) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 8707601870102859120652) (lf 14564368581) (lf 14564368581)) (node (lf 65978684325942) (lf 9224470999834437779482) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 10478164998020239958028) (lf 6863008537417445982238) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341855) (lf 141301337702414) (lf 8523341855) (lf 8523341855)) (node (lf 121510733373595) (lf 738675003700232206) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513899808129212) (lf 1071964470836232230) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15637881001) (lf 9371729710346070769708) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 90162503909409) (lf 7047159881) (lf 7047159881)) (node (lf 761937) (lf 1099005860212703246) (lf 761937) (lf 761937)) (node (lf 3359031) (lf 8707809066472044118084) (lf 3359031) (lf 3359031))) (node (node (lf 1466419) (lf 9297996782744185028662) (lf 1466419) (lf 1466419)) (node (lf 61029271330891) (lf 1044950569250865185) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104396091565) (lf 1126015363751493654) (lf 139104396091565) (lf 139104396091565)) (lf 6346364587667236257808)))) (node (node (node (node (lf 1646737) (lf 8043492064049366286352) (lf 1646737) (lf 1646737)) (node (lf 12416622771) (lf 9371927876426256826426) (lf 12416622771) (lf 12416622771)) (node (lf 7583965261) (lf 1126030759531855982) (lf 7583965261) (lf 7583965261)) (node (lf 139654084812974) (lf 945840589646381082) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 116560313417880) (lf 6862963500321660567580) (lf 116560313417880) (lf 116560313417880)) (node (lf 8254873627) (lf 88520081457164) (lf 8254873627) (lf 8254873627)) (node (lf 1108007568621101266) (lf 9224173754562449391628) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775554793) (lf 9224173767756588924964) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 122056529404058) (lf 8043735266125826129950) (lf 122056529404058) (lf 122056529404058)) (node (lf 401441) (lf 141300800765974) (lf 401441) (lf 401441)) (node (lf 6241869853) (lf 1098968476816801806) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 1108013059601661990) (lf 1056889) (lf 1056889))) (node (node (lf 130303739076749) (lf 9150503889449974857772) (lf 130303739076749) (lf 130303739076749)) (node (lf 13826097355) (lf 1157562554194542628) (lf 13826097355) (lf 13826097355)) (node (lf 2105553) (lf 1125984577425457174) (lf 2105553) (lf 2105553)) (node (lf 3424597) (lf 9224317903835385970762) (lf 3424597) (lf 3424597)))) (node (node (node (lf 221195) (lf 7600761203478323494936) (lf 221195) (lf 221195)) (node (lf 65424767508503) (lf 9298239987019668127816) (lf 65424767508503) (lf 65424767508503)) (node (lf 50033618231379) (lf 1071933684510212108) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818464107209818288) (lf 8560172040397571784730) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1269787) (lf 8043618171436002656284) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 945844441829752844) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 8560235083095773691916) (lf 14564384969) (lf 14564384969)) (node (lf 69277487677498) (lf 8707809048879858073636) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 29139809902597) (lf 8043618178033072422952) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105521) (lf 84664945745946) (lf 2105521) (lf 2105521)) (node (lf 16980353181) (lf 1044932977064558606) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 9224254840246463135794) (lf 3490065) (lf 3490065))) (node (node (lf 61027123585063) (lf 7600896323561772761134) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947084) (lf 882803388063301665) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642281) (lf 127550328455190) (lf 66528037642281) (lf 66528037642281)) (node (lf 3441009) (lf 9076861061328427384936) (lf 3441009) (lf 3441009)))) (node (node (node (lf 112711552966797) (lf 9371720692151699734552) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252682399922) (lf 9150666037728258162766) (lf 135252682399922) (lf 135252682399922)) (node (lf 12544200349672429731908) (lf 7748326142271943819276) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905641074869) (lf 9002956948562189631514) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073901723) (lf 9372062967922403770396) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 97867339808782) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 90162369576974) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658288700) (lf 909824986230177830) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1384489) (lf 9298140890235679752232) (lf 1384489) (lf 1384489)) (node (lf 116561924391109) (lf 1044919782924886042) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038159) (lf 1071967769371164686) (lf 14967038159) (lf 14967038159)) (node (lf 3440927) (lf 9003056040948131495986) (lf 3440927) (lf 3440927))) (node (node (lf 3288670225) (lf 9372062977818008420398) (lf 3288670225) (lf 3288670225)) (node (lf 8117504253868195217548) (lf 1098986072023400516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1044942872669356054) (lf 1941613) (lf 1941613)) (lf 3473789))) (node (node (node (lf 82209907429036952849072140) (lf 6641539521041959993372) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 9372063002007264231514) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 9224110704167666089996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775308983) (lf 909817289648685092) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 121506572230797) (lf 7527109338470707314718) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 141302814277646) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066907) (lf 909811792090447886) (lf 122610245066907) (lf 122610245066907)) (node (lf 69826975227999) (lf 945866977925742630) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3959791627) (lf 7527082324569524437036) (lf 3959791627) (lf 3959791627)) (node (lf 14564270277) (lf 882795697723179044) (lf 14564270277) (lf 14564270277)) (node (lf 729121) (lf 1099008059235991566) (lf 729121) (lf 729121)) (node (lf 3506491) (lf 9224317900536851087428) (lf 3506491) (lf 3506491))) (node (node (lf 3892756531) (lf 9371900852629469298742) (lf 3892756531) (lf 3892756531)) (node (lf 7449731087) (lf 1157559258746617938) (lf 7449731087) (lf 7449731087)) (node (lf 15906480301) (lf 1071986461069115414) (lf 15906480301) (lf 15906480301)) (lf 8043465042451602014224)))) (node (node (node (node (lf 11342651537) (lf 6862963493724590800912) (lf 11342651537) (lf 11342651537)) (node (lf 134702322573477) (lf 9372062984415078187066) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965201) (lf 1126035157578367094) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 1098962979258679322) (lf 1974385) (lf 1974385))) (node (node (lf 47832447049751) (lf 6862972507520915324956) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001394393243) (lf 1157509776025010188) (lf 138001394393243) (lf 138001394393243)) (node (lf 1777753) (lf 8707745985290935238668) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 8707745998485074772004) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1318945) (lf 9298140884738121613342) (lf 1318945) (lf 1318945)) (node (lf 1564857) (lf 129753177489430) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 107756703236110) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 1108015258624950310) (lf 2105593) (lf 2105593))) (node (node (lf 1062946280693858444) (lf 9298086849239174463532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388921925) (lf 111055640772641) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007273) (lf 909817289648668694) (lf 2007273) (lf 2007273)) (node (lf 3391835) (lf 9076843030437243453514) (lf 3391835) (lf 3391835)))) (node (node (node (lf 42333143932939) (lf 6346391613663047041048) (lf 42333143932939) (lf 42333143932939)) (node (lf 65424633258023) (lf 9372081006510169096264) (lf 65424633258023) (lf 65424633258023)) (node (lf 6040502355) (lf 738667307118805004) (lf 6040502355) (lf 6040502355)) (node (lf 68727597867093) (lf 9076680874462378754074) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738724379) (lf 9371783744745506291740) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 1098966829160628236) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 9224317869750525509644) (lf 16711885013) (lf 16711885013)) (node (lf 139654890217690) (lf 9224317882944665042980) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 28589986979844) (lf 7822320299542938452008) (lf 28589986979844) (lf 28589986979844)) (node (lf 46734412161093) (lf 1157522971104264218) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604059) (lf 1125997771565187086) (lf 8523604059) (lf 8523604059)) (node (lf 3424537) (lf 8781560004074392862770) (lf 3424537) (lf 3424537))) (node (node (lf 130854635831471) (lf 9371783754641110941742) (lf 130854635831471) (lf 130854635831471)) (node (lf 114912724082829) (lf 1157559256599134258) (lf 114912724082829) (lf 114912724082829)) (node (lf 65978214719528) (lf 135247849373718) (lf 65978214719528) (lf 65978214719528)) (lf 3539313))) (node (node (node (lf 112161730035853) (lf 9371765728147973521432) (lf 112161730035853) (lf 112161730035853)) (node (lf 8120639543) (lf 9372081009808703979598) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771155) (lf 9002704739286475030540) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135043461982617780) (lf 8781695098869074690074) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 119859250954395) (lf 6862963501421172195358) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341807) (lf 107760797122574) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 111055640641550) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245757) (lf 1071954575231434790) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57727649128487) (lf 9298275998224501112872) (lf 57727649128487) (lf 57727649128487)) (node (lf 639048) (lf 1157554856941944858) (lf 639048) (lf 639048)) (node (lf 14966972575) (lf 1044950569250865166) (lf 14966972575) (lf 14966972575)) (node (lf 3424553) (lf 7748542345840383574084) (lf 3424553) (lf 3424553))) (node (node (lf 11879702697) (lf 8855355988668131672116) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898083468) (lf 1157562556342026308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 1044946171204288534) (lf 68726792233005) (lf 68726792233005)) (lf 3383707))) (node (node (node (lf 14026940557) (lf 7526983236581629083676) (lf 14026940557) (lf 14026940557)) (node (lf 1531963) (lf 9372081032898448162936) (lf 1531963) (lf 1531963)) (node (lf 7986683991) (lf 945832893064986636) (lf 7986683991) (lf 7986683991)) (node (lf 1144050661371592886) (lf 1071946878649942052) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1302559) (lf 8043618172535514284062) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 141303216979982) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855819) (lf 1071941381091704846) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711701987074490430) (lf 1098989367538040870) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3892674570) (lf 8043591158634331406380) (lf 3892674570) (lf 3892674570)) (node (lf 1663051) (lf 909817293339967524) (lf 1663051) (lf 1663051)) (node (lf 1827037) (lf 1108016358136594446) (lf 1827037) (lf 1827037)) (node (lf 3440961) (lf 9076843027138708570180) (lf 3440961) (lf 3440961))) (node (node (lf 12483723443) (lf 9372080996614564446262) (lf 12483723443) (lf 12483723443)) (node (lf 1071978771065200842) (lf 1157555961688080488) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 69826572574799) (lf 7231862351899992031258) (lf 69826572574799) (lf 69826572574799)) (lf 7379400270195359711248))))) (node (node (node (node (node (lf 81924) (lf 6346391609265000529936) (lf 81924) (lf 81924)) (node (lf 64325524299827) (lf 8855364999165921312826) (lf 64325524299827) (lf 64325524299827)) (node (lf 130856783569098) (lf 1157555961956515948) (lf 130856783569098) (lf 130856783569098)) (node (lf 61580100878382) (lf 8781388854094412939290) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 14295474329) (lf 8855148809891132719132) (lf 14295474329) (lf 14295474329)) (node (lf 4228341811) (lf 141303619682337) (lf 4228341811) (lf 4228341811)) (node (lf 65426781003799) (lf 1107962482066243596) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393817) (lf 7453286336677250744356) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 52228882915343) (lf 8043681222930297585694) (lf 52228882915343) (lf 52228882915343)) (node (lf 1056831) (lf 88521021014038) (lf 1056831) (lf 1056831)) (node (lf 8191345281055680184474) (lf 801730896981164046) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445881521099734106334) (lf 1071972167417741350) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7315234853) (lf 7527109346167288709164) (lf 7315234853) (lf 7315234853)) (node (lf 49483258363979) (lf 1157552658589745188) (lf 49483258363979) (lf 49483258363979)) (node (lf 1810649) (lf 801725399422943254) (lf 1810649) (lf 1810649)) (node (lf 3457353) (lf 9224434994127162933316) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1006739467) (lf 9371864802941729341456) (lf 1006739467) (lf 1006739467)) (node (lf 16443220149) (lf 9150512912042392404040) (lf 16443220149) (lf 16443220149)) (node (lf 14027432137) (lf 76968364195852) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991730552880) (lf 7748434236359582302234) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1253401) (lf 8043600157037493141532) (lf 1253401) (lf 1253401)) (node (lf 855787295844221082) (lf 801729253753634828) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5973385289) (lf 7748542315054057996300) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979483) (lf 7748542328248197529636) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319071) (lf 6641602578033813061672) (lf 1319071) (lf 1319071)) (node (lf 1548465) (lf 141303619682326) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 130849265991694) (lf 16980353243) (lf 16980353243)) (node (lf 3490053) (lf 1126035154961088550) (lf 3490053) (lf 3490053))) (node (node (lf 3288719399) (lf 9298122878036193493036) (lf 3288719399) (lf 3288719399)) (node (lf 59929625469003) (lf 141302814277670) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941669) (lf 1098968476816801814) (lf 1941669) (lf 1941669)) (node (lf 3440993) (lf 8707908153360427843666) (lf 3440993) (lf 3440993)))) (node (node (node (lf 42334217707533) (lf 8043492068447412797464) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407757334) (lf 9150666036628746534988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1744981) (lf 1044912086343401484) (lf 1744981) (lf 1744981)) (node (lf 68177774944308) (lf 8781559990880253329434) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 261225272941174794) (lf 8043735265026314502172) (lf 261225272941174794) (lf 261225272941174794)) (node (lf 12685107381) (lf 88521021014030) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 9003074034455920082956) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 9003074047650059616292) (lf 2072701) (lf 2072701))) (node (node (lf 12148121765) (lf 9298077839840896450600) (lf 12148121765) (lf 12148121765)) (node (lf 41786274258948) (lf 909811792090505242) (lf 41786274258948) (lf 41786274258948)) (node (lf 8523604047) (lf 1071964470836232206) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 8707809056576439468082) (lf 3391773) (lf 3391773))) (node (node (lf 3288719405) (lf 8855355985369596788782) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871693) (lf 945863684692525124) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016073) (lf 1044932977064558614) (lf 16712016073) (lf 16712016073)) (lf 3473785))) (node (node (node (lf 43433863667727) (lf 9371864807339775852568) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 9150666042126304673878) (lf 8120639529) (lf 8120639529)) (node (lf 134704470319301) (lf 7453223273088327909388) (lf 134704470319301) (lf 134704470319301)) (node (lf 69277286588502) (lf 9224434971037418749978) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 10478020867438799962124) (lf 8043564129339985739806) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8523341879) (lf 141300800765966) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139091) (lf 134148203397134) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345131228) (lf 945863679390810150) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11879653541) (lf 7600842279266732589100) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 1157560354500165658) (lf 5973286981) (lf 5973286981)) (node (lf 1056863) (lf 1126015363751493646) (lf 1056863) (lf 1056863)) (node (lf 3375413) (lf 9076707919149887209540) (lf 3375413) (lf 3375413))) (node (node (lf 16174686381) (lf 9372062981116543303732) (lf 16174686381) (lf 16174686381)) (node (lf 6375989323) (lf 1157559258209747018) (lf 6375989323) (lf 6375989323)) (node (lf 16980517101) (lf 1126010965704917014) (lf 16980517101) (lf 16980517101)) (lf 3539327)))) (node (node (node (node (lf 1170973288927690757) (lf 7379409277394614468624) (lf 1170973288927690757) (lf 1170973288927690757)) (node (lf 11363716799950966136882) (lf 8855419042361449857082) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965263) (lf 1157562559026380908) (lf 7583965263) (lf 7583965263)) (node (lf 132507191861423) (lf 801725399423041562) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14228357272) (lf 6862945485923151052828) (lf 14228357272) (lf 14228357272)) (node (lf 3959840795) (lf 88520081391628) (lf 3959840795) (lf 3959840795)) (node (lf 103367511432038939215151126) (lf 7748434228663000907788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 8781451909986754379812) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550798350) (lf 9298077834343338311710) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466993) (lf 8657354774) (lf 466993) (lf 466993)) (node (lf 6241869909) (lf 1044925280483049486) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 1062977062656868390) (lf 2105473) (lf 2105473))) (node (node (lf 97318390243469) (lf 7896107278036934131756) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 1157559255659610148) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777873) (lf 1044919782924828694) (lf 1777873) (lf 1777873)) (node (lf 3539277) (lf 8707809069770579001418) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1812062219) (lf 5829873772398985314328) (lf 1812062219) (lf 1812062219)) (node (lf 31339772796967) (lf 9298113886230101524552) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027399313) (lf 945832893064790028) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074449) (lf 9076599809669085937690) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261056277933719577) (lf 7600896313666168111132) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1126003273486450842) (lf 1157532865769537548) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 5973286937) (lf 9002920912068589207564) (lf 5973286937) (lf 5973286937)) (node (lf 69277555056730) (lf 9076707901557701165092) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 1351717) (lf 8855220874082240544808) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 738678859909857306) (lf 1515681) (lf 1515681)) (node (lf 14832803997) (lf 882803388063301646) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 8707746006181656166450) (lf 3408145) (lf 3408145))) (node (node (lf 7449468967) (lf 9298276000423524368428) (lf 7449468967) (lf 7449468967)) (node (lf 59928551661581) (lf 134148203528225) (lf 59928551661581) (lf 59928551661581)) (node (lf 1099008067021340836) (lf 107756703236118) (lf 1099008067021340836) (lf 1099008067021340836)) (node (lf 3539297) (lf 9224435001823744327762) (lf 3539297) (lf 3539297)))) (node (node (node (lf 95118293082253) (lf 7822194189957278826520) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974287311026) (lf 9372062994310682837068) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 64327135158341) (lf 693631310979350540) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 8560235090792355086362) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102815008792731) (lf 9298140883638609985564) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058221) (lf 2550407182) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905995) (lf 9076870017950147264524) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727329366109) (lf 9224443983734231646244) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3087335463) (lf 9298113868637915480104) (lf 3087335463) (lf 3087335463)) (node (lf 13758963909) (lf 945844442769276954) (lf 13758963909) (lf 13758963909)) (node (lf 14967070927) (lf 945866977925742606) (lf 14967070927) (lf 14967070927)) (node (lf 3522845) (lf 9224317890641246437426) (lf 3522845) (lf 3522845))) (node (node (lf 3288703017) (lf 9150666020136072118318) (lf 3288703017) (lf 3288703017)) (node (lf 130305886822541) (lf 1157554859760517188) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789159081) (lf 1107983372787269654) (lf 132506789159081) (lf 132506789159081)) (lf 3391869))) (node (node (node (lf 351306061715726346) (lf 6198817663272125448220) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 12416639129) (lf 9298239996915272777818) (lf 12416639129) (lf 12416639129)) (node (lf 16443449557) (lf 8781388846397831544844) (lf 16443449557) (lf 16443449557)) (node (lf 69277219209270) (lf 9224480007033692536858) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 10537361549) (lf 8043600158137004769310) (lf 10537361549) (lf 10537361549)) (node (lf 12819325111) (lf 127550328414222) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139035) (lf 84664945688590) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872510601273245884) (lf 1098986069003108390) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1044936280432255140) (lf 6715425585324827770924) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 12101532535098593321028) (lf 90168610832420) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1056861) (lf 1108013059601661966) (lf 1056861) (lf 1056861)) (node (lf 3359035) (lf 8781596042767016542276) (lf 3359035) (lf 3359035))) (node (node (lf 32439284441139) (lf 9371846809433940754486) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232104534031) (lf 1157552661676752978) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057627309) (lf 1062977062656868374) (lf 132507057627309) (lf 132507057627309)) (lf 6420151563962208682000)))) (node (node (node (node (lf 1384601) (lf 8855148803294062952464) (lf 1384601) (lf 1384601)) (node (lf 103915996995749) (lf 9298239979323086733370) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448785) (lf 1157562559160598638) (lf 5436448785) (lf 5436448785)) (node (lf 131957436039342) (lf 1044919782924927002) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 30238650343447) (lf 7527046286976412385308) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178124558541550665754) (lf 141296639590412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122060287959250) (lf 7453367388276404027404) (lf 122060287959250) (lf 122060287959250)) (node (lf 136905775554777) (lf 7453367401470543560740) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 999903581619609754) (lf 8043744273325080887326) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1056817) (lf 141301337702422) (lf 1056817) (lf 1056817)) (node (lf 6241820749) (lf 1107975676205760526) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 1126027458379579430) (lf 1056881) (lf 1056881))) (node (node (lf 130304812884109) (lf 9298077842039919706156) (lf 130304812884109) (lf 130304812884109)) (node (lf 14631403723) (lf 97859890626593) (lf 14631403723) (lf 14631403723)) (node (lf 1712289) (lf 90162503909398) (lf 1712289) (lf 1712289)) (node (lf 3424599) (lf 8707908148962381332554) (lf 3424599) (lf 3424599)))) (node (node (node (lf 5033385995) (lf 7895909108658213191704) (lf 5033385995) (lf 5033385995)) (node (lf 34638307680295) (lf 9372026963314640552008) (lf 34638307680295) (lf 34638307680295)) (node (lf 49483795300435) (lf 1098955282677088268) (lf 49483795300435) (lf 49483795300435)) (node (lf 9445818464106941382832) (lf 8707745992987516633114) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 17044376608779) (lf 8855274910680699322396) (lf 17044376608779) (lf 17044376608779)) (node (lf 4094124077) (lf 1157540562351046668) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 8707809035685718540300) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140443) (lf 8781596025174830497828) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 29140078338053) (lf 9297996775047603634216) (lf 29140078338053) (lf 29140078338053)) (node (lf 2105505) (lf 88521021112346) (lf 2105505) (lf 2105505)) (node (lf 1826911) (lf 1062947375842476046) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 7748542335944778924082) (lf 3522833) (lf 3522833))) (node (node (lf 61026049777679) (lf 8043618181331607306286) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 882803394304573490) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129453998121) (lf 129749620146198) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457393) (lf 9224435013918372233320) (lf 3457393) (lf 3457393)))) (node (node (node (lf 94568470151309) (lf 7379481339386699038744) (lf 94568470151309) (lf 94568470151309)) (node (lf 3825655861) (lf 9298239990318203011150) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711230546) (lf 8559982881516640485388) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16980549845) (lf 9076743924857162055706) (lf 16980549845) (lf 16980549845))) (node (node (lf 102265185861787) (lf 6862945487022662680606) (lf 102265185861787) (lf 102265185861787)) (node (lf 16980091053) (lf 97865192325134) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694859) (lf 2550317070) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 945853783786012710) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 26940786663461) (lf 9371927866530652176424) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839118409) (lf 1044923634571608090) (lf 5839118409) (lf 5839118409)) (node (lf 17114587351) (lf 1098989367538040846) (lf 17114587351) (lf 17114587351)) (node (lf 3473695) (lf 9224434984231558283314) (lf 3473695) (lf 3473695))) (node (node (lf 7583703081) (lf 9372080992216517935150) (lf 7583703081) (lf 7583703081)) (node (lf 8707800064226900869260) (lf 1157559257807093828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 1062957271447273494) (lf 68727060930637) (lf 68727060930637)) (lf 3506557))) (node (node (node (lf 10035389090458612408334) (lf 6715326497336932417564) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16711622837) (lf 9298276037806919712880) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 801717702841647116) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 945846087204519972) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12684861581) (lf 7600896314765679738910) (lf 12684861581) (lf 12684861581)) (node (lf 12819292335) (lf 129749620105230) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356811) (lf 945840589646282766) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634747966) (lf 1044946171204288550) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3959808011) (lf 7600869300864496861228) (lf 3959808011) (lf 3959808011)) (node (lf 15638012101) (lf 1157532867380150308) (lf 15638012101) (lf 15638012101)) (node (lf 1056849) (lf 1108015258624950286) (lf 1056849) (lf 1056849)) (node (lf 3522875) (lf 8707908145663846449220) (lf 3522875) (lf 3522875))) (node (node (lf 102816619602099) (lf 9371909859828724056118) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465358) (lf 1157560358258262098) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 1126034055449444374) (lf 139104127393965) (lf 139104127393965)) (lf 9371630615761105649680)))) (node (node (node (node (lf 13490135185) (lf 7822203192758487072784) (lf 13490135185) (lf 13490135185)) (node (lf 16443154611) (lf 8855355999663247949896) (lf 16443154611) (lf 16443154611)) (node (lf 14027448525) (lf 1157562559697469558) (lf 14027448525) (lf 14027448525)) (node (lf 62129856946281) (lf 1107970178647638042) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29688827412503) (lf 8043564128240474112028) (lf 29688827412503) (lf 29688827412503)) (node (lf 105015911276699) (lf 738667307118895116) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401685) (lf 8781532961585907662860) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812229816) (lf 8781532974780047196196) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270367) (lf 9371927861033094037534) (lf 270367) (lf 270367)) (node (lf 1564849) (lf 141303082745878) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 111055640772622) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 1099009158747635750) (lf 2105585) (lf 2105585))) (node (node (lf 1062952877965025420) (lf 9371873825534146887724) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928820162635) (lf 111059332055078) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908933) (lf 945846087204503574) (lf 1908933) (lf 1908933)) (node (lf 3490139) (lf 9224416983027188301898) (lf 3490139) (lf 3490139)))) (node (node (node (lf 15944059559941) (lf 6420178589958019465240) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424633258007) (lf 8855365009061525962828) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953392339) (lf 76968364261388) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867061) (lf 9224254827052323602458) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 32437673615371) (lf 8043681221830785957916) (lf 32437673615371) (lf 32437673615371)) (node (lf 8389107765) (lf 1157559254048997388) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 8707908114877520871436) (lf 14564368537) (lf 14564368537)) (node (lf 139654890217658) (lf 8707908128071660404772) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 28590255415300) (lf 7896107275837910876200) (lf 28590255415300) (lf 28590255415300)) (node (lf 42336097181701) (lf 882790193923629082) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087583) (lf 909834881834975246) (lf 6376087583) (lf 6376087583)) (node (lf 3473689) (lf 9002920932959310135346) (lf 3473689) (lf 3473689))) (node (node (lf 15973351599) (lf 7600959373956556062766) (lf 15973351599) (lf 15973351599)) (node (lf 121509793849541) (lf 1157560356110778418) (lf 121509793849541) (lf 121509793849541)) (node (lf 61579698176040) (lf 137447141064726) (lf 61579698176040) (lf 61579698176040)) (lf 3375481))) (node (node (node (lf 918828892453732493) (lf 7379535382582227583000) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639465) (lf 9150666041026793046100) (lf 3825639465) (lf 3825639465)) (node (lf 14564368595) (lf 9224065668171392303116) (lf 14564368595) (lf 14564368595)) (node (lf 2023543) (lf 9003056027753991962650) (lf 2023543) (lf 2023543))) (node (node (lf 119859250970779) (lf 7527046288075924013086) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228341791) (lf 141300398063630) (lf 4228341791) (lf 4228341791)) (node (lf 104575551798932480008470554) (lf 115454224023566) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067180221) (lf 1098976173398310950) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 57728185999399) (lf 9372062974519473537064) (lf 57728185999399) (lf 57728185999399)) (node (lf 704584) (lf 1071941381091762202) (lf 704584) (lf 704584)) (node (lf 17114587295) (lf 1062964968028782606) (lf 17114587295) (lf 17114587295)) (node (lf 3457321) (lf 8560199085085080240196) (lf 3457321) (lf 3457321))) (node (node (lf 11879702673) (lf 9150503893848021368884) (lf 11879702673) (lf 11879702673)) (node (lf 1695823) (lf 1044946171204288545) (lf 1695823) (lf 1695823)) (node (lf 68177238007884) (lf 1062960569982205974) (lf 68177238007884) (lf 68177238007884)) (lf 3408255))) (node (node (node (lf 114910844559501) (lf 7600770212876601507868) (lf 114910844559501) (lf 114910844559501)) (node (lf 4094124083) (lf 88520082333708) (lf 4094124083) (lf 4094124083)) (node (lf 5973401623) (lf 1044912086343532556) (lf 5973401623) (lf 5973401623)) (node (lf 136356019486902) (lf 1098968476816818212) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 17044242358287) (lf 8855274911780210950174) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325151) (lf 134151224066062) (lf 17114325151) (lf 17114325151)) (node (lf 120410684874907) (lf 1098962979258581006) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578889967) (lf 1107996566926999590) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 3892690954) (lf 8855247897879028072492) (lf 3892690954) (lf 3892690954)) (node (lf 50033081294923) (lf 1157536165915082788) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827033) (lf 1108019656671526926) (lf 1827033) (lf 1827033)) (node (lf 3473729) (lf 9224416979728653418564) (lf 3473729) (lf 3473729))) (node (node (lf 12483739827) (lf 8043681238323460374586) (lf 12483739827) (lf 12483739827)) (node (lf 122059751022794) (lf 1157559260223012968) (lf 122059751022794) (lf 122059751022794)) (node (lf 69826572574767) (lf 7453223280784909303834) (lf 69826572574767) (lf 69826572574767)) (lf 7600761199080276983824))))) (node (node (node (node (node (lf 2483134469) (lf 6420178585559972954128) (lf 2483134469) (lf 2483134469)) (node (lf 64324987412517) (lf 9371873833230728282170) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 1157559260491448428) (lf 1712209) (lf 1712209)) (node (lf 69276682272814) (lf 9002749782979330211866) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 14295670937) (lf 9150296715071022415900) (lf 14295670937) (lf 14295670937)) (node (lf 4228341787) (lf 134151224172660) (lf 4228341787) (lf 4228341787)) (node (lf 7986733143) (lf 1125976880844161036) (lf 7986733143) (lf 7986733143)) (node (lf 66528440393785) (lf 7748434241857140441124) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 52231030431771) (lf 8855337962174994251806) (lf 52231030431771) (lf 52231030431771)) (node (lf 499769) (lf 141297579147286) (lf 499769) (lf 499769)) (node (lf 9224371956933029675162) (lf 882795691481792526) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099733975230) (lf 1098993765584617510) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7315365933) (lf 8043618180232095678508) (lf 7315365933) (lf 7315365933)) (node (lf 42886054371338) (lf 1062939682818326564) (lf 42886054371338) (lf 42886054371338)) (node (lf 1810641) (lf 882790193923571734) (lf 1810641) (lf 1810641)) (node (lf 3490121) (lf 9076870048736472842308) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1812045835) (lf 9372026932528314974224) (lf 1812045835) (lf 1812045835)) (node (lf 16443154597) (lf 9371873840927309676616) (lf 16443154597) (lf 16443154597)) (node (lf 16174948557) (lf 801717702841450508) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279994892218925104) (lf 8560090975604278968346) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1261038684137005078) (lf 9371765730346996776988) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1126004373065261234) (lf 882782497342234636) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8120901717) (lf 8560199054298754662412) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979451) (lf 8560199067492894195748) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319069) (lf 8855211866882985787432) (lf 1319069) (lf 1319069)) (node (lf 1548449) (lf 141303753916438) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 134148203528206) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 7453367409167124955186) (lf 3514795) (lf 3514795))) (node (node (lf 3288719375) (lf 9298140892434703007788) (lf 3288719375) (lf 3288719375)) (node (lf 59928551710733) (lf 129749620146209) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007237) (lf 1107975676205760534) (lf 2007237) (lf 2007237)) (node (lf 3473761) (lf 9003056058540317540434) (lf 3473761) (lf 3473761)))) (node (node (node (lf 42334217674757) (lf 8855148807692109463576) (lf 42334217674757) (lf 42334217674757)) (node (lf 135802102669491) (lf 9298239989218691383372) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972369477) (lf 1062926485121318924) (lf 48933972369477) (lf 48933972369477)) (node (lf 65978550091828) (lf 9002920919765170602010) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 405340461017030666) (lf 8043744272225569259548) (lf 405340461017030666) (lf 405340461017030666)) (node (lf 12685107373) (lf 90162369667086) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278219) (lf 9076861010750892507148) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 9076861023945032040484) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 98967590600869) (lf 9371864816135868874792) (lf 98967590600869) (lf 98967590600869)) (node (lf 46184320770052) (lf 909811795781828634) (lf 46184320770052) (lf 46184320770052)) (node (lf 6375989279) (lf 1098986069003108366) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 8781596032871411892274) (lf 3440925) (lf 3440925))) (node (node (lf 3288719401) (lf 9298086850338686091310) (lf 3288719401) (lf 3288719401)) (node (lf 114912724033677) (lf 1157540566109143108) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016041) (lf 1062947375842476054) (lf 16712016041) (lf 16712016041)) (lf 3506553))) (node (node (node (lf 207182076607324170) (lf 9372026936926361485336) (lf 207182076607324170) (lf 207182076607324170)) (node (lf 8120639513) (lf 9372026971011221946454) (lf 8120639513) (lf 8120639513)) (node (lf 14295916741) (lf 7748371178268217606156) (lf 14295916741) (lf 14295916741)) (node (lf 69277286588470) (lf 9003083049351756234778) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 10478164998020239958042) (lf 6862999530218191224862) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228243487) (lf 115454224113678) (lf 4228243487) (lf 4228243487)) (node (lf 121510733439131) (lf 135247849242638) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345131196) (lf 1044942872669356070) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416524453) (lf 8855220876281263800364) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 1125988427864424474) (lf 7047028805) (lf 7047028805)) (node (lf 778273) (lf 1062977062656868366) (lf 778273) (lf 778273)) (node (lf 3391797) (lf 9224281871739832057924) (lf 3391797) (lf 3391797))) (node (node (lf 11879653521) (lf 7527109351664846848054) (lf 11879653521) (lf 11879653521)) (node (lf 7449731147) (lf 1126010965704917025) (lf 7449731147) (lf 7449731147)) (node (lf 16175177901) (lf 1071972167417741334) (lf 16175177901) (lf 16175177901)) (lf 5756068777307456864272)))) (node (node (node (node (lf 1253521) (lf 7526983229984559317008) (lf 1253521) (lf 1253521)) (node (lf 11363716799950966136868) (lf 9150566947541339553850) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465169) (lf 1157559260625666158) (lf 5436465169) (lf 5436465169)) (node (lf 140203773255855) (lf 882790193923670042) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14228553880) (lf 8043537106642709839900) (lf 14228553880) (lf 14228553880)) (node (lf 8254873651) (lf 76974471102476) (lf 8254873651) (lf 8254873651)) (node (lf 135804250415315) (lf 8560090967907697573900) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 9002812838871671652388) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614550765582) (lf 9371864810638310735902) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 466977) (lf 97867339808790) (lf 466977) (lf 466977)) (node (lf 6241869901) (lf 1062939679260966926) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 1071984262045827110) (lf 1056895) (lf 1056895))) (node (node (lf 130304007577741) (lf 7600977387255553949740) (lf 130304007577741) (lf 130304007577741)) (node (lf 119860593524939) (lf 1157560355171254308) (lf 119860593524939) (lf 119860593524939)) (node (lf 2105561) (lf 1098962979258581014) (lf 2105561) (lf 2105561)) (node (lf 3457359) (lf 9002956974950468698186) (lf 3457359) (lf 3457359)))) (node (node (node (lf 122891) (lf 6862891440528599253016) (lf 122891) (lf 122891)) (node (lf 65424767508531) (lf 8855401035659521736776) (lf 65424767508531) (lf 65424767508531)) (node (lf 16174948497) (lf 1044912086343335948) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074417) (lf 7453367395972985421850) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1515673) (lf 7822257242551085383708) (lf 1515673) (lf 1515673)) (node (lf 1126004372998078618) (lf 909804095509110796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901657) (lf 9076707888363561631756) (lf 8120901657) (lf 8120901657)) (node (lf 69277555056698) (lf 9224281854147646013476) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 29140078370853) (lf 9150368779262130241576) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105529) (lf 738675009941438490) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 909824986230177806) (lf 16980353229) (lf 16980353229)) (node (lf 3440913) (lf 8781532982476628590642) (lf 3440913) (lf 3440913))) (node (node (lf 4228243471) (lf 9372062976718496792620) (lf 4228243471) (lf 4228243471)) (node (lf 100344827939109294114947140) (lf 141303619682342) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 111055640772630) (lf 1908841) (lf 1908841)) (node (lf 3375473) (lf 8781713156148537688168) (lf 3375473) (lf 3375473)))) (node (node (node (lf 112710479126669) (lf 7895981166252251250712) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252279746738) (lf 9372081008709192351820) (lf 135252279746738) (lf 135252279746738)) (node (lf 64327403610181) (lf 6567734521552385032204) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712114389) (lf 8707809043382299934746) (lf 16712114389) (lf 16712114389))) (node (node (lf 120407194837147) (lf 9371927859933582409756) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058205) (lf 17247289358) (lf 12685058205) (lf 12685058205)) (node (lf 52232909905947) (lf 9224470992137856385036) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727329366077) (lf 9224480012531250675748) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3624206375) (lf 8855401018067335692328) (lf 3624206375) (lf 3624206375)) (node (lf 14295834821) (lf 945840592800858138) (lf 14295834821) (lf 14295834821)) (node (lf 17114587355) (lf 1044946171204288526) (lf 17114587355) (lf 17114587355)) (node (lf 3359007) (lf 8707908135768241799218) (lf 3359007) (lf 3359007))) (node (node (lf 3288702993) (lf 9298239972726016966702) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629901) (lf 1071964470836232225) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835670185) (lf 1125997771565187094) (lf 136904835670185) (lf 136904835670185)) (lf 3416479))) (node (node (node (lf 1187857) (lf 6346391615862070296604) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 9372026973210245202010) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 9002749775282748817420) (lf 14832804037) (lf 14832804037)) (node (lf 140204444672215) (lf 801730896981180452) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12684861595) (lf 9371765731446508404766) (lf 12684861595) (lf 12684861595)) (node (lf 12819325103) (lf 127554154201102) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 801725399422943246) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 1107993268392067110) (lf 2089087) (lf 2089087))) (node (node (lf 3959808045) (lf 6862999537914772619308) (lf 3959808045) (lf 3959808045)) (node (lf 128107132035269) (lf 801730896981164065) (lf 128107132035269) (lf 128107132035269)) (node (lf 761889) (lf 1126027458379579406) (lf 761889) (lf 761889)) (node (lf 3391803) (lf 9002956971651933814852) (lf 3391803) (lf 3391803))) (node (node (lf 3624304691) (lf 9371864823832450269238) (lf 3624304691) (lf 3624304691)) (node (lf 61028197556239) (lf 1157554860700041298) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980484301) (lf 1108013059601661974) (lf 16980484301) (lf 16980484301)) (lf 6862873421732043227152)))) (node (node (node (node (lf 1646745) (lf 9297870661063897497616) (lf 1646745) (lf 1646745)) (node (lf 12685058227) (lf 9372026955618059157562) (lf 12685058227) (lf 12685058227)) (node (lf 7583965257) (lf 1157560360539963508) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788145326) (lf 1062934181702844442) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 47830836387863) (lf 8043555121041219354652) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916399648923) (lf 693631310643806220) (lf 103916399648923) (lf 103916399648923)) (node (lf 1108007568621101266) (lf 7748515293456293724172) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775456473) (lf 7748515306650433257508) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 999903581619609754) (lf 8855419026968287068190) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 96718788214909369626001440) (lf 127554154201110) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 1125990074983677966) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 1071986461069115430) (lf 2105599) (lf 2105599))) (node (node (lf 846773498580074636) (lf 9371864818334892130348) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14631420107) (lf 107756703236129) (lf 14631420107) (lf 14631420107)) (node (lf 9445732885817342951584) (lf 801730896981164054) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3539287) (lf 8781695125257353756746) (lf 3539287) (lf 3539287)))) (node (node (node (lf 614411) (lf 8043483061248158040088) (lf 614411) (lf 614411)) (node (lf 65425170161715) (lf 9298276015816687157320) (lf 65425170161715) (lf 65425170161715)) (node (lf 5772050515) (lf 1107962482066046988) (lf 5772050515) (lf 5772050515)) (node (lf 9445818463007429755056) (lf 8781532969282489057306) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 32437673631771) (lf 9150422815860589019164) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124061) (lf 1157552656979132428) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 8781596011980690964492) (lf 14564384921) (lf 14564384921)) (node (lf 139105067032763) (lf 9002956954059747770404) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 28590255439909) (lf 9371783751342576058408) (lf 28590255439909) (lf 28590255439909)) (node (lf 9445588753034933305504) (lf 801725399423000602) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 1071954575231434766) (lf 6376087639) (lf 6376087639)) (node (lf 3375385) (lf 8560199075189475590194) (lf 3375385) (lf 3375385))) (node (node (lf 91277957943850287122137102) (lf 8855274920576303972398) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724082885) (lf 1044932980890206258) (lf 114912724082885) (lf 114912724082885)) (node (lf 66527500509225) (lf 130849265991702) (lf 66527500509225) (lf 66527500509225)) (node (lf 3482023) (lf 9003083094431732973676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112160656195725) (lf 7600842268271616311320) (lf 112160656195725) (lf 112160656195725)) (node (lf 3825655849) (lf 9372026966613175435342) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262711230532) (lf 8707556834106585333772) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16980549813) (lf 9224317877447106904090) (lf 16980549813) (lf 16980549813))) (node (node (lf 119857371906203) (lf 8043537107742221467678) (lf 119857371906203) (lf 119857371906203)) (node (lf 16980091037) (lf 107756703195150) (lf 16980091037) (lf 16980091037)) (node (lf 50033349713947) (lf 97859890495502) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792886373586534460) (lf 1044932977064558630) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31338833174565) (lf 9298239969427482083368) (lf 31338833174565) (lf 31338833174565)) (node (lf 5772001352) (lf 1157552657918656538) (lf 5772001352) (lf 5772001352)) (node (lf 14967038111) (lf 1107996566926999566) (lf 14967038111) (lf 14967038111)) (node (lf 3490079) (lf 9224471013028577312818) (lf 3490079) (lf 3490079))) (node (node (lf 7583703057) (lf 9371765743541136310324) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132620) (lf 1157560357318737988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 1107993268392067094) (lf 68727060930605) (lf 68727060930605)) (lf 3539325))) (node (node (node (lf 10035389090458612408332) (lf 6862900449926877265948) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16711622825) (lf 9372063014101892137072) (lf 16711622825) (lf 16711622825)) (node (lf 5973401683) (lf 882782497342275596) (lf 5973401683) (lf 5973401683)) (node (lf 139654621749462) (lf 1044925280483065892) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 14832345229) (lf 7822257243650597011486) (lf 14832345229) (lf 14832345229)) (node (lf 12819292319) (lf 129753177489422) (lf 12819292319) (lf 12819292319)) (node (lf 122610245001371) (lf 1044919782924828686) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457138711704186634616894) (lf 1062960569982205990) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3892690988) (lf 7822230229749414133804) (lf 3892690988) (lf 3892690988)) (node (lf 15638077641) (lf 909817289648668705) (lf 15638077641) (lf 15638077641)) (node (lf 663585) (lf 1126029657402867726) (lf 663585) (lf 663585)) (node (lf 3375425) (lf 8781695121958818873412) (lf 3375425) (lf 3375425))) (node (node (lf 102266796671155) (lf 9372026953419035902006) (lf 102266796671155) (lf 102266796671155)) (node (lf 131405666967755) (lf 1157562557281550418) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135039063399170220) (lf 738675003834531866) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 5829873768000938803216)))) (node (node (node (node (lf 13490266257) (lf 9371765723749927010320) (lf 13490266257) (lf 13490266257)) (node (lf 12416622757) (lf 9298077857433082495048) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 76967290454028) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991999184976) (lf 1125984577425555482) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 47281013456919) (lf 6862999529118679597084) (lf 47281013456919) (lf 47281013456919)) (node (lf 138001528610995) (lf 738678858970333196) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401673) (lf 9002893890470824935436) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302006923448) (lf 9002893903664964468772) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270365) (lf 9372026940224896368670) (lf 270365) (lf 270365)) (node (lf 1564833) (lf 130852689133590) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 115454224154638) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 1126030756914511910) (lf 3416479) (lf 3416479))) (node (node (lf 1062952877763625100) (lf 9298113870836938735660) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 51132458688581) (lf 141301337702438) (lf 51132458688581) (lf 51132458688581)) (node (lf 1908901) (lf 1044925280483049494) (lf 1908901) (lf 1908901)) (node (lf 3539291) (lf 9003074068540780544074) (lf 3539291) (lf 3539291)))) (node (node (node (lf 24740152582149) (lf 6641539518842936737816) (lf 24740152582149) (lf 24740152582149)) (node (lf 65425170161703) (lf 9298086866831360507980) (lf 65425170161703) (lf 65425170161703)) (node (lf 14363033811) (lf 882782497342144524) (lf 14363033811) (lf 14363033811)) (node (lf 66528305913909) (lf 7748542322750639390746) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50029859659787) (lf 8043699236229295472668) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094009373) (lf 1125988426924900364) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 9003056020057410568204) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663316666) (lf 9003056033251550101540) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 99517413531813) (lf 9371846801737359360040) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734143692805) (lf 882794047985975322) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376054863) (lf 945863679390810126) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 9076707909254282559538) (lf 3490073) (lf 3490073))) (node (node (lf 130854635831471) (lf 8855337970971087274030) (lf 130854635831471) (lf 130854635831471)) (node (lf 130305886871749) (lf 1157562555134066738) (lf 130305886871749) (lf 130305886871749)) (node (lf 65977744687144) (lf 882803388063301654) (lf 65977744687144) (lf 65977744687144)) (lf 3408249))) (node (node (node (lf 25840603766799) (lf 7600896311467144855576) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639449) (lf 9298239993616737894484) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 738667307253137420) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511255) (lf 9076843004048964386842) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1286173) (lf 8043555122140730982430) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 111055640731662) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961242) (lf 127550328324110) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067049149) (lf 1107983372787269670) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 57727649128485) (lf 9372080988917983051816) (lf 57727649128485) (lf 57727649128485)) (node (lf 704590) (lf 1071941382367461402) (lf 704590) (lf 704590)) (node (lf 778333) (lf 1071972167417741326) (lf 778333) (lf 778333)) (node (lf 3506477) (lf 8707773037675025088580) (lf 3506477) (lf 3506477))) (node (node (lf 16174686383) (lf 9371864822732938641460) (lf 16174686383) (lf 16174686383)) (node (lf 5436465227) (lf 1157552661139882058) (lf 5436465227) (lf 5436465227)) (node (lf 68177238007852) (lf 1071967769371164694) (lf 68177238007852) (lf 68177238007852)) (lf 3441023))) (node (node (node (lf 14027202705) (lf 7822131141761518780444) (lf 14027202705) (lf 14027202705)) (node (lf 33539064487963) (lf 10805583886) (lf 33539064487963) (lf 33539064487963)) (node (lf 65427317907539) (lf 1062926485121449996) (lf 65427317907539) (lf 65427317907539)) (node (lf 139654554370230) (lf 1107975676205776932) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 34636696870935) (lf 9150422816960100646942) (lf 34636696870935) (lf 34636696870935)) (node (lf 516153) (lf 141303619682318) (lf 516153) (lf 516153)) (node (lf 138003407855771) (lf 1107970178647539726) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578824383) (lf 1126010965704917030) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1417261) (lf 9150395803058917769260) (lf 1417261) (lf 1417261)) (node (lf 43435877294091) (lf 945846087204503585) (lf 43435877294091) (lf 43435877294091)) (node (lf 1827025) (lf 1126034055449444366) (lf 1827025) (lf 1827025)) (node (lf 3506497) (lf 8781713136357328388164) (lf 3506497) (lf 3506497))) (node (node (lf 1482805) (lf 9298059835337991585850) (lf 1482805) (lf 1482805)) (node (lf 130855844045002) (lf 1157560359734657128) (lf 130855844045002) (lf 130855844045002)) (node (lf 62129856700463) (lf 7748371185964799000602) (lf 62129856700463) (lf 62129856700463)) (lf 7895909104260166680592))))) (node (node (node (node (node (lf 4630618117) (lf 6641539514444890226704) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864357) (lf 8043735281518988918842) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465229) (lf 1157560360003092588) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735759) (lf 9076536759274302636058) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295670941) (lf 9297870667660967264284) (lf 14295670941) (lf 14295670941)) (node (lf 8254906427) (lf 137449759055994) (lf 8254906427) (lf 8254906427)) (node (lf 6376054807) (lf 7231925394598193938444) (lf 6376054807) (lf 6376054807)) (node (lf 66528440295513) (lf 8560090981101837107236) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 34636696838159) (lf 9298059819944828796958) (lf 34636696838159) (lf 34636696838159)) (node (lf 499761) (lf 90170758299670) (lf 499761) (lf 499761)) (node (lf 9224371956933029609626) (lf 909817289648668686) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099197104318) (lf 1108000964973576230) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7315234829) (lf 8855274919476792344620) (lf 7315234829) (lf 7315234829)) (node (lf 49483124137994) (lf 1157554857613033508) (lf 49483124137994) (lf 49483124137994)) (node (lf 2105565) (lf 909811792090447894) (lf 2105565) (lf 2105565)) (node (lf 3457357) (lf 9224444001326417690692) (lf 3457357) (lf 3457357)))) (node (node (node (lf 106507) (lf 9372062961325334003728) (lf 106507) (lf 106507)) (node (lf 9002857885867424759972) (lf 8855392028460266979400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432081) (lf 882782497342078988) (lf 14027432081) (lf 14027432081)) (node (lf 132507192107241) (lf 8707664928194223816730) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028833030774806) (lf 7379535384781250838556) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 9224227824150620029082) (lf 882794047046451212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385241) (lf 8707773006888699510796) (lf 5973385241) (lf 5973385241)) (node (lf 68727731871803) (lf 8707773020082839044132) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319065) (lf 9150359772062875484200) (lf 1319065) (lf 1319065)) (node (lf 2105533) (lf 137449758998550) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 135247849373710) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 7748515314347014651954) (lf 3547567) (lf 3547567))) (node (node (lf 4228243495) (lf 9150666019036560490540) (lf 4228243495) (lf 4228243495)) (node (lf 59928820162629) (lf 141303082745894) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007205) (lf 1125990074983677974) (lf 2007205) (lf 2007205)) (node (lf 3490145) (lf 9224416987425234813010) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42334217805837) (lf 6641602569237720039448) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322675) (lf 9372026965513663807564) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327403610195) (lf 1125976880844029964) (lf 64327403610195) (lf 64327403610195)) (node (lf 68177573347380) (lf 9076707896060143026202) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 405355854179819530) (lf 8855419025868775440412) (lf 405355854179819530) (lf 405355854179819530)) (node (lf 12685107357) (lf 90170758299662) (lf 12685107357) (lf 12685107357)) (node (lf 51133398212635) (lf 9224434963340837355532) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732084829) (lf 9224434976534976888868) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 30239724216359) (lf 8855364989270316662824) (lf 30239724216359) (lf 30239724216359)) (node (lf 46184589205508) (lf 1157536165243994138) (lf 46184589205508) (lf 46184589205508)) (node (lf 8523603999) (lf 1107993268392067086) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 9002956961756329164850) (lf 3473693) (lf 3473693))) (node (node (lf 3288719377) (lf 9371873826633658515502) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323533) (lf 1157552660737228868) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803273) (lf 1071954575231434774) (lf 136905372803273) (lf 136905372803273)) (lf 3539321))) (node (node (node (lf 351297264683180042) (lf 9372062965723380514840) (lf 351297264683180042) (lf 351297264683180042)) (node (lf 12416639157) (lf 9372062999808240975958) (lf 12416639157) (lf 12416639157)) (node (lf 16443416787) (lf 8560027917512914272268) (lf 16443416787) (lf 16443416787)) (node (lf 567519531733008438) (lf 9076897047244492931098) (lf 567519531733008438) (lf 567519531733008438))) (node (node (lf 85837127663781805736280076) (lf 8043591150937750011934) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 115457378631694) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139083) (lf 137447140933646) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345000124) (lf 1062957271447273510) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15637815465) (lf 9297942734051098345516) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 1157562553523453978) (lf 7047094345) (lf 7047094345)) (node (lf 761945) (lf 1071984262045827086) (lf 761945) (lf 761945)) (node (lf 3424565) (lf 8560235113882099269700) (lf 3424565) (lf 3424565))) (node (node (lf 16174686353) (lf 8043618185729653817398) (lf 16174686353) (lf 16174686353)) (node (lf 5302214671) (lf 1157562556744679498) (lf 5302214671) (lf 5302214671)) (node (lf 139104396091597) (lf 1108000964973576214) (lf 139104396091597) (lf 139104396091597)) (lf 5829855753602429288464)))) (node (node (node (node (lf 1384593) (lf 7822131135164449013776) (lf 1384593) (lf 1384593)) (node (lf 101716973740197) (lf 9298140900131284402234) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 1157560360137310318) (lf 5436448841) (lf 5436448841)) (node (lf 139654084813006) (lf 909811792090546202) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 14228553884) (lf 6641602571436743295004) (lf 14228553884) (lf 14228553884)) (node (lf 67623924949019) (lf 141296639524876) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804653068499) (lf 8707664920497642422284) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955257345633878072) (lf 9076599815166644076580) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 104464343359642) (lf 8043708244528061857822) (lf 104464343359642) (lf 104464343359642)) (node (lf 1056825) (lf 107762944606230) (lf 1056825) (lf 1056825)) (node (lf 8389369947) (lf 1071946878649925646) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 1099005860212703270) (lf 1056893) (lf 1056893))) (node (node (lf 103915460010125) (lf 7896125292435443646508) (lf 103915460010125) (lf 103915460010125)) (node (lf 119860593524939) (lf 1125990077601628196) (lf 119860593524939) (lf 119860593524939)) (node (lf 1777825) (lf 1107970178647539734) (lf 1777825) (lf 1777825)) (node (lf 3391829) (lf 9076743951245441122378) (lf 3391829) (lf 3391829)))) (node (node (node (lf 5033287691) (lf 7379400274593406222360) (lf 5033287691) (lf 5033287691)) (node (lf 65424767508519) (lf 9150548940839411433544) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 1062926485121253388) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 7748515301152875118618) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1777817) (lf 7896044218846057807900) (lf 1777817) (lf 1777817)) (node (lf 1548349) (lf 909815644810723340) (lf 1548349) (lf 1548349)) (node (lf 14564384981) (lf 9224281840953506480140) (lf 14564384981) (lf 14564384981)) (node (lf 68177976049722) (lf 8560235096289913225252) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 24741763391493) (lf 9371765736944066543656) (lf 24741763391493) (lf 24741763391493)) (node (lf 1450145) (lf 1157515274522755098) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 945853783786012686) (lf 14832738461) (lf 14832738461)) (node (lf 3457297) (lf 9076680887656518287410) (lf 3457297) (lf 3457297))) (node (node (lf 7449468943) (lf 9372080991117006307372) (lf 7449468943) (lf 7449468943)) (node (lf 100344237589254090412032012) (lf 141303753916454) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642313) (lf 115454224154646) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408241) (lf 9003074085033454960744) (lf 3408241) (lf 3408241)))) (node (node (node (lf 112711552868493) (lf 8043555118842196099096) (lf 112711552868493) (lf 112711552868493)) (node (lf 135252682408119) (lf 8855392031758801862734) (lf 135252682408119) (lf 135252682408119)) (node (lf 64327672045637) (lf 7231817308207136849932) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114357) (lf 8781596019677272358938) (lf 16712114357) (lf 16712114357))) (node (node (lf 120409073885339) (lf 9372026939125384740892) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091061) (lf 97859890585614) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 84664140349454) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672658419772) (lf 882803388063301670) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3624255527) (lf 9150548923247225389096) (lf 3624255527) (lf 3624255527)) (node (lf 14295867589) (lf 1157540563290570778) (lf 14295867589) (lf 14295867589)) (node (lf 14967070879) (lf 1062960569982205966) (lf 14967070879) (lf 14967070879)) (node (lf 3408159) (lf 8781695112063214223410) (lf 3408159) (lf 3408159))) (node (node (lf 7583703085) (lf 9372026949020989390894) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132676) (lf 1157555959272161348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664621220008) (lf 909834881834975254) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3441021))) (node (node (node (lf 10035389081661512728588) (lf 6420178592157042720796) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12416622761) (lf 9298276025712291807322) (lf 12416622761) (lf 12416622761)) (node (lf 16443416773) (lf 9076536751577721241612) (lf 16443416773) (lf 16443416773)) (node (lf 140204444672183) (lf 882795691481808932) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14832345243) (lf 7379535385880762466334) (lf 14832345243) (lf 14832345243)) (node (lf 12819325087) (lf 127552006717454) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356819) (lf 882790193923571726) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243729007) (lf 1126007667169984550) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3154485259) (lf 7379508371979579588652) (lf 3154485259) (lf 3154485259)) (node (lf 14027399365) (lf 801730902282879012) (lf 14027399365) (lf 14027399365)) (node (lf 1056857) (lf 1071986461069115406) (lf 1056857) (lf 1056857)) (node (lf 3440955) (lf 9076743947946906239044) (lf 3440955) (lf 3440955))) (node (node (lf 3892740147) (lf 9371873831031705026614) (lf 3892740147) (lf 3892740147)) (node (lf 6375989263) (lf 1157555960211685458) (lf 6375989263) (lf 6375989263)) (node (lf 16980484269) (lf 1126027458379579414) (lf 16980484269) (lf 16980484269)) (lf 7600743184681767469072)))) (node (node (node (node (lf 1646761) (lf 6641602564839673528336) (lf 1646761) (lf 1646761)) (node (lf 12148170917) (lf 9298276008120105762874) (lf 12148170917) (lf 12148170917)) (node (lf 5436416017) (lf 1157562559563251828) (lf 5436416017) (lf 5436416017)) (node (lf 139654017433774) (lf 1071941381091803162) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 47832447000599) (lf 9297933718055750565916) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001394393267) (lf 725164211797442572) (lf 138001394393267) (lf 138001394393267)) (node (lf 135254830153943) (lf 8560172032700990390284) (lf 135254830153943) (lf 135254830153943)) (node (lf 136905775456441) (lf 8560172045895129923620) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 122058542678175) (lf 9150566932148176764958) (lf 122058542678175) (lf 122058542678175)) (node (lf 1564861) (lf 141302814277654) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 97859890626574) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 1099008059235991590) (lf 2105597) (lf 2105597))) (node (node (lf 1062952877965025444) (lf 8855364991469339918380) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679437) (lf 141300398063654) (lf 1679437) (lf 1679437)) (node (lf 1941737) (lf 882795691481792534) (lf 1941737) (lf 1941737)) (node (lf 3359067) (lf 9003056054142271029322) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155085) (lf 6198817661073102192664) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 9372062992111659581512) (lf 30239992635415) (lf 30239992635415)) (node (lf 6040485971) (lf 1125976880843964428) (lf 6040485971) (lf 6040485971)) (node (lf 2007157) (lf 9002893898167406329882) (lf 2007157) (lf 2007157))) (node (node (lf 50029859676187) (lf 9297996768450533867548) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107771) (lf 1157554856002420748) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 9002956940865608237068) (lf 14564368585) (lf 14564368585)) (node (lf 140204578660539) (lf 9076743930354720194596) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 24191940468740) (lf 7600959370658021179432) (lf 24191940468740) (lf 24191940468740)) (node (lf 1613893) (lf 801725404724740122) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 1098976173398310926) (lf 6376087631) (lf 6376087631)) (node (lf 3408153) (lf 8707773027779420438578) (lf 3408153) (lf 3408153))) (node (node (lf 12752126127) (lf 9297996778346138517550) (lf 12752126127) (lf 12752126127)) (node (lf 130306155323595) (lf 1157554858552557618) (lf 130306155323595) (lf 130306155323595)) (node (lf 65978214719560) (lf 134148203528214) (lf 65978214719560) (lf 65978214719560)) (node (lf 3506545) (lf 9224471044914414518380) (lf 3506545) (lf 3506545)))) (node (node (node (lf 112161729937549) (lf 7895990173451506008088) (lf 112161729937549) (lf 112161729937549)) (node (lf 3825655833) (lf 9372062995410194464846) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 8781343810401557757964) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664330421) (lf 8707908122574102265882) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981886983952629915) (lf 6641602572536254922782) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341815) (lf 107762944606222) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694811) (lf 107756703105038) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245805) (lf 1062947375842476070) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727112241189) (lf 9372026945722454507560) (lf 57727112241189) (lf 57727112241189)) (node (lf 5772001352) (lf 1062938033081122842) (lf 5772001352) (lf 5772001352)) (node (lf 17114587343) (lf 1126010965704917006) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 9224480020227832070194) (lf 3522847) (lf 3522847))) (node (node (lf 11879702701) (lf 8043618184630142189620) (lf 11879702701) (lf 11879702701)) (node (lf 8707854107422429315212) (lf 1126007669787672644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 1126007667169984534) (lf 62129722466349) (lf 62129722466349)) (lf 3359103))) (node (node (node (lf 11879456909) (lf 7379409283991684235292) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 9372081028500401651824) (lf 16711622809) (lf 16711622809)) (node (lf 65426915254355) (lf 909804095509151756) (lf 65426915254355) (lf 65426915254355)) (node (lf 139654621749430) (lf 1062939679260983332) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 8117414157133615939724) (lf 7896044219945569435678) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325175) (lf 129751030005774) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356763) (lf 1062934181702746126) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711704186097745982) (lf 1071967769371164710) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3087368202) (lf 7896017206044386557996) (lf 3087368202) (lf 3087368202)) (node (lf 1044953874766045380) (lf 909817295487451172) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 106390194915959185433296928) (lf 1099009158747635726) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408193) (lf 9003056050843736145988) (lf 3408193) (lf 3408193))) (node (node (lf 12215287987) (lf 9372062982216054931510) (lf 12215287987) (lf 12215287987)) (node (lf 131406606491851) (lf 1157554862176436328) (lf 131406606491851) (lf 131406606491851)) (node (lf 1957999) (lf 6567779565245240213530) (lf 1957999) (lf 1957999)) (lf 6862891436130552741904)))) (node (node (node (node (lf 13490266265) (lf 8043618164838932889616) (lf 13490266265) (lf 13490266265)) (node (lf 16443187381) (lf 9371864833728054919240) (lf 16443187381) (lf 16443187381)) (node (lf 16174948559) (lf 693631310173945868) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991999184944) (lf 7231925402294775332890) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 47282624069655) (lf 8043591149838238384156) (lf 47282624069655) (lf 47282624069655)) (node (lf 138001528610971) (lf 1157515273583230988) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901719) (lf 9076680866765797359628) (lf 8120901719) (lf 8120901719)) (node (lf 9445854496202495295672) (lf 9076680879959936892964) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270361) (lf 9372062969021915398174) (lf 270361) (lf 270361)) (node (lf 2105535) (lf 134148203487254) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 127550328455182) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 1108019656671526950) (lf 3449251) (lf 3449251))) (node (node (lf 8707709976289488437388) (lf 8855401020266358947884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 127550328455201) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007277) (lf 1062939679260966934) (lf 2007277) (lf 2007277)) (node (lf 3375457) (lf 9224434997425697816650) (lf 3375457) (lf 3375457)))) (node (node (node (lf 24740957921293) (lf 6862900447727854010392) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633159703) (lf 8855392030659290234956) (lf 65424633159703) (lf 65424633159703)) (node (lf 14631469267) (lf 909804095509020684) (lf 14631469267) (lf 14631469267)) (node (lf 68727329169461) (lf 8560199061995336056858) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738740763) (lf 9371864809538799108124) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107757) (lf 10804707342) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 9224416948942327840780) (lf 14564270233) (lf 14564270233)) (node (lf 138555311210682) (lf 9076843009546522525732) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 11611218085) (lf 8855355982071061905448) (lf 11611218085) (lf 11611218085)) (node (lf 46734412128261) (lf 882790198017556506) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604055) (lf 1044942872669356046) (lf 8523604055) (lf 8523604055)) (node (lf 3522841) (lf 9224281861844227407922) (lf 3522841) (lf 3522841))) (node (node (lf 130854635831471) (lf 9150485876150976970798) (lf 130854635831471) (lf 130854635831471)) (node (lf 112713566560397) (lf 909834887673495620) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712081641) (lf 909824986230177814) (lf 16712081641) (lf 16712081641)) (lf 3424633))) (node (node (node (lf 43432789811215) (lf 7896044216647034552344) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639541) (lf 9372026969911710318676) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206611) (lf 6567779557548658819084) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511223) (lf 9224416956638909235226) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 33537051025421) (lf 6862972508620426952734) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309039) (lf 111061479538702) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357895706) (lf 129749620015118) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 1125997771565187110) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10920940896786848227366) (lf 6641611587432091074604) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1646665) (lf 1157555956453589018) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 1098993765584617486) (lf 778329) (lf 778329)) (node (lf 3359023) (lf 8781560013969997512772) (lf 3359023) (lf 3359023))) (node (node (lf 11879686313) (lf 8855364995867386429492) (lf 11879686313) (lf 11879686313)) (node (lf 61028331806795) (lf 1157554860163170378) (lf 61028331806795) (lf 61028331806795)) (node (lf 61579966644268) (lf 1098989367538040854) (lf 61579966644268) (lf 61579966644268)) (lf 3473791))) (node (node (node (lf 936845490254913676) (lf 7895918118056491204636) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8254890043) (lf 141302814277665) (lf 8254890043) (lf 8254890043)) (node (lf 7986667603) (lf 1071933684510408716) (lf 7986667603) (lf 7986667603)) (node (lf 2039929) (lf 1125990074983694372) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915351) (lf 9297996769550045495326) (lf 52228882915351) (lf 52228882915351)) (node (lf 516145) (lf 135250735710222) (lf 516145) (lf 516145)) (node (lf 138003407790235) (lf 1125984577425457166) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204310388959) (lf 1044950569250865190) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7315267629) (lf 9371756731943835041836) (lf 7315267629) (lf 7315267629)) (node (lf 50032947060747) (lf 945846092506480676) (lf 50032947060747) (lf 50032947060747)) (node (lf 2105567) (lf 738675003700232214) (lf 2105567) (lf 2105567)) (node (lf 3522881) (lf 9003074065242245660740) (lf 3522881) (lf 3522881))) (node (node (lf 64325255864371) (lf 8043699252721969889338) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071978771065200842) (lf 1126027460996972648) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 69826438094895) (lf 8560027925209495666714) (lf 69826438094895) (lf 69826438094895)) (lf 8043483056850111528976))))))
set_option maxRecDepth 524288 in
private def p33957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147438d89f508320754090871913ee1c2c1998639094a23b634787bd0f7e1c7438f87430e5a1e8c07380710aee02c4081906911d9007e38a871b13ea1c644fb801f0b62005c49749ef80ea187e39683738e3e1ce4055401fa11e1c5438d89f50e2e27e42c885870c3e17542e9898113da007c4f9837307b200dc0278051103a229409081d50a3a0b044f7872b0e3a1d0c074401f8e2a1c6400f89f693e71c5438c89f713e2129438b89f90c721c2c34787bf0e3e1cb438d89f50c3e174c4f685d51302423c2c88587215227bc1a583d893df00dc027881d0242429a30fc7150e3227dc38d89f50e2e27e438590a90c3e1ec438f87bf003e27bc4f88639094a1a3a4f7c7150e3227dc00f835f13de127c1ad401f84c60994497801f10b127be84787150e3627d4854861f0f621c7c3df873915021c644fb871713f21c2c347868d0c7627cc4ea80a92131187e38a871b13ea1c2c2c8857f0c4a187c20585f7080227ba854c1d303aa24bc00e881c93e7196c38a858d0afe125c24489f286e7423c38a871b13ea1c5c4fc834913da174c1b98bf6a14f106403a508f8e2a1c644fb871713f21c2c1968327063e174484785a30b2e167c33b8a7f17fa2fec34286390c761a0c4f889d5010e089c04288a503f6216428e82c101561cdc38e87430f96039436980b10d420aa2852c11f0155428e0ea84190c49428615d86d4a13f0b0428e868f0daa42763de909b8f9a1f2a84cc08510b1425e3d8871f0eb205823d3c4530f4e1ef284ac009068d424e2618473088142461a48376a11f1c5438c89f70e3627d42d8892f0b5e005c4f5508d8ece1f043e7473f8e4e1cfa845c0e521131d0c38e87370155421e28e80e8a10b00241a15083956e06045c35081854207ea83fc02f070941f660181ab174d41ee15080d2a0f319dc6035077846e053a83ac7150aae1652839c5c90d3d41c62888535207d225e83882b70566225a838c891057e22da837c3150d1a41b68208778a07f40fc074504b8afe1c54825506b835231d2834c31f0afe045281dc57720761152832c57720ca1bd2833c577201641963eb879ea0b70494292905aa0c71d9410641d985e607640db5061824a0b1c1758334a0bf0bcc824505d83ae066a82dc54b0b29416611d81f08c6b1c6c2148634a0af2a9c5558334a0ab1c6c31a50538eee0c52828c61b0c05413e1c583faa09b0e2c1ea5039a0720c52825c611080141260fc8248a08f1f5c3a050458e4e1eaa821c5f70379410638f87bea07f15dc3a187cd0f4140f680e80e28a5f0494297805101ed40ee3d087a78f9a1e3a3c4c7250f4e15da0c4c2bf03111d762bd83fa831314642ec818907661d743d48788a0731dd43ebc7d90fad40de1c58502a06b3ae426a8eaca0672dcc5b88334a063168c0cd502f894a1152816c46f044d40ae2e6869ea0532a7c54e8334971f2e3c5c88334a04f03a41068745204b1f043b35023827a40861658226a03f168c2d483ce821f048c087501d8e920c54392877ca0370bac1515019842e07e280bc2170111405609182ef021d404e1609008a023085c0fb500f8df619f2806c7d90ed51be638685430df1402e38686f8a0131c3c28e831501d21ddc803c7cd0e854016389862320070c543d987b50ef5400638787130bb93ffe232843e9ffb15dc3cb87d90f3d3fee0d4814a9ff31c6c38b871514b217ec52949258e361c54198831f124a06dc3084ff7805a3fd60d4817a9fab16d41ad4fcf87b60e224e4c71b0e3227227e5c3db08e60d727ddc0fb01912a661f3838894c70d7c1ac49c98b6616d4531496788fe0d72492c7170e2a249435c4927801204ea492c7170e2a130c49389670d7609e44928b5f17de2f3c01889c918063fcc60685a71fa927265f78bcf0b3e3fcc606492584f224945a780311f7605ea492c31f066206e413c85870afe140c38d858d124a11c454c859d0b4606ac7e08b6116b22d045aa844b0c36272254ccfcb15323f045974a9983561c6c38b817502fa06042fa83c31f822a627e5cfcf1f823f2c5978fdf830605d2492c2790b32167c2d38fc1064e0cc40cb832d02d61c6c5ac8b2f124a2d524b3c7170e2a1aec13c859b12ce3f7c5fc496784f216847e782790b520c9c2d08331032e0c7c0dc896716be00c47ea49678b360cb419885a902d61c6c38c861b0356272c49589670b6a270c1a589bc924b055c0c1861b12493fce22584369f9f3f3c5ac4ff188fe10e27f7c28b1fc93fb60d581769fd706cc0a749278e2e1c5427c89270d753fa60ab814c9fcf08dc5924fe5847207c27f1c20503dd3f5e0be8178968f00d41c349678e361c5c7eb8966924f09e45a389269fc30e7c1c34b4783563f040bd8035168d3f7e7e08b54924f130c38d871717c200d449385a10b46165c5e78b8917f200240ab8137070e05f41cb85f4924f2f8426187190e2a249c33b8229029e06a457c4927980600d438c8331065a0c9c6078387073e2f3c2d485a50b36065c5c4816b181a2fe40c1868102ae249a7eec0331fb70f941c44fd98452053a7ebc71b0e2e175c2ec89cc92cf259c2e989649fab3f047e9c1791fa3060c5c44fcf9f82300a7e6c18702f13f2e0d58b5e9f9300d40bd4fc7806205ea7e2c4930ce93f0e1f2835c9f8300c47dfc1ab02f53ef60d58bf89f772fbc0d58b9c9f7310540e985b30c45) (ReplayFast.packedGroup 6 0xcc403f49d58e2a1c6438d8a750b220ccc198841913aa209c1e1807e92b71ce43e087a291a3277438c87150b4224f428a89e311a20b044ad89ea8e5f1c84397495b8e2a1c644f8891f11a216442bf895b14ae0fec1c583c301aa27b24f8c57f06660c7c08b49ed8b22161c1e883790e321c544f6891f12b6295c1c58a71016e14ec5a080e508961d2c26d879d8e4e1e724adc7150e321c6c53a800d002a004c4138a3712b6173c02f85b315e127b62bf8333063e044a4f5c5a10b3e27aa4f1c7190e2a22fc04089e30c7e27ae5e980150e361c6438a8a3706ca2fec00985ce93bb1c6438a811d023e234443388bf01022a0c31f89e28e9b1f643a649d58e2a1c6438d8a750b2215fc20583fb14ad24f62d089dd103a007438a85910b1a0cc419685a30b2e0ddc4ea863917a62fec19c85b102d624f24eac5910b1a0ddc38c871506620cb44ea8a37178e16cc0b5895a93bb207400e871b0e321c542c8858d14ea18e42d08bd3067228cc2cb837693ab1c6438a85910b1a0cdc19c8377146d23b605588ed01d126be35d8c0a932b2c6c5db832d063e092c603823b003d2436846820a8f7f1c6c38b87150f7e243453b4981851a07ba4a2c5b512ad24be2d8893c917f1c6438b80830102196240ec01d0e321c542c6857f065a0c7c2cf89810492007c33b88bf103a125c49748bf917e1c6c38c8715128a174c53a49818e321c5c38a858d0afe0cb418f821b03ee196412784671f89251638d87190e2a16342bf832d063e092445f801f0cee174c40e84970cc22992497c7190e2e1c5453c866114d124362eb89ae8f7f1c6c38a87be903b2eec7f38bae8f7f174c2ec89a886e703ac282401d8e2a1c5c52683730f7e1c6c523801d0baa1ec44ca4777865a0c9c816401d8eee00dc00e87bf103a166460248bf976e0cb418f8ba704922c6c431c237003d1cce39387328eef0cc41b987150f7e1c5c526871b148e0c9c0cf89950baa420a00ec373003a1efc3d8401d86e61efc38a871914961c5c526871b148e26542ea8bf70b5e16c450f8945003a015c84143738f7e1c5438c8a4b0e2e293438d8a4706e625142d88777132a17542ce8bf68eef050c3bb482386620c7c0dc47778e321c54525871b148e0dcc4a285b10e2e29344ee863b0b4e16745fd437386e61c5438c8a4b0e2e29343bb863b0c722774520813d010e01623bbc373006e04ac38c871514961c5c52687771046218c45f80590a3a0b0409e89dd04be0474813486386e61efc38a8717149a1c6c523804b125d1dde3df87150e2e293438d8a470eee04f44ca85d5044a30123bbc71b0e2a291c20c81d502420dcc01b812b0e32292c38b8a4d0e16277415d825f1302218c10687650ece1c7438f872b0eee1d140388315121a421c45f490d8e321c5c38a833301d6020c8348659121a04045b049818e321c5452584ad04be1c5c52682bb0e36291c20c81d502420dcc01b812b0e1615fc199831f041a1d9438e872b0e6e1ddc03880a7062a041c08b890c86e71efc198832703360dcc38a871b148e1efc38b8a4d125f26542ea85a718090dce38a871914961c6c523892f0b5e287c2d88945003a208c3df8717149a18ec31c89dd148204f44ca8373130124be2ce83270f7e0cc438a871b148e1c5c5268bf70baa066c4ca47bf925e168c38b871b0f7e17d2497c59f125d260604388be925f00dc38d881d0b2e1c5438c8a4b148e2fec2d785b1143e005c4a2481d8e321c545258717149a18ec31c881d13b923b63a187cd0e6d22962cf8bfa90b31c843d9481d9482021c04288bf10c6047428e82c101d212b413290888f7f0cc419381948f630cc43c1c327032d0dce06e817d0baa00fc02d8ab6803f1c6c38c87170e2a1c2c4fc89f513ee007c4f58415095216bc4528859023e09943c18981039e175431283730f611e0e38a871913ee423c38b89f906620c9c3c1863b13aa050c0cb47838e2a1c644fb88a510b2099440e871b13ea007c4f585af09521054847871713f21c2c2c88587180a1a3c2e987c313da1c843c1836b0f7e0cdc1ec48a5925e1c5438d89f50e3227dc00f89eb0b5e12a4847871713f21c2c1988327150227c4042808313aa229415d825f0d1e23b43de819f0e3a04ac83149f1925e1c5438c89f70e2e27c44fc4a81903a24bc38a871b13ea1c644fb908f0e2e27e44c085d5180a27c631d8a80903b16644f847bf806e1c5438d89f50e3227dc00f89eb0b5e12a420a870b04ca1a3c3df871f11da047c39688a5009620740ea807491db00dc38a871b13ea1c644fb801f13d616bc254871713f21c2c84f88ed0ba6207402789ec93e318dc49787150e3627d438c89f7003e27ac2d784a9211e1c5c4fc85910b0e2fdc2ea85d3130227b44f883d9006e013c028881d114a23b4132825f10b22a0604289d493e311bc497c7150e3627d438c89f7003e27ac2d7871713f227c431c892f13e7166c2d28bfa925f1c5c38a89f90e3227dc4f886390e3627d400f89eb0b5e423c2c88587150227b41ec803713e616644978c0493e7161c2c8908f0e2a1c5c4fc871b13ea007c4f58a8113da0f6401b871913ee16bc5fb892f8baa26040278051103a22944f9826304ca24bc00988589503174c19c8bca91db1c5c38a89f90582147438d89f508320754090871913ee1c2c19988ec93e71c5c38a89f90582)) (q (ReplayFast.packedGroup 6 0x247438b8a770e3229d42c380950126299400f878f0166297c21d86bb0a0902ce13284ad0582147408e87190e2e1c2c196831f088618e45b080e50cb2086c3a180b304951e3e39b87150e360c7c2bf83330226247404a871914ea12b401d84c30e2e29dc160851d023a1ddc52f863901ca1d1438f843908a71e4422947778e2a1c6c18f857f0e6e0ccc089891d0e2e29dc38c8a750e1616342c384ad04ca02540498a65003e10ec24a85050cb61a843c786370c7611c44f085a903e61dda3c7c2c10a3a1b4484e868a81671c7432d87bd0d1500ee38a871b063e15fc1998113123a1c6c38a873701661644198833300a201fc41280fb151e00ec0014765800a000a39bc7150e36014419883270eca1cdc0ca89a88e6f1c5c38a871b14ee147408e87370e3a1d0c43180510b220ccc198803f146d1d9638d87150e2e29dc38c8a7505821cdc38e87cb0a3a1c2c3b285d10da61a8441389e10e860474193831f042e0a94072829114291d963b287370e3a1e3c38b87150e3629dc28e80510e3229d42c8858713f20f6419b834914be18e481749f98e2a1c6c38b8a770e6e1c7400e87430a3a04740288331064e218c023819b13511d9639b871d0f961e3c38b87150e3629dc160851d00a21c6453a870b0b22161c51984a90eca297c31c86d50ba216a41ec801d067211523dfc3d50f7e00723b2c12b0e6e1c743b287430e2e1c5438d8a770582147408e80510e3229d42c883330662218c50f89e113f228de03f882493f31c6c38a806d007e27e44d44a1f8c76097c10649f9827a021401049f78a3a27be08e80e88e6f1c5438d811d0e3229d439b89ef10ca12b413280a693df1c5438d89ef13c21ef438c8a7513aa02145918a5f044a12944fb82630026255a4fbc9d5164620740288a9306620c9c38a87190e3629d4385868f13ee209401f89a90be2067a4fbc019003614524f8ca650cc2007a4f7c7170e2a1c6c53b871914ea18ec0fe80510b22161c5918659103a11bc2cf83d88eb71ed43ad48ed823e23b24f6c31501521de439cc7c10e71273e3bc8314857f06dc4e741cfa0da0c52083c71b0e2a1644825861480a31c5438c871b14ea041c4328265095a00dc38b8a77064e014418382c1057e233c4d480eb0a5e012c00e882508262772028c7150e321c6c53a810710ca099425680370e2e29dc0e785690a3a1464467801d00a201344d48825039a277608f89ee935b1ce43e0872c8823297c04389e0839f1c5438c871b14ea041c43284ad023e00dc38585910b1a161c2bf8333063e045c48e89dd135a27b404a8a6507f6124c24b8a550cb627d40e789f10876119453683cf003a0dec2088bdf15c640fc3df805f119e012c41249f1820e1c5c38a871b14ee1c6453a8a5f011618e40758b6101f62bf20e7c7150e321c6c53a810710ca0994256811f006e1c5c53b870b0ba2073c4f88a5e93eb16442c3881d0b3e16941e749ed8e2a1c6438d8a75020e219413284ad023e00dc38b8a770e16161c2bf8b11014e27d439b86370e3a1d0c3e588630da2233c35080eb0a0e2c1426c8a6c935b1c5438d857f063e0ccc08b891d0e3229d4083886504ca12b408f871714ee1c2c4fb83bf13da299404a8ac1014e27d439b87390c6e1c7438f89ad0ef2233c0758051009a2c144d488250202073418a49ed8e2a1c6c2bf871914ea041c4328265095a1c2c2c68493092e10bc32d89ed0c6e119c34587a714bd27b62bf858d0e2a1c6c0838865092e196c249871914ea0994256811f006e1c5c53b870b13da10fc4f8c0ab125e1cdc31d89f093ef1c5438d857f063e0ccc08b891d020e219440e89f5012a29944f6839293eb1c5438c871b14ea041c4328265095a047c01b871714ee2c8c05386390c761cdc52f89f193c21c74043874310c6233a4f6c7150e3615fc18f8333022e247438b8a770e3229d42c68493087613ec52f863916c22bf407d8b2293bb1c5438d857f063e0ccc08b891d0e2e29dc38c8a750b22163429d85450a8229b452a8a6509260fec21d84fb0716297c40e863916c2040c57e49d58e2e1c5438d8a770e3229d431c863b14be02144f047698fb21da2083c0370e361c5438b8a770e3229d4009801513e200344ab85cf0a2a2474412826314fe2c5c57881d1020e03ec8098b5501d6233a4d6c70b0b22161c3a187cb10c61b5401b89458ba20f6249ecb230e361c542c6857f17e2124c2408a64925f0994345891f81561f1439ec7a90e7923460e48624914b22941b28fbd174522965e781ab172d219e5ee83e517f1218e16080e888231c6c38a8411080e2952413c63b21411c86392811f0e7a02aa0e7c1cf0c72168422185970b2216341bb87210a2a2292390c331065a0c7c009816b011a089410b8b23175a2ee412488628a2b1c6c38a85150b5e251228ac71b0e2a24bc51941cf8b4224f428a84430e361c6438a8a7513ba234443384a70116275439080370786014402680eb135a209c0e787190e2a1c2c2c8857f066641a41fd891f14ae151402f857700e21cbc3d2472193aa1c6438a870b0b22161c1998331064e0f4407b80b10e4201fc1ca8a57104e0334067891f1432151402f82db0aee042c4f5c74d0f3d1c8638a87190e3629d438585910afe0ccc18f838b14e2278c41381d5080217dc31087b30e421e942bb853b022e247a4f1c5910666) (ReplayFast.packedGroup 6 0x1c6452885b3144528e60178388946f13ec1ca4a318e2e1c5427c86b8924b13fc492494f929e303a494c719125124de38d8719126d272627f86b8937f272460d492d87b60d72495cbfd08fe2faa494c92b137e24b42d78928929b06a40a7493b8e32253449d4a2f830605e24e4c47f17e9253e23f8bee929b1c644a689c9129d24ee4a68a2f0b6224ea4a9c7190e2a007c53885b112a5289638d8717003e29ac3528a0a943f130c21c4a198d8a1aba50ac71b0e2a24ba502c35f02a2173a495c71b0e3224aa4fac9f508fe1224589494d8e362532501c035071127e61ed81a10c29255638d87190e2e25524a6c94d139228b24facbf309022c924f8c48106b926fe2d885b3137d24ae4e5892b0b6a26f24f5c48906b927860d5814e938f251438d8715140617ec5024949890210e24a3c0350e2e1c544e389c50d460e2249bc947129216bc49b49d5846e07c24a7c5af129d255653989550b6a28c24e9c6a90d4e06fa4ddc03509860e224d4c3e5180526961488fc6931b00c40bc4965806a05e24b1c035070925764b285f912c5256e44880411031255e4c286a5134925162ff85fd003d24f65af82911825018602f806111c524d610b808e803b007438d8717147617e44c685d5147924be4dd8a250bf62882490c0fb00d502ae08e82610155247e38981d30b66189248ec1e100fd233e11c814e919b02b404648bf85aa1ba245cc41b209d222621185210b29188e38986228caf195c29486e690d31c5c139864b0d3521960f0819a90c70b0436948298af215f41ea48278962154420e8594904b0ce420783b2903b15dc4f5810c8f97047415a80b901c91e762c4857905de045a3abc10909ba1e743ab40a78942025405340e98242010428d80e88f7f047415e803f01d11ece233843e8f1f099425687678aee256c053461f82420994256861f00e51d261a885a107a91c2e131816086670efc02a41bf8e2e1c5438c8a79003e1c2c19985910b1a15fc18f8767147210542d784a9022e24840df8af1162e1e3c434800d002620a44ae81d500be098c52c84010bee188c3d987b50f861d24346478f82361c5c38a871914f212a400f85af0e1616342bf8265012a29a424b865b123e1a320dfc7170e2a15fc18f8333022e248408d801f0e3229e43b38a390b5e105438d870b0b220cc43c785cf1052004c0ea88690f96188c2fb8401037e1efa3e5c7170e2a1c6453c82650952007c2d7870b0b1a15fc3d987b50f861cec34680a90e93196c24487488f7f1c5c38a8a59003e274c2fe881c8ecf1f2c3df85f7003e1c5438b8011105210640ea81210e3229e438583330b1a15fc18f8017002a045c4ae8869124216c413184ad0c461ecc3da87c30e761a34054865b0ecd207638b871514b21c6c4e9861500c22be23e5c7170e2a29643e5801f08161c5438b801110520754090871914f21c2c199857f063e005c08b895d124216c402f862300e61edc398c7a90e611f2e38b8715003e0cc418f85f70bfa06fc4e947bf8b2215fc200478f8e361c64008800f0b9d1dde0ea841900e11d9e04a8749892e29a23a1c18317051cde0c18b808e4f060c59747258a3a218c36a87d30e3f1ea43a4405180a2233445c80bf111101460288901016e284238ec34907b1114e229829105162ef228ac7270ead114e5b3828d167110462d88263057f400c3124113803e1c6438a8a190b6224d2028c0b9016a246a01dc29102f1007e38a87190e3629d400f88cf0076014445f8865023e1c2c256892f0cb616342bf832d063e093c24b89f080a300ec02883330e2a1c6c2c8857f06620c7c03f8afd022e209448e805d057d00ee38a871b003e233c38b8a770e3229d431c863b0821007e38b87150e3629dc160851d0e3229d42298a5f0226007c43284ad0075007e089801f0e2e1c5438d8a770582147408e80510e3229d438585910b0e0cc419389d5010a278407287450e921c7c39287670fa6287c36a812b0ba2067c3df4113803e014438d87150b22161c2bf8333063e02c4089891d016a02dc50a8a6d0a061ddc43289d513ea119455d8bd317c60f441d0801c88a7007c38b87150e3629dc160851d0e3229d438585870afe0ccc18f8639094a14540588113123a02dc53685070a061a8421786d10f9e1c7c22945158e2a1c6438d8a75094a1c5c53b8639003e0b0428e811d00a21c2c2c8858701ca1d143a4871f0e4a1e443e984550daa0cdc1e8801d103a0eac55d446f894a00ee08e82652115007e38a87190e3629d401d8a5f094a1c5c53b8639003e02c4160851d023a037438580e501161d0c00980150e3a255c28a87bd04c61a3a01dc01f0e361c5401d8a6d09f602c439b871714ee0b0428e811d00a21c2c2c8858d0b0e11bc2388637103a03941ec87490ba21c943e986d488df1c6c38a858d0afe0ccc18f811709262474532809510ca2754237893c8077130c2bf831f0666007c06e811701a9007e38d87150afe0ccc18f8113123a007c53680b70076219438a87190e3629d413284ad0e2e29dc160851d01670474845403b8e2a1c6c18f857f0666044c48e80b70e2e29dc160851d023a014438585910b0e02ca00fc7170e2a1c6c53b82c10a3a0474028870b0b22161c01d801f10ca02ce4ea80e516c21d2440e87250fa61b542d28944803f00ec38a871b063e15fc39b83330226))) (q (q (ReplayFast.packedGroup 6 0x7d2809cfbd2013130c1c35003830604ea7fcc1a902ed3f9e1b2835a9f9f19a4331870d05c63f1659c86f69f7b05e42f08279151d3ee63be8bbda00e1f2a5ddc3e707092ee6221843497570a5c0fc4ba385320a7c19a4ba184f205e25cfc1fd02892e5e17a8116972b0f9c4f54b9388fe2c125b3c1fd03dd2d8633586ed125a185a5a0cb0519d12cc63768616965f05e409d8b1184f22c42541c177070a177c0d08a82961305dc2ef81a10c32184a333c20503d9057e002813682bb05740af8e7708fe10d433385a71e2d199e22585a91dcd08d642c862082bf057c11a866694ef112c21a4235846a11fc3ba84350b4e386422585a91c1908d6058847f046a29dc76c8b31045a08a410c86690d023c6a53bc23508fe36d411d86690d02169c78d423588fe02c401a86a1046a2c245a38385099613141ee84350b4e29dc34084470cd2198c114870d05c61bdc5978b398f121f82584cb39087129de2dc8eda846b00d435084350872132c2628b39070a29dc34084470cd2198c11d82350e1a1bdc58487e107ba1e2253bc0350872130c59c838507b6169c6db823b14ed11f613c847c96730e7c1bd85a9164b27ac6d54a7783e219ac13c86ed0d7a183c36186190bb529c6075805894d7061c1d285e08ccf05742178a7714d6199c6fa4a6b854242041148a6a82bf057473a815f1daa085c1168e130ccf11fc3ba422d854207e20afcf0b02ba39d4333803508fe10d421c84cb17422e7c35081f1046a08b40bc81ef02fe06140af8a730cc61f8c37b466782ba39d423f8439098610d4333823b1b611dbe31f81ee8ec70e941c2466784f207b40af8a710ccd057e31e85a71e1d05760af815d1dae11fc3ba8e150b730a8484082df845211f20aec15f006a1a840c18763045205dc0bc900108fe1dd45928b2f02ba04d421c835d06b60dec2d985de82bb0b7c12982b10ede0a4c340900d14ea05740e485b896633b648408e16965f2e4c8408b308edf0ac4149876f204a082a592ced52102384a3b1c183006a1d8c0bc4b23843607e2589c61709863f3a588c1fd03f11dd626a843882bf057c3ba823b1b652c161f3835c950303ac04746878c4221643d0415f806a060c0bb8775045a08d40c1803502f209e40f5827b026a07140af847f0872130c2658a710cc640042d886810d0e2a042ef4afd89862a3a3abc11b0ead10460e9841091a3047481f4863823a40f2412c11d20e11e3e08f878e8e4b047439247d98e1e427a3e6c26920bd1f0608e900888df145c23747b5823a404a055c4a70155029e08f80a68f57144c41247a98e1e218a3d2c71311a11e8e38c90728f031c64815468f8e221a3a346c7110d191a26388868881cf047407340e5823a0392071c11d01c51bd638686f48def1c3437b46f38e1a1bca037c12100dd1a2e388868a8d9f1c3c3674075824201d2038c12100e11876389861c8c4b1c4c31240a5823e0292054c11f01511b4638786d08dab1c3c36a46d38e1e1b4a310c7130c411dce3c087728e971e043a5400b8f52002a3cdc7a90f351e163d487848eab1ea43aa478d8f6a1e323c3c7b50f0d1e4e3e087928f231f043c847998f9a1e623b6c7cd0ed91e5e3ec87968aef1eac2bb47a18f4a15da3cfc7a30aed1df63d085768ef71e7c2bb43158efa0c52391c77b0629002e391800a95831c6c38a860e8213046c084410b8236042a039c12100e5043608d810c923f105448f48b98a9622e232bc7170cad22fe38b88be923b04a448e477782421dda3e5c5110f952aee38990a2956f09bc8114a93928a3fe203fc12900fd03de09280f6822f048c08b46338e3618ca318c71b0c611de63898fb88dd71c5c375469f8e321a7a384c7150e111a7638c869c8d371c6434d41118246044208ac12302291c1e38a87068e0b1c5438247038e2a1c0a374c7170dd11b9e38b86e68dcb1c5c37246e38e2e1b8a297c2d10a5d057e5cf8ba102be0c543bc87598f821d62547c6c30d7d2a061d18a80950718641ed861295030e6c1cf8a810eff0c542bb90450efd2a065ca85a5175529de7398a771cd929fe07580d894ef1dd411d8d928eeb1d8c0f8440388061dd479a8e831fd208fc6df4775919e1dd411c8fe502e60ff23bac2391d463f943b1c27914d511f633584390dda130c3604403880611f47a68e8902ae052c0d48d3288fb00d423e8e85030605dc0d48d2e88fb00d43b1847d0ed7060c0bb447d806a2db45b7817702f605fc0c2814f047a08bc18a87750efe1f643c0876b0f560a4c26a8439086e2d1c23e84770a260e6c2bb4763806a069c0d48a77030605e453f822f028e04d469882b108fe10e426584d505261dcc3b587810fb21f8c3b1820b0d0216e433187130ded29fe0d48fe91a6129de0d48d0294eb1dd418a4a73862a1e043bf4a718dda1b02201c239080629c40a781a91a1129c67f28279047229aa536c0f901b529ae7f884c30d821bb423f866a94d303ac04780d9088629962618436880700d41fec14d03da04c400141c1880615f41fe41bb83760c6c0e049218056248252fc02f15311d7e3ec875e94b311cc21c4a578e321c542c6857f1f8929563628bfa93931c5c38a89c8949b081409a4a4b9fb219da1a6c5910b1a0d341bb4a478b2216341a58376948308a4511c27903f528863408668926f1c6c49b8a230b6a16c45104a238e36) (ReplayFast.packedGroup 6 0x2b6c1b28af0a1a32f641b28c00914b16342c88377020e15fc4b483f920ae28541f288a5128d415e0838bf920ae168c5c45057820e2f3c1b280090b3e30341a2844308962fbc819d073087925a6083871b0e2e0cc419385a10b2e43442d190d9032a17d41cb90dd064e0cc40ca858d0b220ddc38d8715142a266c55a818112bb265c4ae8968956b0cc41968327063e2e0c1b2903293370cc41968327063e2ad41b29056932f251438d8715132e17ec4cd50dd979e2fe45c490db8012434a86cc3c30721285638d8715142a25144de85f91381057e0c0815ea1af009c0bb50d5800e434e1b28342a1a316442bf81070801433e198832d02d543363068708a19704843d0879f0e5e1ce4039830b2149432607b82cd011914ae29582c701ed431e28f8506a18b186c2ef4adb95ae2b6c2ca50c389fa10fa851c035214543060fc82791f812c5e0a88144962b2c5c58a8334a17f06ac0a550bd8da2426c82950bb890610d2851d0a302ed42e61cf8347070e42de22184c3087d41c611f814c8f37110c21e4771852613743cd8770969f13f42204ab38d821aec291907095632acc558833496972d3c5a58334a16b112c32350b38d02190a858c42520a942be1d2839f190d42b61d2839f18e9084e1098baaa15736ac2258db6a153078c3184ffd9ffa1372853c6cd0a1e1dfa850c47f06b540e681c86f6a13f037402441f5884e24720aed09f03ea057401a9099006a39cc0d5814f02f608a411c82792141428e1c285d70c0542860fd8e84a13f07d40ae8035030605dc0d581af2132347284ec465087942661f2838909861104849c4731f85422e1cf8346a1131b0435c82c90dd541c616786eaa07f09b434d5013a11601527dec43f087a0d44277901296130e5c8044251872e0d42126c251063209320fac1f5006a40fc3bc83e71a1e00d4844903f0ef20f9c1ee9071073e0e1c261853707b607d47de817f030a2c24117823d211e130c1cf844108e60d6c1b28ac9158a1dfc802850f0bb52c2622084731611423e1b1847906b540fe0fa9071207e2e54682503fa11207d481f8b951a1d40fe01a85a50b362e5481f908d847e334281fc14f207e0684239844109860e241ed86170dda199468586811a2140fe81f814ea1170b440cb5071a11207d40ae9070a11307d40ae8e73172a3402839c47306b541c668490631b352c260a7866b0eaf068459845b98a761d5a201c461087d07d601a86a1030607d4004839f070e17842ef8343068e04ec09b850b057618fc2dc43eb87b62c220fac183006a100c0fa83eb02ee06840d4859b1a86422c66b43eb880607d42cd908883eb060c01a907302ee06a41f581f51a7d0fae32d9071072e0faa0fac18302ee06a47f481f5047e08e466a508b847e12245b05073a0e642265ca8d18a0e700d48398387210f130c7ff50738cb60e5c838c465087a0d4421f854906e2125a5cac3e714be424c1ae44038306057401a81770806166c3344403830600d40ae81770ba20de43508b95080606a40fa8d58972b34745ca8daea02712c424b4fd589c613bc2ca4ba98c3217725a0c23f1fd119a677181a91a79118e231843c898b00d4001444583fa07b21f4c2a114fd0f7e13c8a7e85bf035409280f10b2908c626a8388838b110c21b415d82ba071416f9071202505760ae82df038a404c23f8b40838b057433482df006a1a840c1817702f240040d581a7034609e40e283870bc2130c26a86c3056e1af4376847f0cd608e41178147052604dc8068009179a29d20e2c183006a05740bb81ab035219a416f839f1a85057633482df006a1a840ae8e7916d22dac737839f0ef20fa41ef83871b2613142418435088a112c3cf878920821f4c0e2861b0bf219ac33182310d1d07162ef85db030a1b420aec66905be2a0c0c185d1006a05745d48ee90b5a0e7c12d81c502ed096e0c18964838b0b64004813b026e0d0c2ef82b104b6071420a90048cd30b7c3348fd508fe2d04838c03520db0f941c2506984ca1dfa5a0c1ab006a05dc2eb8b410c053f567ea901388fe0d741f38d0e9fab10bc2e8803506f21a840c18177035206ac2cd840303ea359a541c47f1f8519a623f8fc30ba2166c0ae44eb835e05da1abc3e506ad0fae0c1803520250b7e35085f705be13ac7ea8a8302fe061423f83eb047e053c0d481a70cd10fae668803503520fac7fb4a839faa00d40bb8a8303520e7c68244eb85be17441bc8fd508fe39bc3ba8df520d205f40c38c5d01d6014c02c8427079e15e427580d901aa0a7c08b5069873e2a0a822c23f208a053a831c1a920bf08fc0a742df8b360b7a816c03502ed3f5623f8fd487d71dd4816814f07d608e411e822f05261dc43b687550fb6042437b80650cc6048438890528cd3027c050866b0cd21dd408f82650a8e042c386904f8eaa0c52822c23f207f06845b0503d87b62cc2817d0410fb940b6035814f07120b8411c823f09960a4c08487550ee12a0e01a8a82a0571e343d05027886a000c19e835a9fab00d40c1835d07b62c245a0c37b08711de61cf83848b731de4368909b0f5d0b7e2fb842f0ba20de4350815d08060b7c01a81f508fe1dd42dc822921022d022dcc47f029a3f5433442df88fe00d43ba82df0b7237fa16fc18302f209e416f81faa04719a42da814c83eb055c0c18fe9026a05e411481fd04f2)) (q (ReplayFast.packedGroup 6 0x1cda00fc995124a19ac0df861b003e176c1cb839307220f6c261860302da1aba00fc9250cd606fc30d801f0dde2654362899d182a169c0c18b8c933b186c00f86a3133906fe49289950cd626bc2cc859d037e1b140c18b8a837f24940df86ef0b0e26bc2cc858d08a6166c238859d132a19ac38d871712c230545ea8b8d0896002452e85d7068d27160df871b0e2e27344e249af924a19ac22989c90c6e26bc3778a5717f927264ca866b17f6169c3a1499588a6295c4ca499d8e2a1c6452c8674932b249433584530d4226544e48bf30dde041c38b858d0b0e0cc419389e3182a1b144fe859b0b3a2f54238844b032e26724fecbfd0c3617724f1c5a50b32169c5ea8bfd171a438c0ab8bae9393007c2e981be932b1c6c38c89950dde06fc36289c90b3616642ce8bd3171600248718a050685272600f861b0e321c5c4d785a50b4e2f1c5c1800902760d1c0fe84430cb126fe00490de935f007c0df861b14a926568628bfd0bc216643628c14924b19ac22987170e2a249435c8393137e0e5c60d89af17222dcc4ca49bf8e2a1c6433a84730e2e249435c84530cd60e4c1cb89bf16e627242cd89e293931c5438b89250d72114c33587190cea11cc1c98397137e2dcc5c889c90b32278e8628c0093932f640048bf521be305a4dfc7150e2e1ae45fa85a90b4e2f6453b8c16932b4314600859b0b322f6460b800914f124964ca8924935f2fd438d87190b1a161c2d485a70b3a2f642388c171802112c30d868114b524964b084c30cd6114c38b87150b0e15fc28286bb124a2e7413c8ff116c600c44d78c15137e166c7f98bd4937f00c45fe861b003e0324063843702f20ba42a38449030a061c37a904713dd26be2d38a2f171926564b084c308a627245fa89bf0871258638c87150cea114c2c6857f092519ae0838b1b020e114c5f687190e2a16342bf89fd12c22d645088495180e26545db89c918161bbc0df8a670cd610d4114863903ee086c6024995820e301c38b871503d2278c4ca82790dde26ba508c7190e2a19dc11485f7020e2e9c83e814e93c7278c0f849fd820e1c6438a8473090619d460349e3820e1c6438a8229047641e24b0c10708a62fb438b871512c2302c35c8925174d26c6241843892c300c405887150b0e15fc193831f0d42135c14885050552284451285fb02f524f60158fba925313ec1c9490187b203ac06a44538b22114c38d899b20952066016817a812f23dc4748097107d1c9e351890088a728c4193831f146e0aa418f8327066228dc2298a3b0b5228c45608107033e2a7c2bf811513c6266c40c895d1279114e4b08a371462114c0fc8a31146e26c4560893d020e0cc4193831f037a2b3450a8929032e1c9c4ae49298b3a0504868892905222d52393c1070e4d26c6560893d020e16442c68331064e0c7c1bb859d032e06f44ae872796e60a443938b5892c30c7c5608331136206e44b049b1946e2b045188c1313622d7a4e3c183131926c60838c0300623f4c5e7810718061c5c2c8858d0b4e16746068377136a1b144fe4961938e26c240cc8d912ba258440c805d15f128ee1df839093bf119c21e434d87ca17dc1bc85910afe0fe430d85ad020e18dc38d87190e2e0cc41938a5314a218e431d8a4f13be0d3449b9051028206840cb85ab12ba0d3c2ec8a3a8d9b1b343bf508387ce0d6283fc3e720fd40a61ed8358943b1c6c38b8a1b0baa28725d6c47f08692e3e1cf834086ab19741aa49cb820e1c6c38c8331063e06e483e89ca96e7041c198832d064e0c7c6058183171d2bc632d86f4953f420c0c18187153d29be1a9843494531eec3eb86f493870cc418f81b90e362f4c5d68c0d073e06ac4e145158a2a15da513c13d032d274e38b871513a5284e0ab814a93a71aec13c8fc892a70d7c38c871712aa16cc2d7895892731c6c38c8a29127216c45134107820e16442bf90f107f62b024a8c229126707f40fb41139266044c4e9895292671c6c38c871712a2274c3518a13142e16c449949518e2e289453785b112a21a944984a6f8e321c5c53786a514192ad60048344955725a431049b586ca2fe24cdc331063e06da495cc0114622fac4da84350e321c5423986751255041e2d18aab0b42165c08381a10e361c5c57885f5072e0f0c8148343133643d455a4af19556165c0838331064e065486c83db02fa06840bb802d21e62bc2555c5a1020e068438d87170b2216342c3857f155617d40be817715b700b456d4aab8b4616845b9810703420f0c55590f58302435a331c6810cc529e638c87170e2a0d1c09d844b0c7a18fc5f98a78a0530cc41968327063e00240039028a1e70d941ac50f19046041a877c58d0b0e10ec23850ed8366052a875c02b0005229601a88a4a1d3426c3be50e789a610e24e6c5f9139943961c58500936b2fac2258bfa936326c438d8715136a26e2871c009026d2fce5f986ef17e926d62fc89b4a1c30a340f850df88960d1a083c597020d415e1468178959b06bc0d58acc92bb1c6c38a895c820f16840834ae3835e2b8a4b4c8590fbd1c863908314914b1a940bd41078b22041c2bf896907f216341bb9057142a229486ecbdd06ca2f02452c58d0b220ddc083857f12d20fe482b8a15006a1c5c38a88a521a243740bd82790d7543762c6859106ee041c2bf896907f2415c50a8587035e) (ReplayFast.packedGroup 6 0x260c44980b511b50dde43688dd017223621b9c43b0a050d361bf800286631ddc196c72f0e8d0c9e13284ad0d1a188c42c87c2863f08dc0f64141851a3fda083ca0f016a232a00fc4d91405005e38d87150cd6005a00ec4d9070d005e00f80170039007e00e801f027e0d3200fc01f020e05045ef8be1003a054418f85a90b3a2f7430d90dd0b750c7e00f8141020e2f7c5f08b7b030616442bf8331063e0ffc1bb4141803a007c08385910b0e15fc1988327063e05042cd85990b3a0f3c1b98197065a003c02b83f9153e0dde0dc895c865b0c9c1988107032e1c6438b8c0d17122f3c1cf818313260cb44c84373820e300c00f85910afe0cc418f837307f22a4c0dc89c486e7041c0a0859d0b3616646028bcb08a62e1c83e810718060dcc004801d02a20ddc38c871506620c7c0de89d086e7041c2fd88a506e5114e00e8151020e05042cd859d170e16646028bcb0012272c1bbc63b02710dce4e98c0a865b002431c834682830074198832d0282169c0b54357801204e21a6c331020e1e0a0a0c10706ee16a40a0837317ed050600e83770282164400f8587203e04fc2d481070b1a0d346018bcf073e16d41ab85af08a50d5e38c8717149217544c8434d8b1a00741bb85a902a2041c1a68bcb06ca041c38c87150b7a1a04603867508e60d5a1a6c34d0b1916d638d87190e2e2914521863b13b116362c8801f0b0e0ddc80f85a9020e3014606861b13850dde867801c837f135421b4113a0821e7a00ec377037e007c08987170e2a163435d8279003a25147ef83e516f500760df83270662041c0cb801f0b2215fc1fc837702261c6c38b8587003a2664529861b0bae28f41e7859b0e6d00760df83270662041c0cb801f0b2215fc1fc83770226161c2da85d9003a0f3c1a5859b126e1cda2dac1bf064e0cc40838197003e16442bf83f90b6a044a2c6c1bf064e0cc40838197003e16442bf83f906ee044c2c68b7b030616d6411895c8b1b044c1f281bf064e0cc40838197003e16442bf83f906ee044c2c3858d132e2a4c5b985d90d8a00741e7834b126e27ca2c6c3772146044a1bbc107003e16442bf8bdf07f226a41bb89d31816208c4a34377820e41f212dc44b068906fe00f85a90b3a06fc0838bf717be16442c6857f07f20ddc4d48936837f007c2ce85a9022606fc5ee861b04b62f742c8858d06ee255212dc01f0b522f042c88587203e169c5f1859d17ba186c12d87170e2a17643628be70d7609e4571817484b71c6c38c825b148624fc31c85b5068106fe2ce85a9022606fc1b9cbc7073e007c2ce886712c506fe2d385a9037e0e7c1a68bd2837f186c2c8801f0b0e407c2ce85a90e361c642c68a43127e16d41bb8a1a8227007c08387190e2e1c542c8858717c2300c1b98bf9037e303c33a81130b52169c80f8bcf181a0e7c12d86c518261ae435d90ef04f21d0c2ea89648e871c6c38c8a430c7228fa12dc71b0e321c5c52289430b622922089c10718062e240c183731712096c6098bf9003e2f8401a8ba10226130c52f8af884b71c540838c03003e2f8438b86bb04f2096a0dfc37317f2041c601871b0e320cc419387430b5216946068681037e1ec42ec85d3032e269a3d8c743020e0dcc5fc85a91712169460686810e321c5c4ac90b3025a1ec44d541bf86e62fe40838c030e8616a42d28c0d0d021c6438b81bf0696249460986c512a628d2492c1071806007c0ae8be0837f0dcc5fc87430b4a303434085a9020e300c38d87190e2e0cc41938a49037e290a3a1c37317f2041c601801f17c21c6c38c87170b22161c5e783cf073e1d0c2d38c0d0d0229244a08a430baa16cc4c88341028618fc4ed4743803e2f840838c03179e0e7c2c88587079e0dcc5fc871b0e321c5c5c485ab0012422c1a1844312a619640fe813b027217542da8a4288a728744c443738b362f3c38d87190b9e0d7c2ce8b890012007c5f0810718060e7c1a141bf8baa065c4c8401f86e6114c0838331064e065c2d485a70b3a04fc00f89610b2216342bf8377092206fc4fa893a837f24ac5e3401f803e06fc1b983270662041c0cb85a90b4e167409f85870b1a114c23889250e361c543358742924b041c2c8858d179630145fb844b06ee0d9449c47438e361c6438b8bcf181a2fe422586c514ba29842d8894a86e7114c52b8107003e1c6c38a899b0c22300c2298373037e16342bf8491129e1d0c4cf85d3131e24945c4898b0b3616645e789bf1819262e38c89a10e36267c5fc8a470b5e262a492c5910b1a16a42ce8377179e26d44c54743820e300c38d85910b1a060c2ea8b890b5216741bb8bcf136a28b21b9c01f08a61c6c38a83730cd6295c38b858d0afe12444a789a286e7007c38d871506e61d0c2ce866b17f11d0e00f81070e361c544cd86111fa2300a39bc1070e862fda1b9c71b0e2a16b41b9866b933618421b9c1bf003e114c08387170b2216342c38c0303062e242d485a7179e11c41bb8c0d136a112c5154069805a01a20dfc453003e2fbc38a871b0c1e2ba40838bed0c2206841ed81bf03062e042d4859d178a43cc5f541bf805a05da00fc4530cd624944ca801f06e61b140df8bf086e7007c4ca866b08a60dcc30d8beb0b3a1cda1b9c925003e114c350899502fa19ac2c3857f06620cb4193831f0bb60e5c0c38ab107260dcc02c41bf8b4e)))) (q (q (q (ReplayFast.packedGroup 6 0x2284457809304ae128424587950e7e02a2144c123024a1b22140c3550b120c9435086e90246049414082890d9302fc05c86a7110d0a263508581063a1c1432d8707025204945b982890d9216d405b87f708321034459860711551b2618184ad04ca162419286a10dd21c5438784d1099204a408c81250b260cbc2e687890b5a1f1482a868b0d921dfc41680b70fee0754459482d8252048c40481d511f50a262c483250d421ba438a83030b020c7438385f70e0a196c416828896e7048c09288fd016e22d238ac123024a1c52416c129024a16d405b82e50fee226420c8609116516d609481231012106420688fb0c0e23ca181c123024a049c41680b7107d0a2617f82fd060613442648123023204942c9832f095a17343c485ad0f8a1edc82a868b0d8a188447d80b711650a063508581063a0d5438385f70e0a196c2c483250dd204a409181190b260cbc09385b520aa2e0414088f9103e283c4308a0d14161c3c1608265095a075420c8b730e7e29cc07e80a8850304a4091811905020a2442180b5122e24644088b7b12292e060948119024a049c45888cb11921ffc41a88c705020a245bdc70f04ca12b40ea841914e62dce3e387b90d161b1431045b58d42160418e83550e0a196c3838589064a1ba42d682910b692d7e46480b5122d255e05a851d1231210e0918125024e210c05a88348b9b1c4413284ad02261a322dac5f70252048c08c8125024e23e440f8a0f11622184506870f0a3a0994256868d0f861f1442c8a111416181c5008545081a1e221aac589064a1a843748129024604942c9832f024e01443868b5916aa23e440f8a0f116221842a3851d16be0d540e681d503a2071c4ab8a0b126216d485490550b92172c3058a0d13f62804256841700be432a1aac1251162162419286a10dd2283c28e82c1024623e42a382e9024e2184094881f0e1a04642c9832f0b9a0c5453987e32016196c5b98a0b20aa0d5450685c713f6105c255877e86ab04944588589064a1a843748a0f0a3a048c47c8547024e2184094881f0e1a04642568789082e10341aa4b73823229cc3dc812710c204a440f858f06561064508877f0b5a12b434e8a0c8b9b048c47c854705d2049c4308129103e1c342c7832b0232098412b826504ba24c44f38a0d13ae2d8c50584190b9a1a7454f865b0ce2281c8058a0909362ce22e6c5ad0b9a188c4fd87b709561e225b1c593065e172482a4b5f8b120c9435086e9024604940288b5916aa164c19785f70c62282c2fd85b5065e0c740dc472380e61cbc391424394ea1da4121410d8126095c827810c96b3048c09286a90d4a1c5a5aac123024a1a8c38ac71511fd2c6e133824e95f3130c1ca4aed9c0203ec6864ae9852a07e2571c02d1ff12b6e0d786028c73129431c868a819b0334566c52501ed2b062aa8114955f127429e8576953f09cc328869e952712ec2384a798062000a118c0330461299e1c9841b0729298636b86be94bb14841ea4a5b804e3f3252cc443011d295e0fc826703f5256620d88890882256421f4a55853a091c0fd4a518a5a1b8a50ec5930b120f3c51a438b947a04a40928a510716015450e4a538df6183a528c02d07220e5c0948125143a0ccc5248a5115da00048694a1d804e2872528c391148a16742cb8a4f864a0cbc0cb8a3e9493163c2c085930b122b6a523c12502460c9418e8988948b164c2c4859b0b2e0f62521ca2b004128fe094812500a528f601a802d15bd28d6094812500a928c601a8027155d28b636285e094570cac197816a944b0b043684a1d805a2a2a1b9c4430121067628f854906e506660cc83230339286e194832104ce40c40a24a1587e243ca508c1d50832188a4d6c265095a02a44d68072940b0174172810c93fb099434549f58ab6045a4f9c9f3202a07ea4f9c2f5132604542a7844093c7135c21b49db8316063c15649d98dae1aea4e9c48108692746221808a939b03ac06949c5938a0fc41f38f389397148c37449c9843a05124e2cd3507ca34b24e1d0550c2126fe1a984389373153435b8704936f183c4dac61703ba41524d7c3a1068526ae87486d09353134c21b49a78d8a1ab21ebc22111790f4e1eb858507a5268e33b867d09661a7a4d0c5572199267e2698388933b123c220499b8a961544220499986ca0d124cbc4f908812656136859f0d3d264e17a8555022d26460ef82c50559263e0928127202d262e016800293130a940694961824a049c045495d8aaa04424acc4af12ab154419a49538df619d24a7c39f12c5252e177854f01a20452330c35b0cc205324a3c2370299251613689438b2e1a7a4a0c671207d24fe259869c927712bc21d84949273159c2b785710d4a0b7485e478184ea1e0249bc2d704a6414a31dc25f0c761a2a495c55305ee19cc3824925a0aa23762cc86ea917b03cc04448a589821a7a449c4f9072522262908527087d0b7e1e08390802f005c16f4867802e3f52413c0171745208e00b88888f63005c4134783802e416a2cac01720c10cd600b8594855b005c19a42ab85560c5c15647438306293239bc4c320520e5238dc3970e330f6c1c84717820e246238ac0b7116d19ae01180028b6b16d44db45d7851a05ea2dac9b90d4626ca2c8c18721ad16362a382e920c9161e17486f68aff22f448480b513fd114e27e80d486ff) (ReplayFast.packedGroup 6 0x21840558a0d095a099405d8129103e025c08c858d00a2151c37b87e10fc61e24539840d038e280430589b28b1b164c19786310252207c09188f902321d7c30389b31402071c2a2840d0efd161e2a3858685fb049c0308861015628342568265017604944588129103e048c47c811903aa106417e80e101be277217ec12710c204a440f812311f2041608080fd13590386082841903aa1dfc18a80e10e621cf43bb80fb015104160ea810482c30754256826505820584082c10501fe27b20b0c2c10a3a10640ea84ad04ca1dfc07e878e815702ec030812710c204944588129103e048c47c80970b1e0cac08c83250b121e4c055826104ae097449889e713ae2d8c3b48a0b00a210642a381610dd61a6c3c081070cb627ec28e84ab0b1905860938861024a22c409188f9023218dc328864b140e041c28b84a7135502ee030812311f2049419285930b120cbc389870f1416249408340ab80c222ec3c980bb024e218409288b10252207c09188f9012e163c1958119064a1624197831520a6273c398873d0f2a426c3ac89fb0c7224c40558a0705fa1bac34f81070b5a171c28e87a902c2282c09584190baa01d44c28037033d18e603088bb0f2602ec094881f012e2d8c31c8419141522ee09188f9024a0ba417080510ed2279a3c9c12500c222c409188f9064a162415c82c113ae1e4c0834639824e218409288b1024623e42c78119062a414c39e909b0f2a27ec3c082fd140e145c25386390efd1e5639e86c98956429217ec6370c92041c28e86d0817704a440f81d103aa24c45b18a0a80c3025c09481230232049442180bb016a0ad440880610abe15bc2b384a7094212ac25689111226240c48b82fd0e160144379875b14e607440ea88d50d9224523adc58f0246098412e88d511ce19443c046f38b1e0cac09187e30faa1bd432d869b0c6e1924379470b8b1e0cac33686cb8d3a0dce2cc869a85fb048c09282d705ba23ac13ec76900a1018609180bb016a04a440882b51086046409282fd11aa0744130837300a2018448a8713083209f416b88eb0ed2245c2d889dd04c207440918125064a0cbc01b803f06ee42940cf873b02561d6c385427d84c209f2030c1290246204408c8593065e18c4303875f121e238c206806105b229f43914373908609840948123016a204415a81190e1a0b7413e42fd824602ec05a81291022210c04b8119024a0c942c483730d960bf412b826504ba23ac48b88e716c6245420c876900a21bc432d8671122614fc37a87e10f12255c3c9c64b0dd51bc60918125016a1da402881291022106415a858f06560464434869d207e255c48c86bd0b5a18dc60c86d10fa21f4c42c87890de228423b4c58f065619bc34e8599207d1b2e14286ca8ebf164c19786090c611b2e05d80b506e604a40918811012e046409283250b26162419786cb038e075447189150c621b242fb860b0c12240c48780510d82105c2a186e90dee255c59c46f38da22462365c119017602d41b982b5139e1ce485288428d93164c19785cb20a90dce09187130e2224545b18916850304940938372817704941928589024e0a0446586eb0176192c324809084fb074439040bb8b120c94092828111961bac31b8123110202ec16d81290ffe210c2c9832f11920994256848b20aa231c0ea84190d921b2c15982b104fa225444f86f3111a16c43478bb50f860864397819f006e01d2379c325065e289a365c12502521ffc20c81d5095a099438886370b02046418e8a7314ea0c543e387b90e9a1d7c398868f13fa16c432d87090bee1884365812502521ffc0918881020601ca365c581063a196c38485f7024a04a43ff81d502462204365889b02ee26840c388c100be1dda365ca0500ba41c40da46c9824a0a044658589064a1b04374448b8b120c9446e42818246049444082db10860adc14088c904ca12b4547848a8c7303fc054448b8e1e049409487ff0246220404b85810232164c197831d1812122c38280510a8e18e42d69055118e075430d90388c73048c09288810a8e1c3c09487ff023218e446381d5083229cc3bf87c70d961a3a31cc123024a22042a3870f02521ffc08c8593065e18c42fb86f70fba1f843f1904114e61a3c0e386cb11361e24305840d1181122e387812502521ffc04b81230232164c32d848b0b5a1a343dd87c70fae29cc0e681c703aa225444d88c7215218242fb86f300a1122e32d809718121c3c09281290ffe163c09181190b261624197905517fe231c30d81d50b5e16c42e985d514e622ec446857f112a1f8c3e386f30d1618e431d80510c6e230c44f8ab7069211c40fd867308810a0636182810d7a122a268c6511185122e04b8125024622041aacb0101f62c9a140c6c30b020c7414086bf0e090a0615b870f0246049444082db02521ffc42180970232164c197865b0cde228c0498257164e1bec31888c703aa0a2c120ca750ed2090204bc581063a1a841aa8705050219bc33680970522048c0938589064a1a843748129023204942c9832f11f2207c50788b110c228244f3870f0a3a0b0404c84a10a82095c1708b190d8a2c8434890551416075420c877e812f1a842c0831d0e0a196c3838589064a1ba40918119024e132426b84d105120c0c38a870f0d9202dc2da809711ee12843cf879309151b26091812510ea)) (q (ReplayFast.packedGroup 6 0x220c20c871302320c942c482e105fa28443db81070f110bf603080ab017e02e417082bb0372049409481230fea040444184190e26025c2c7832b02320c942c4832f0b5a0bf432d86fb0dd23024443850f056e17543be879f06ee426c82086d10c6e1a7c44285b10c7621ac438813d02d50bf62d681250246049c415858f06560c942c4869d110a099417e81078a1e142c443810710f90bf617081250252048c3fa84190e26049c415811905c50aee0dc812500c202ac05f8129024602e43fa8101110610640ea8713024e20ac04b83250b120aec37588870a1e0adc17e80510d7a0b746048c110c362ffc17f84ab095a21dc2e1888485ff048c09381251056163c08c877b0efe1f5c12b82650dea21cc442865b207d0bf62c483250dd6160418e82e78d7e1c1a170c1250246049c41584a1095a21fc3858884857706e40928061015602fc094812301721fd408088830832075438981271056025c08c86370576221c28782b70da21f4c3c484a7094212b443e887f110a1944385887100a2097449c42bb8caa04940938653012106e603081250246049c2c083250b120c7429c805103721c1c35f86eb0ca6195404841b9824a018405580b9017e048c192858903720adc158888710e2195437541b98156018405f80b90246049429c80510a6e21ec306886f05b2049c415853510fe1c2c44282650abe04a43fa810111060754389813f82321c82080c061015602e405f8123024a164c1978631020214e429b80510c0e21ea080c061015602fc05c813f0202048c0928593065e415424588870a1e1c3c0948127023215dc39f82bb037222145b180208373048c0938125037220aa15dc13f02460494093882b05c222140dcc265214904fe0918127024a20ac25584ad10ee0b8444241018156048c03080bf017204942c9832f0c6241542458887056e1c3c2fb81290fea049c415809702321584206841710f621dc0dc860b05c20144437888505ba071c13290388157018404b81290246046409283250b2616241978303015621d440482bb02022dcc132813f0ac2106420688fb11e618c40dc860b124a17dc02888df0e2a0b9c0e382c1207104fe09180ab00c20c0c092887502022dcc13284ad0576144408c813f00a214e4171c19f0aed04fe09180ab05760184181810116e612b409288750a22046409f857704ca067e39f90a4827f01840808b730246049405588750a220c0c04b83250b120cbc29a84cd0a6e23dc47981b911f6067c17182fd0dd230245ff87150baa16c41bb88d3027e065a17ec6fb0b1e1604192858909221afc083843e85c712b40918581064a162418e87090e0e196c35f86eb0c6e194c4fe87a711e9067e055812300c214dc47981b90b020c942c4831d033e1c1c2cc86eb0d7d067e2d680ab024623ec030812510ea14440948809012e17dc2458a110e2a1edc3d7871f2136067a0dcc593065e181c31841018576048c0558061024a0bf40dc81010a6a14e447b870b00a10aee09180ab064a164c2c4832f0e261c3c47d892511fd06e609180ab024a21d403083030b1e0cac25384a1095623d447b88ef0e160144170882d05fe06e434e869f153e19c432488e511d21c5415d825d05c61f020dcc2e1105a048c47d82fd02522024197831d0b5a01d439887b70c4617dc2fd81b911bd0bfe09181291012049443a85930b1200dc020871d11e10b862c9832f05c10bf609181291012164c1978419082e23ec47782e18b8e4152080c0610246049405588750a220c0c08c87890efa15dc3e990070e7e040447d8b6311a606d613090a4820301840918125015621d42888303012e163c19583250b12040431b86eb0d3e1c540cfc7a90baa0ddc091812510ea0b040cf803713ed067e192832f0b3a067a080c123024a21d41928589144a23fc375864b11ca097485240ab8b120c9408086e901561b02080c0ab012e1af41aa40ab815604a40928061016e1fdc29d80970b1e0cac08c8593065e0404459863120aa1d7c303848b113222ac1708715038e01742068af516021c3c37d859915fe1a6c57d8b730d061a1436641018156049403080b70606025c2c7832b02020bf40da8b730ed222840498b270df61b2a0dac5f70252049405b87f71132017420c81d50e2614ec1818119095a0b843c4877b0ec21edc3a681b50c4628142d8809302990bf603080b70156160418e82fc820302ac03080b70b020c7408082fd8e12196c17e8b7305c2018418184ad04ca04a409280b70fee10640ea8713015614ec08c83250b120cbc2e6877f0f1216c43e2888b0d1618dc3758715112e0aec513889c85fb160418e87090252049405b87f708320754389853b06060cac08c83250b120cbc3b4870b114222bc04982571632128458e861b162a1a443758b21214e1c52080c129024a02dc3fb84190e2614ec18181190c1a22ac02f82e102022dcc3b4870b114222bc04984a110390406256810085c3049419285890a1e142c45b88ad020f194c3754101825204943fb841903aa1c4c08c80bb8aee1ccc03940ab8252049403080b70fee0c0c09182ff05d2040407e82e505c2014444c88a10ebe1da44598b73083226b2030c123024a018447c82fd141602ac17482e500a21d7c4d940ab824a0184458812311f2164c19782fd141618c482a848b020e0b0428e85f7024e) (ReplayFast.packedGroup 6 0x1b2c08085190afe01c444081290ffe160418e82b91182043402e889b0c1a195c383410d80e2049436581010246157445882b70e1e04fc44082db024e20d409487ff0232043215cc12500e21b2c08081230aba22c415b870f027e220416d8127106a04a43ff811900be043608688a30ed21a141328722856b049403888b1052218e2080c12500e222c436582b70e1e04fc091888105b6049c41a81290ffe18e408c82b50d4a014408088c100be1514086849111461da434241018d42160418e8123024a18e4365807111621a9402887050cb61c1c2fb80610b1e0cac080859f12862e0215ac12500e222c415b870f027e048c44082db024e20d431c80610ba2163c19581190da61f243e987d50fae29cc12b826504ba228c342889f0ed201442a386f50f12196c25384d10d3504fe09280711162048c44082db024e20d409487ff0c7201842e8858f023215cc2b48413083210342bf8721118217ac2f386cb112e040436987d514e6098412b8265111a228c34285c91329040631c85810246049418e86a10d4a037e02886070e0d01c631c8071020204fc14280de827f04a4091863900e202d44088061024a1c4c38787211232179c2f4890900b6010453d41018252048c31c8071016a20440308581024a0c740e681c703aa0ddc47187210bd2040430482e6820304a4091863900e202d440881d50e42018409281cd06ee17ac48485e912ae1b2c15a85d102021ea43e9871f01d1037e091863900e202d415a884302320494192858901be157c2b384a1094e12b4255891312221a14481870b0eb6014453986f30d422d6432486e681bf048c31c8071016a210c03085d1024a037c12b826504ba23ac34288e70ed2014408286cb12ae2d643d487d30f921f5c09f853f122619c438b86f10e4104fe09481230c7201c405a881102321e2420c86f50e42196c38b4105864a162432580e18d821b9a06fc63900e20ad409f884280e301842cf812710c20ffc34284ad0e220c1c06f8129103e048c47c8639023201c450581d5083204140704071824623e431c8061024a164c197807105d20b9402889b30c12165c3194071824e21841ff8685095a1c4418382c101be04a440f80610ba204640928593065e18842d68633057229cc03887d5130a00fc55c805b0bce1b2c28e86d48573049c43083ff0d0a12b438882c101be04a440f812311f218e403085d1023204940e681c7130a26cc15c85eb0c121b2c4ff80510a3a1b54209854721d1188638885d10fb21a3c50787c70bd229cc0e6898487ff0c1c16080df0252207c093863900c217442c7832b023222ec2c68a850d3e16b415f8a0b0f461b32183c2c101be04a440f812710c2048c47c863900c2174408c8125061e095c132825d0d061a144eb876900a2151c183864b0ca21b2c503851d094e1b5439287d3007e01043c489850afe10642f58a0a860f049c43082650d0a095c34180610b1e2512160c12710c201842c786370582095c1328683128a1a12160c129103e0b044c281cd01be049c430863902320c1c2b78567095a1efc342871f11760c52183c129103e0b044c2803f039a049c43083070ad22772183c129103e049c43082c1130a00fc06f88ec858318dc06f8129103e049c430812311f218e4030858f06560ae4365870f0a3a01c418581d103aa24c450587a30bd61a144ff84ad082601044f788d10e8a03fc0b0c739015101c615c86cb0a3a04a440f812311f201842e885810b26058450585eb13fe104c02082c10e5e1e1c03883b100ba017c1bc89b31402182c1ff42c18252207c03082b90d96058450585eb13fe037c3a380e882c3147438780df0252207c0938861024623e431c80610ba2163c1958119024a058420c86850d3e22ec2d68abb0f6e1ee442c873114e61c7412b89310d061e043b489fb00a212ac2a387a08573037c094881f00c217a42f98a0b13fe010428d82b90e8e27ba15cc129103e10640ea80610ba216042c9872f0f0e21643bb83b10c420fb41bc85f707fe280206fc63900c20c1418382bd01be0ae4160898513ae283c2f48a0b0252207c20c812710c201842e8858f00ea277439884a7095a1edc50386850c4a16b454f42bf83aa106415f47218246049446380b512291c76130807501be29ca38bc58f06561a7409481270b921b362e380208d0b18e43428a0c8d9718e409181250e2d1af616e86f48d0f02d444f4685824604945af46838c72048c09289e711d202dc450465780c217b435f463b872e0d1a31cc123024a035c03086390b462cac2cb8b5314262cca31cc123024a035c56181a9166517ee821900a8bab0754310458d8b3e0182266c1d508321a1a248c4ad20d1122e1e1839285fb07e432b843e80c3048c09280d700c22d5c09482fd0246049406b806116662b8c561432d865a01d21aac50f0d4e137a17fc74b01c9025e04b874e85fb05f40c38053152d0aee1f6896283730994256906e820f1edc38f87ca8203040435386a51235040639388f881571df404bd00701c901862c7832b0252048c08c8125064a1624093809700c202ac05f80b910561fd408088830e26075420c81b9057617dc08380510d820b7437486f7110e1f6c3ef87d70a1e0adc84d88590ef61b4431184ad0c6e16b434f8884820f0aec2fb81b9024a018405580bf0252048c05c87f50202))) (q (q (ReplayFast.packedGroup 6 0x18e402e803d017202fc05282dd0a721aa437680710246049c092882b095a1c441958119064a0c743bd87d70dea196c32f865d10e621fc039858f0b021252052c1250252048c3fa8413083221e42f3888280e7092c36082fc807b01842cf80710c7201741818265095a1c44030812902320494052853b016e1fdc03988b303aa106401e88910176143c28687150be622a201ec63900ba029405b812502521fdc03988b30832075405e80710606099425680c101f602a439d872f00ea00f400140c1825204943fb841903aa187a039c05d0c72029405b853b00e20c0c256871100c2046408080730aee1cfc1818265095a4292039c05d0c72029405b812501be222c09487f700e20c0c132871100c2048c209840d082e22a445588a70bd6172c4488073039a014417480c101c1037e030863900ba02dc0808129024a1fdc29d80710606099425687110b02048c08c831d01fe104c20688a91156179c38a80fd0d421a8c06f40fd816e049409487f702320c0c29d810101fe104c45485e70e2a17ac44b81d10ba2038436980fd02c21f3a080c1250a1e143438a85e7115103fe0e880bb81fe02ea070c129024a1fdc2e881190ad2104c45485eb0bce225c38a8a730faa1b4a052c0710c7201741818265095a01840948123024a202443a8511014a0384209841911e223ec2f58377057a00fc47640a5824602944698129101201c402e863900c2160418e8101082610642da88f111f61c1c2f386be82030c0c09181291012049443a851104ca12b438885d10232067c3dc85770a6e23cc08088fb0b2e01ca080c5b11575038631c805d0246049402880c10a7221d42888071060612b438880610ba2046419285890f121f4c3d480e10e29030619285890d421b9c5aa40a580c2165c2d18a2a80e7164c19786070c6501c602e863900c217442c7832b0252048c08c8125024e01c405b85110172202441f88fd014a16343c0869f0f4623bc2d6807311f612ac3898abb0f6e1e543c482570a7209f434140a580ba18e403880b7024602e403088d30b3e18e402e80710172048c05b81291012074447e80610ba2163c195869f00e6029403a80370082291447840a5824604a4404832b0b1e1a7c03985ad024e20fc0e882610e5a1cc439c87b70c4a23ec2e386c911dd01ce20c841711f6171c477407180ba18e403085d10b1e0cac09481250206163434f807101820c0c3fb80a500e6106420b88b30b8e229a039c129024a1fdc44581d1020201ca052c129024a1fdc4458261024621d4195858f0d3e16b42e880fb00be22ac08288b315761edc39e80a4820b16042c986270801040609481250fee222c0e882610656163c34f85ad0e5a1cc439c87b70c4a22cc2e386c9114d0306195858f00ba163434f85ad0202196c31c81290246049409380bf020a21ac06086cd110503060918127024a18e402e80bf105604a43fa80610ba22aec3d687b70fae03041708051036b1aa435e40c18e7a06d2038c63900ba040c195858f0b1a1a7c2d680610ba201c43c080c10252048c08c812506061fdc43a88b3114e14ec38981d508322aec25587b70e621e143c4807506d614342858007068d0306195858f00ba163434f85ad0c7201842e881290246049409380c1017e1fd4415888310ee075420c8abb09561edc398878500ea0dac086c0070005041602e86390246049429c853500a21c2c43f4103824604945b980bf110904062c7832b0b1a1a6a038c58f0656049408080711169040602e86390b1e0cac0918125017e2214038c58d0f45017631c80610252049403888b10ffe01740e681d5112a179439040ff81f6040c3b3405d824604940388881024e20d409487ff116218e408080ff01f6017402f889b11820c1c08683050562227c0828685095a02a4092807101fe048c44081290ffe017444d805f11820c1c458863900a20ad408182db0e6a1f5c160410d8246049431c8071020203fc44081290ffe017444d805f11820c1c028870d056a040c07d88b105b6049c41a858f0656046415c8685021a29d44e787d70e721bd4054865b094e1a6c32488c2860f0cbc18e860d03790b06197831d20861bda15ac10100c20c942c482b4857312b413289ec81ff040403083250b1203fc15ac6a1027f167c37340ff820204fc09280711162048c44082db02521ffc030858f06560464039873101fe0ad4342869b021a21a4530889f150e0ac418a42b5824a04a403887ff027e01cc39881011162048c44082db024e20d403081190e22099415c40ff824a04a403887ff027e01cc39487d70e6222c4091888105b6049c41a86390cb60ad434289ad0126025407f88a3118a1bd43398050856b040409280711162048c44082db00c2046408682b505730c5415985ef11290ad60928071116218e403087130bc61c82086c127024a01c441a825704ba228c44f87690209040609f812500e222c431c812311020b6c09487ff0202157415a810d00a20ae4039872905821f5c57842c1856a049403888b10d960adc387812311020b6c093883500c217442c7832b02321cac398909b062a1b3c13286370d361a1215cc123024a01c444081290ffe0cbc18e805d113606f403881250246220409487ff00be230402e889b0c72043402882b5027e22c403085d10bee182c2c38aab0e41043609281230c72) (ReplayFast.packedGroup 6 0x19d468a86ed0d61171e2cb8d011a3a163668f800905be15fe2218573887a14ee2398fe6874f005c29d83370b56005c030857f0012163404f8443098a038604780eb0ae5027e00484c500122b8456e8d4f0b6a060c84a8205040e08241d383a91a5a04dc1a281f701c2054c1b18cd90452069c3bf8315090e1cf4852809e8b6b002484a86470bb204ea2c6cd1b1a3a34841cf858d088610fc2618b468b1b348468d85878012422a2bfcd07158e3424686839f0afe422c1a0800106be0e1c3bc84c307b6100c21f844108b6123c19a862b0c1e184c380866d036e059c2e7457f873e110c21f808f098603ac1c3803319d1018603085970a76112c2b08009098a112c1d8457394f233c22b0cd071a160d941ac834106f610da030c53b08960ffc225806087ff341c1ff8d0c8a77354c688850f806a13360048002895712047f34491845211cc80743ff873e0d1c1a080010ef20d4c8134383870626fc84243b188323532181c39714e10b7e4cc8d1e80c300241a28a6f212a0d742408cd9073e337a00bc3ff002e14ec03086fb07620c146af8d091a5e13fc679817585163f8a030c0611a6e34446be8175030635c42cb90d9092235a20bac28d21c605d40a390e080c312ac00480610786165c86c83db05be08141818443040a04e41ae815708e610f46ac430380120c0a20cc36515690c0e1ed86470c8a04ec1ae86c30cfe05f423986750c0e17d216fd0f31a6101862558009066e16ac20c820502760c0c221850f00c210f4239848f091a0d741ed839105be0ee419a430380120c0c2668390883334bc69c8d330832060c2218a2d067240ca255cd031a12345414684951a1a1b1435790b70d5e12ac57c453b9a02349468b8d1d076234a428ec28d1fc5143e09381250121134630785bf0ced13361ed864502720d741ac867f02a211cc1af86750c0e173a20ccd3715a234bc69c8d330d8a42541cb864108320e42255cac70c82106633f8418894f1bb4355441987b60fd41ae8473088210f433a84e108b641d21ffc3ff0df60c1427f84190896344467d84a1801229e220cc6fb05721062182c48b0609106620c84958b2e4364685849187b643ca20cca6506090ffe00b83ff0886112c6888009082729e45408cfa87ff0ae419b8d03158e34548708435086e08a423984c30cfa19ec1c983950916299c1e085ab0d2a41d2182c30507250c1e11486ed0cf90ba61e083348583141401e40cf83b6014a00bc2e9002e0b02030c1831ab5005e06781f703f208a4123801700120ffc03086fb060e104653c8cf287ff110c5404061855201841cb83c30006053c53c816f19f633fc5168cf6819f07dc0fc8245048e005c067822d00124254001839711260afe0188cf2819f0c0c1c980610552033c15f82ad00ee0152030c323058a0b1c0304303872e4252030c3930722018402d40179a12005c18183b18df60c1e27c889309160c161e0908886070aa416282c700a6003445e42e983ee08a417484430896338c240808d05fb028c04f42e985720b9e6688d1105c3120453b42c19a0200241608d1d03ee005c53c8cea802f13ec51b8a6708820fdc4c9848d002d0b066928d0108960ae621b909509860ae215fc009000642541c582b9872e0e4a15bc3470e360d7215ac121099906e608f81b885131c442084285823e173213ec409155d09de158893684eb09a450d40a584ea0292028c4ad00a109862a4893a80bb0bc402e41cd85ea2b020cfc4b9153d058617d89f4820b09dc452410389662502080c2f1137103fe29888be81fb0d9433085bc81c33f640fb40df86360ca412440c189120d6a05ec4a90b5e1a3205dc1d7036d029625c87a280e7072431140719ace0f946a64061884201fc45c805880bb1adc2a6870680a30994346403d8b02048c092831d00c2174431c805d007a02e405f807300a202ec052855d0ac214dc43d8071110e0adc36987d110b20b9c092812902461fd42fb86070baa220a038c123024a18e402e803d017e02e403080bb014a133c2b0855d00e2049c415826502521fd438885d1023217b443c85ef06ee010c1d8878b050a030205dc3250b121a8409f8288814b18e401e82850246049431c807100ba00f405c8127017e20ac13284ad02521fd438880610ba2163c08c8593017a037c1bb82b3014a143c286850b110e21e443e85e70176220a052c7d50ba2048c08c81250aee1b4c052888681bf049409481230fea046406f85770826106443c85eb1105037e091812501bd02f6038863900ba00f405c8123024e049405f882b04ca04a43fa871100c204640608377017a037e287850d110e17cc43c40bd8c720494091805d007a02fc08c80710e2202e409487f5024e20ac13280c106ee018405e85ef110d030615981cd14e502f6038863900ba00f405c8123024e049405f882b04ca12b409487f50e2201842e88119056e1b4c53987d303aa07343c4888306ee104c2f5887880e701c431c805d007a02e40918127024a02fc4158265095a04a43fa871100c2174408c86a90a720b7403988870a1e0adc36987d30faa1e2453984130832073443c88830bd60dda039c03d05ba017403886390172048c0938125017e20ac13281290fea1c4403085d10b1e04642c980730a1a142c43c887d0bce17cc4418377056602ee15f85ad0b5e424443b407380c2)) (q (ReplayFast.packedGroup 6 0xe9c2da8d4f001242541cb813b02fa002402c839901d633da037c01703fa3404688806f056e03f42cb8d0b06ca2b1c0fe8fe708e60d04322843d088218841cb867f0cea19ec4a9870104ce431c0c68a70856f344468685cb1a261a8c32384c30d861b143258d148227005c0a481fd05720adc2cb83ff05be10645778aeb0226337215bc01703fa0ae400486d3056e400c6b842b7802e07f419b85ab0b5a16d457b8af319be044e0049095056e04e41a286450c8e122423d848702aa0d84346851902250ae615c84951a190ae65638d110baa3454104c6c50c8d052600b81fd0412052400482b90b2e0ffc2258d1d069a35621ffc0091a4a0d346b442b9829207f400486bc84130ae4104434d82ae04e215cc2b90b2e15841a683fe85bf002416f45618b2e158468442b98b2e125415c83ff8832356215cc00913a61a141a24209802e0ae41ff86cf074e07f42da82088573005c0fe860b0572356c2da8d5e8da734942da8d208d9f356c2c38d4a87ff0ffc68446cd80f2015a365c0f500b11b26018828b02f10c7e1cf831e8d7b04ec0c18d5b089635c2343c2eb05590ba61dc82e8816f02dc34388710172239a343c0bf0d0d02de44e89d7016e2392352c6b505921b9a351cd0d1a0e1a3e1cf8b468d0b0d9466e46839fce342a32bc39f20d919461ca8a6712a9192e37d86b88c73183c2f186b88c4f045c0b082f90c2d18962a781108c43165c2bd86ff0cfa265433a461f87ca353a2e4c2f9022d16de23080f5011d0e76093812501110c1624683348327148c371418d832606341564281851633fa070c6ed0d59027e37d867680c31bec1824017802e018404f828101c20e7223cc1ab20bd03862218479087a11cc0048fc301c111e62218d51087a2a0421f847319f2130c1ad803306720e1a1cec281013e110c6878d07150210fc67484c31fb90a0604f8443029200241ce41499a22112c684409f813e0a042218148882724b486c44118356284a04fc09f0012110c20980090886112c5408410829310f4046808f087e11cc25a80f509da0cd41dc892d0721027e14084431a22112c684879b150202340478473087e028c25a80f509da0cd466883b9013a052424a8aec80c3005c030806f08f2027c2cb85c8813f027c1d3406f9a1e341c1f2835906ca342c2cb8d0d211600043bc406180c2005c0378009212a0e5c1a2839307220d7c27683db080210842db45cd85223f022dbc35d08e610f402b805502fa020c09b81510041081e17582a880df005c0378d0082930e4c4948893098633a468a8a1904f20a3c0fc8d0280df334468781b11a0607dc11489e080c3005c2db806100de00241038d5d1abe352c2c38d5b0b2e17346ac815703ee08a40d58148840f274c103834d8b2e0d341d84207840e08261a68d4e840f161c66c406f9a1e01bc68441b1846e2782037cd0707ca0ffc1ac859706ca342a030c0170b6e182c03082b919b5018600489d315ce2b946af8d5d066e425415b8397068a122423d848707260e441b283611ac2152c6ac84010b2e16142c580791ab611c402b85b5075205f41028207041215dc8718d2f0e66054c030806f0efe075c0d8881a8c1734244e98cd08b6f34042db84788bcb19fc32244799a3600242c384788b6f0ae468e44858a3e149c1c9439d873a354c540839919f50e7622180090896352c5408cf3073300cc001438389860e4a00bc399002e0e742db8383090a110c2f28473091210f466d45e58bca411466d460989f210fa2f6c3f507720e42242c443090a35821c1c44b1af611fc2f48d53070635c42cb8fe71ad10e0e004839f0706000c1c0835c8bd311fc1ae85d987b6287c1ca45b7888634942258d1d090b176421e439d80120e742428597068a0d946b58cdd09124112242c009090a35ec6b885871aa60adc2448ce2890b0e742fb85b70bd2121400490950bda353c304848919bd18261ae837d000517b62c385b5040a34b40fb8229029e06845b0848919b117a62f68009212a0adc1cb847309120e441fa83930722152c66d8abf087a13842f445ed9ac22bfc0049095056e0e5c2398393072210f427084ed07ea17a622d83348b6f0ae4242847f212a10cc84790a106ba14341b0837b0a6e0fcc5708add205512166aa85871ae50e760048d27073a11e6690859705bd0e762c38d1b212a0e5c1c883db13d6334a1ccc0171a2217a42cb8d0b06ca03f42258d09046b41cc3cd40fd9a26165c685868106ca17446808ac5159217dc24a8d0706820e641ce83651fce121423c80fd0b6e1e840ac82348bd70d9485045e99a02344c68685c71a12172c2f2c4430f361766046843f096a152424b45cb8b96341c1cf908b068200043bc83530bb1172e2e585d9a08a33422eac4f9112625641ca45cb88e6265c2208d1509861b14320865d0d55171e2258bac869b002484a834d086d05be0b78136874f354c2c38d70863f1354019838685b3081418f4061811e07dc0fc82450b29005e1d38597002e01842e382d90b92110c28785ca8b9b35646978157040a04e22e5cd4d0ae6352a2e4c50f07610b662cb8d071a12342c7f384730f36165c685836506b23f9c2398ac515920d041bd843d08b617246818cd106ca0d041ce835907c60f747f3823708f605340a781f10aee05640ad82d904f629ca2e4c59703ee07e44ca827912a6) (q (ReplayFast.packedGroup 6 0xc24090811b159a03dc0408083102214c4403880f102a18fc105880905d60aa415186a103d22434368420b8c7e15c42b6830d0612159435386d10f921f3c3cb90250f22082c22a828b06722a5447583548a57047c090811b0fce14ac025c2d1009624742c280f68a57048408d811f0fce20e4295883f02da20ec17981db036d14ae08d811f107204843f382eb058e0a8c0f9883d0a5601dc00781b7106e051441d812d158a06a45b4491d80962472295c52b01191dce3b987e2920710b4481493983c207940a2493781960b1c80d493183e610fc04380d888bf117c21f46cb947e0cd417486ca85cb0b94085468784ce1a1a492c47f0472408c850491b848a08440fb41678a3e153419a407d80fa059c1ba80209233246448d84d509ae3d9248dcf7109b23d6248cce3b1c5e134c7164917922e38246fe84d31bf5245e81a84d909ae3a8a345c68b1e12384426c8ef08d171a2c26b84d31c1d1a2e3458e1c91f3121447c420f841e09140fb49159c2e03ec6da491383f62c6c0fc49119c021b14702490f81a60bd40fd49099dde1b14773490383ce01fa47ec2f303ba0ab247dc953201e09b42cd869e91f312bc32848f78a3e12bc2a4833491eb0bbc15248f389a61aaa478c2a505de0352477c1a9035e3c0a476c8af1181005e01b80168eb3001c3ac42b58e260ad2475c007135d1e4e3ea879291d309c411348e784f229b2472c0eb0111238e27f8a7e91bf0f9c4f848dd858a0a8a36bc6d70d71235673b859f1cf5234e1cb83db0719232e14581ee919322bc53c48bf846e120421c88bf13a9231e06e81fd011d23161f2835891870f944a748c1846e000c0f88173029d22fe05f80a0917706ac0a585b30c0522de1ad833d086922d6257867a8137046c08f809a9167168c78b48b18e1a1c3c35648af890210d419e8494915b12047e148a189aa00cc21b88a1070d22ae0d48d5c91530a2c4ea48a784722532452c3a118f9228e0d58e6091430cfc001489f804e30a244ec1af02f50b061468fc8854f0c742c48325054e0b02345c4d51df9073e0e7868a913706ac0c1803102ed22661488ff6912f154c3834895846e08ec7834891800e1cf2446c28d1c39222e29683d88ec31d842cb859d1b3d220e44585a31105222e76085a71f69221e73d85991ce922160038c649107167c764488185161ca21e3c57d079d0ec61e383b090ff32dc2cf8cb290fb06bc490487b90f635942cc8d7090f7167c2cb8d6890ef13fc24548758636065a439c1a9142521c627f83928cab195435d486f85a61aea0d9c1b320a121ae1458fc090d30bcc0db4733a03a03a2267c2371fd5131e004898a873709b434f41c794be0e1426384cf07362c14033806b08f6071c03a87330aed1af635e8e9490c311cc582476790c216a42d08ea68c6b294c2ea862f0c691a0e341859d0ecd21867ae85a31d251c7638e85a50b3616847d7484389021dd241ac3e7046120b641685a30b4e3e72416cea70b3e3aa240ec81d0b46167c2cb8ebc903f20b42ce881e905b37fc2cc8e04903f169c72d481d903a16742d38fae903b3b0c2cc8eba903720742d1881a903b3e4c2ce8ea69037165c75247ff9c82165c71f41bf889606fa062c0dd01891fde1cf90da8fb339142cc8e3e8fa71f4c2d185a919311f4e63085a118d11e8e3e985a30f451f562d385a51bf11f4e6fc85a11c011f1e3e3859f0b423a723e3ce990b4a3b0a395c0fb0e551f063e08eb50b523db23e0c5a70b4a3a523dfccb70b4e31923dcc0050f011ebe2d2859f19311eb637d86c08f530eec84447a798be16a4643415f82ae057a3d1c5a91c651e5674485a91e551e4e70285a91c6d1e3e79485a91d0d1e2e0038781804e000a3bbc3ab068d1da60f190548ecf1a0c2d185a91ee51d866f585a31b391d7e68585a91a7d1d6e63d859718f91d661d590d28e7b0094001473b962e053239ac1a920ed1cc60c18f008e5b0fc40d989208e57122405040a38146026a394c1af10311c9e27f83948e330e5c38c83588e4b0fc41ae472389862a3c32347218522263238fc1830d911c7638e8f7f0b2e3dda38ec5990b3e3dca38bce3b05163cc2351c3f1035e414218ac4430d45002e00583148e2b055c4a345d98bb227c2385c23701411c061f889f08de7018c0a7416582ca2722378c6c52169184637d8610813b0274050825721491b4e22586cf840a16d235ec5a11d611a8e53183508d071a0c2cd85a11d751a0e74b85971d311916234863b86e20d422e5c3970b9518861cb85608c17076c15645d58df626d452945cb82fa01b402b456186be0d4228cc63b07211256240835a87ff016403c83ce879b15e42c1849287630f3419a43a781d6022a07ac12501e90b7e238896081eb03d419a42b78596065a139c227059a022a0a4c2730d3d044e06e80c680df40a486c4017802e05240378113056e165c221843f098610f42398fe71a9a0d6c19c8b46856f110c15b8009087e130c21e847303fa04ec1ad833903062d1c6a742b9884e0f3a15bc443087e130c21e84731fce342c2cb86a28227110c21e8473087e130c27d84f90226104c22181fd087e13ec004813b030629e467b41139a2233a468a80fd1a1a165c34140fd8d8a0a44357406f8292005c0fe811300de03f42cb84190762002484a8397027605f40048059073203ac67a40fd83fa) (ReplayFast.packedGroup 6 0xa445eb4093864a0c741528123024a034c3728325063a0a943b186e5064a024c18e82a5007a130c3b98bd1167a2f5c3688a1917921ba42d18b708ee70e7436889d511222cca372c325063a0a9401e838b176604343724093864a0c741528123024a034c0494771800e00142d38b7081270c9418e82a501261b943b1c6d10ec62a5c1058b3c8ec704a4092876300aa2af23b1c03d02520494390817d00b6130c1ce893d15151b965d9820b1545024e192831d054a00f41c58093021a2eca049c6d101262cf401e838b1fae1b942cf8b5681271b4401b8325065e167c2d3819b01261b945c286e983021b22372c3ab030e260a049c39d0246049c5e4818703e2236404988488da30a2c1468b64873b0e745488129024a082c51f86d1161d11a6002818102750e76372846916060e740fe898f11962c32234c39d08d209e43748b6716191ba622f838b131e1ba458342a78246049415380d48dcb2c1c002839d03fa1b9409d46e98246049406982790be11b9e002866a8dcb060458346d589f6117a368c33306111a1e59e8ad7127a2c3a305c0290ec517ce0ab81348be306040bc45ef84522532153c4fb09fe0a9a0e2c125024e0714045420b947e082c51a45d3866616561848a3e8aeb0c9418e84f9007a0c341514445888a0e722b8c30900b515b6092812708ca022a16fc58f0b120b7a153ca470b020a9a2b2c3a5070d14c628080d48a5709e4236c17d12c911a6091812501a5117e091812501a90dae13c8964862308ec870430d82460494192831d08a62622184c309064a0cbc2d1819b0b522872184c309065e0c9451a819486130bcc1978325032e06541e58397177e41fc56b4301851624f2179c20b064a0cbc2f8819a85a3263c15142258b1e04942c48127073a022c11284708417082c0a1839c84170b44192832f032e0f0c10542d182fa0e5c1bc8a3d02f209e4804803c859b0684816420b96ee00244c58ade83cf11a4236833483cb0bc415441db89861eca0ebc6e50dd6138c294843e82931a7449f813f897210f2090c3f10c09046637289cb08be1ba2087c4b5097610f207bc4b3029103be68d83e51a45037e148828d1bed033625785290669032e16786e681370dec28680878efa1e6426f40818bf2188c4b486f68097021c02582f50ab2045a025c11d0096046c0408121001a1fd2043c08100960474090811b010e00343fa89930ff9021e040804b023a048400a800d0ff20d4c3fd4081823e012c08e811b10560bd44c98833022e1564418811f023a04843f2801106a620ba025c0810136012c17a811f0232032c13382cd055a033406f80ef03c20bcc4c980f70162043c0f48011022e05842ac8087027e075c0b6885b10ba0d4c42f41d7823e214c42a835310ad04fe2b683090602159408f884f10922134425885108621aa43b8410f80960bd40658267049103de08a857901ed03be02582f504ce0924040804b01360b34066811f02421fc406f82f50232099c18483010aca07a407788fd0376045c0b085590c1d03be3f687eb022e058408785590fe602c43f786a90bfe1bdc3b9829281bf07cc49b40cb81be020404d804b05ea047c0908117021e15f40659049065221a403f87eb0fd205b43f640df8136012c17a82d101be4124065810e81bf0ca413a81948103012c17a826b01be032c040904881bf012c17a810e8137012c17a80eb021d012e04d80eb0095026e090811b023e026c3f380ef0256037c41c82d110ca17440eb811f0236026c090800f0fcd037e090811b023e026c3f3800f02fa03bc13a81210236047c04d87e70232051416682f3107605b441f859503e6037a077c04b01da026c08d811f01de04fc41c820b02421f9c08c81e50b2a1a1c0ed41e58136046c08f80ef027e20e410581210fce046441f816d10760bcc13381db84d220f441b812d03af075c008884083af046c08f883702421f9c1888903108904fe168819481df048408d811f01361f9c18d832903c2076c0f281e7107220ec41b8845041605b441f81210236047c04d87e70022092442081f3062204b441e409b801a03bc04180810242046c1148807101e205431f813f0b4e026c58f413f8102046c090880701de2054041880f0c7e012c07680eb002615b418683090242046c400813f1006082c09681d70da904fe08d8121100215b418481950332078c2e888130daa1f4442c891f0a5503be00a81210236003409f88030106203c02580ed01de03ac2ba857110160dac2d385ef0dd50dae0ca819903c6077c2e885f31026200448f880d0b661edc19c878506d504fe0068081009603b4077826b0a620bac124822d027e03fa298c17d0242046c0408807009603b4075826b023220240b6880511fa1f344098801028a04b410583110a570054405431186220c342d99097123d0bce179860a86ab10c426e420d85d6093a105c183030e2a6a0ebc7cf204a0832025c52b001a048408d804b100614ac1148081100e004c4008145025a2b144a68b68809714ac297804b03ae048408d8809101a0204041880f002a202c1a8833916760a2c0fc8bb083af14ac168804b0242046c297880d041609ac08c82eb055216544c8818d03ae078c4008015100a204c40585b306aa174c40a85310dd61ad43d9859910220e4c5f48bdb09aa2d421aacba503522bca105c56d061a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82e3cb84dc81c7006c07140b78a6625b42aa854911ae02dc085c2db0215038e16782d5011102a616a82cf0a52023a04bc2d3059e025c0718973059225b416d82d5111e02d428485670a2e14444ba89790a960bcc09489770976211c04a826502121d4439c80a8812f0b4c16482cf12da0b6c16a888f016a0c5c2be858b012e146c288897112f2082c2138425083625bc40b897b12e616bc02f810b0ea6216450885f70bf225fc3598706812f0b4c16482cf12da0b5444780b5055e025c202858512da0b6c05a8711023a042c20590070efa12a424f896f12ee0714215897300be205a205c5d312d902ae4b680b50e2204741578975094a02aa071c2d305920b3c4b682db05aa223c05a8711023a0abc205897701c61a1c3a090070fae1d343cb810b00be205c26f8975094a11bc3be88470812006c4b744df85a60b24167896d05b60b5444780b505e603344bc855312fe0fb635486f707da137a071c2cf05a6102c4bb82d5111e145c07184af12e91a1e16782d3059225b416a888f0ba702d415780e488170b4c16482cf12da0b6c16a888f016a1c4408e82af0646127c34d874f0e9a401c34380e70ef600dc205840712f6174c4b84687859e0b4c16a888f0a2e25d407184b70d0d038e16982cf05aa223c28889790a12038c094469b8216042402f8095102e211c00d868786a625ba071c2d305920b3c4b682db05aa223c05a82af064615242a6897712fe127c32e86870df21f6c3f090070eaa042c02f881700fe00dc071468785a60b24167896d05aa223c05a8711023a0abc19185f70bf225ec31885e712e2146c20380aa8cdb192434d4651816a02e446b89790a9e04522e9c52d0bce42c42cd83d88b63103c3be900701ce00dc020807f102d097612e8c49030e3802177c2ef022d165629384230251164e179851f087610941c8850086e719b425983728b1f106c82640a9812a02a21b9c373127d16264778d1c8b030b0c17681268aeb07bc21b863f0d5d15c60c38a6b0adb1a9c0bc45618d621d5c0bd44e79bbe36641028dbe88bf36e423f8dae888b139c1c943d1880e0dec1f943b1830231f21bbc37719220a2c62d437785220a34626430f8bee1bda12ec1810306315204dc537080e026a08fc2630b621a32059c499023e0ddc29a825d0aee1c4c1878987017202ca12ec74b0e7e1f2c852825d12d90dde24c857b130a25e412e80b3016202d408a8376873b13f4840893104590e6601a802718ed0e2e2a7855508810dfe30d8600866b154c24b432f8ef23ac2195cbb901150c961b28340863b00bc1f3899e861b10742148a5283cf17b42738128807b00f40f340cd807a0332184c03d11f10c1601e865082cf00f40b342f3807a23da174c03d07610b7e01e82e8831b00f40c642d1807a276a156c03d12b10a9e01e8866844b00f4413420b807a208a0e2c03d0f61065601e9074825300f419a4127807a0ab2092cab303f100fe01e839514ce11041fb8304807b00fc1c5845f007a049409481950666049a0cac595024f00fc0188194808f15841ad404387ca007a01fc003007a049409485d3007e166c01e403f807e16a401e403f807a0e741958325065e0c7402380050ada00fc0218ab0808f00f41ce856d16fe00fc021c35f092900fe0948127148500f6023803f007a0bcc2c785810b26162402186cb07b1010e023803f078600f40218009000e168c54e4043807a00fc1cb8042832b009c54b4047807e00f42c4859304160f4201ec03f0b2616240ca8a490006011c261803d064a0c741128aa70dca0712112c03f0786293c112898f1765089602384c3007a0c9418e81e9038b0a9c15141958b2a0f42091c3951f961102023c03f008e2a9c51f830907862f240be81c517860e5c09281270116119c5e88a2d17ae15d44c78a4e808f011c0e28bc30b12164c01f803707a2024e27c899708e624b41ca40478b12164c01f803707a207145e186d50da21a1a01fc2250fca024c0238871007e0c94197831d006e048c261803d05a20652091c22502462ecc1128093008e21c459e828b0d0d048e1128ad70126011c4388b3d00561f4201fc2250126011c4388b3d073a00fc07d8ad6808f011c1128129024a0c2402d8aa70dca2efc0918399167900fe1128129024a016c01f8aa68247024c0238123024a41ea023c309044a15c45538bb3177e04a40918125064a0c7402382df167a0a8c145895b06fd0b7e1128bbf0ae22a9c023802905be2f443b8800285bf024c31b82df09fa2e8401e4047844a061c5e4859f008e0c3416f404780522ecc192831d167a0a8c145803d09860e1c02380c6844b1cf400382250ae21d8c551839d154208dc2224571825204942b842258e7a001c09481250ee6024c2ba873d000e002451a822515391cf604987cd10e20e741958325065e0c7439e83931126130c4a48b4a8e7b1cf404987cd146a21c453c8a968f9b04a4092830900b628c40014043824a049c4e88346807f1f340948123024a010c43c803f1019010e0948123024a011c02187f48ec700243b1478589a60e1a049c78501261f9651a8aa681271e1404980270fa31b9400147cf89a626c23e6c1290246049446d886d0082200a372c0050dc91e163c580930f0a262c1058a8a8f9306847e44785825204943b9c00900aa1d8e4c78a9c8dcb263c5b846d1967a) (ReplayFast.packedGroup 6 0x14b4294852312e225d44bc84a3061d0eb618b87070e121b7434a812885b7041c2d682d3059e02a44b7803912f6105403f80d705aa223c08e82c912da0abc18b84a9015625fc0ca87070e1225e436e865b017204a42cd82db07b200dc0738745200e41043be80510a6a211c25a897685b725b44bc80b9062e1c1c35084a9023a25c404d897307260fe2055c2d3059e02a44b784a900fe035c16a888f059225b41578323015604a4296852312e20c3c4bc40ab85a60b3c0848975059225b416e80a912de12a401c897b082a035c16a888f023a0abc18b8583041625dc25a884705b6151c46b80ab12d6197c02882ff8f7a401c171c4df01c90b6e132811d05c5082e29f865d0f121f843e286f50d121a8431b86e282130b4c16780a912de00e44bd841500fe14a4066812912ee12ec29f865d050a211a083c5ad05a60b3c054896f007225ec20a807f01ae041c29181290212211c2cb8195041625fc4ba80cd097225dc4be853f0cba0a12105c2cf05a602a403f80d70072041c29181290212211c24c85f712de25ec20a82d5111e0474164896d055e0c5c0ca897f05ba082c34c84b30dc625dc350853f1f89082e4be84df08dd042624c85f705a60b3c4b7897b082a0b54447811d059225b426084b512fa165c4bb819512fe0b7429f865d20cd041e08485ad05a60b3c4bc80730b2e082a039c5f705a60b3c054896f007225ec20a807f01ae0b5444782c912da0abc19181290a5a14a44b8897509460c3c4bf860d12be041c039420b85a60b24167896d05aa223c4bc80b9015225bc01c897b082a035c08e82af062e160c24c826312ea0b6c25a89770b3210c429a86e30ef61a8410542db92ea25b44478979017225bc4bd8415108e02cc4bb84b308de25f2131c2d3059e02a44b7803912f6105403f82d5111e0b241578317019a098a084c2d3059e02a44b7803912f6105403f80d705aa223c164896d055e0c5c4b98597021225e40718529019a04a4131c977097602cc4234109832a183a071c9750946105408e8262807301fc06b82d3059e02a44b782d5111e0474164896d0646038c4be84a9007225fc084860712e610242f19055032a25e4131c5371f7107363a587ca832b148c35985990dc5042619183170e0e1b6c318403985a60b3c071897d00fe0b244b6832305ba0bfc094803912e2179c82a86310b5a17dc08480cd097625dc423853f0cba402c817805082130c8c16982cf007225c42f386310bee41542d6807f05fe04a4164896d05ba02a44b780e312fa12a408489770a7e197480587dd20821a3413185c11245042616982cf12ea179c164896d05aa223c15784b5108e042432f896b1326235c05a846e82130b7402887bb0f7a1f5c80386f90f9627bc4b98979006e163a01cc07f05fe04a416982cf05aa0b6c01c40ab839a02c4237403985a60b3c054896f081e01fc164896d05ba038c4be84a901ae0b54447811d055e15dc3bd874b0fae00e42fb900b0cba197c4bb896b019a02ac46b80e50162073201cc3ed05aa0b4c167888f023a01fc06b80a912de038c4be84a9081e1dec3eb82ff02520b244b682dd064618c431985d10b5a00e40ca900a80730b4c16482cf12da0b54447811d01ae02a44b784a9081e1e843c38323055e0c3c37782850212211c4bb84bb12ea0ce43d583ad00720d4c1c443ed85aa0b4c167888f023a01fc06b80a912de038c4be84a9081e1dec3eb82ff02520b244b682dd0dea065632e8194861f047405c85390b610bfe16982c9059e25b416e80a912de038c4be84a901ae0b54447811d064614b4370852312e218c44bc840f0bee1aa429c8fc482130b3c03f82d502110b6e29f819592ee04260668091896a0242071c323016d035e16782d306461c4c388897b12fa02de2df85e320a901fe16982cf015225bc16a888f059225b415783230af215ec205807f12e2038c05b870d12fe156c0ca854d12e625e406b837b071a2d12071c57b0af20b4c1678321094612a424e897512fa25dc324866d0d3e123c2cd8470816f102c299811d0b6101fe16782d3059225b416a888f081615ec2998579015225bc08e82af064602dc40b80e311ae0b6c03f87e302120bfc2bb8409082a25cc4bd81950a96179c4bf89790c621aa418742ff859e0b4c2bd857912de1c344bf81950aa625cc085c35312ed04262bd853305a60b24167896d0642128c254849d12ea25f44bb866d0a92154c32d897912fe1aa437a407f855e0c8c3a580e7006e01fa071c40b023a156c2ac855512fe25cc4bb870d05fe09f205bc2cf05a60b244b682d5111e102c054896f055e039420b896d111e102c2bd85330af204743a0874b016e1f5c3cb810b11ae017c4b981950aa225fc4bb870d093a15da054c2d505a60b3c44782c912da0abc05480e3102e12fc094840b01ca25b44478129081614cc3a087d70e9a1e5c05b810b11ae0b6c02f810912e607140ca854b12ee25fc4bc86a90dea120c26e410b8a66153c2ad855912f225fc4b982dd07d902de3a087970e9a1f5c3a5896d111e102c299811d016e25dc08588d70a9e156c2ac897912fe25cc38682dd0d521bd420684dd08ee15da25fc2cf05a60b5444782c912da0abc18b857b097a12c425f897d12ee211c13280a789be03943a28739014e159e08b88d689bf02c4328440b816a02e446b854f12f1)) (q (ReplayFast.packedGroup 6 0xc8403a8073083e10944b989710a8614dc020833912fe25e43d584550d66174431b819280ff106c20f897112f6010419880e880eb223c03989750a2e15f4202811d00ea25ec38980b480eb01b444789750a2e1014214842512de25c402d8339008223441a88aa880e725d42c5855f0946129424d896f12fa25dc211841d085610a41b9897112e6205c4bd897f05ba17e407487410e8e1f5c42c900b1422196c2d6869c80a300e416a82d3059e223c08e82c912da0abc028897b085210b4212896f102e25c4039856f095212744be89770c92040c052896b12460b5c0e882550e6501ce16a82d3059e223c01c805112f610944b8851b083e25cc2168817085225bc2be8405023a0abc07487470e961cbc039857704fa150c29b897712fe25e4359859280e70b5416982cf111e00e4028897b084a25c4216881700821014189807480a300e416a82d3059e223c08e82c912da1c4c02889790a2201cc211841b12de25cc03f8977039a09f203fc2d3059e01444bc82c912da0b5444787cb05a60b3c0288979007201cc20d89730a6e108c4b782d5111e1444389858b080a0474164896d06421d0480387d70efa12a44be866d06e6196c0da897e80e70b4c16482cf12da0b54447805112f202e42888039080a0abc4b880730a6e25cc21088170082075419680e680e70b4c16782c912da0b54447805112f21c4c01c840500e625f4288811d0f96401c3be84a9095a25bc00a884680e70b4c167897100e625fc164896d05aa223c02889790a221c4c01c858b080a161408e83210c920dcc34f89770f96401c3be849d12de0db4220847080e70b4c16482cf12da0b54447805112f200e42c5832105ba1aa429c807312fa19b432d86f5177a1f6a039c2d305920b3c4b682d5111e1c4c01c8321055e0c5c29c86a905ba02e43e580910e821bd4806865b0cbe0a4c4b581e90495014638984430072162c2c282d505a60b3c44782c912da1b0c028897d00e61a8436d86d90d6625fc16e808112e2146c03f8977087611c404b854312e6108420e881700b625bc02085af0b36191c65e409785a60b24167896d05ba00e416a888f055e024437a865b04c1024628d8405023a1f6c3f090070f1203a42548817085625ba040c405084e108c20d881712de25cc0ea85af0a860202039c2d3059e00e42be858500e6108c20d896f12e6194c37183b70a0210ec08540738ca601ca03fc49f0e2600e4202858505aa0b4c167888f023a0b244b682dd0cba14fc10590670b5e17e44b7841d12e501ce16a82d3059e223c4b8805112fa1c4c01c857d080a161408e82c912da0c841578323062e1b8c2e880730e0a25fc16e82891246223c28d858b080a16142d08471087602244bb8019093e14fc40b804111a101ce4b8851b12fa162c2c2865b0b2e168c2d08471087625dc24f82e30e8a410408f816b1245014638980390b16161419086490d3e01442cb86e280a30c8401c858b0cda196c324869f080a161416a82d3059e223c08e82c912da1a84359897f0b36170c16e847112de10ec4bb849d0a7e1bd43f087890a360d4c4b8841b12e500e616782d305aa223c164896d06420c8c01c85090aba15a428b851112ea25e403f897f05ba01444be84b90c9204a4336869f0a96196c2d68973016e25ec2fc900b0fbe216431181d30b8a248a028c2d305920b3c4b6807f12fe0b7416a888f007214444bc851712ea0bcc4bb851b12e215ac2ae8509055e0c8c18b80970cba235c2a78129096e12ec423809112f6179c85880730b5a1a845148050812309944b789770cba25b416e85af017a06e43dd81c90fae17ec4af40738bce01ca03fc2d3059e0b5444780390a2225e428d89710a2e25d41918167096e12e425d896f12fa211c03f897b0bce0654858407f84ca0c5c16982cf05aa223c28889790a9a1acc38387050cb617dc28b89750ad216bc05e87c310b218742e880738ca6064a01cc2d505a60b3c44782c912da0c8418b80a912de01fc06b803912f6041c055897f012204a436e85290dbe148c383869f12f225f42d7807301c625ca048c2d3059e02ac4bf80a912de00e44bd841500fe0b5444782c912da0abc18b8091096613044bb884701661acc382866f12d6095c053409185a60b3c0668975093202ac4bf80a912de00e44bd841500fe035c16a888f023a0c5c4be85af02121e243bd87c50f6e1e5c0488977022a1c1c38285f70cb6188c185868c822b0b5416982cf111e0b244b686a10d6625e405c835481230b54167809082130b4c16780cd00fe0b5416d82d3059e0c5c2a08566819b0b4c16780ab12fe02a44b7803912f6105403f8317019a12e413184bb12ee25f435988470b5e1c1c38285f70cb60c9c14281c90a7a257c306897281570b4c167803912f601fc054896f061e04a405584b912fa16bc08440ab80fe0c3c094849905a60b3c054896f007225ec20a80d705aa223c164896d055e0c5c08a897d0b5e02ac0de853f05b702444bb41bd8ba2047419183170f121edc30e87a50bee06f44af41158932047425989770a7e02d62bb874b01ca02c405a811511ad041e2cb810705a60b3c054896f007225ec20a807f01ae0b54447811d059225b4157831705b625f41d6897f061e04a424c84b312ee14fc2bb874b05c50c3e06b82d3059e02a44b782d5111e0b244b682af0646) (ReplayFast.packedGroup 6 0x110c09c81570ae631e2164c1110b2e05c42d1859f0fa631b41b2825b04ee3192088cc7d0222155462282d9059104466228cbb18fa0b2416c811085930b3c1648cc28acf1574088c1110fa5121e0888566856b311416482e1198504467f3858119660d941648473087a110428f8c2f188a121c23d845b0222082c6534111988a30bc66180a7012613b462a8111198e064c09480fb06b20f6c1f88391084610942138907120a202c36382b48b1f1adc3588cc6859318dc2c7887f0592164e23989de859318dc7f3826c829310fc2cf859903f20b240a4458f8b3e18dc1368581895631122bbc15706ad0b3e3d78cc30b4232720ebc1d7059e2eaa14bc7ad0c960a5c0eb456f9fee29044a6456b842a2ba22b4c1fb126207e2050c481014105c6136855d040a07bc65d85a1192e002449381710005159e266855c8ac7157465d85a10a1e325a2afc13f0df6294c24686390c520a9a2aec5551976168c63345558b3a165c63445479962165c6594543991e165c64645418e1e1c44320426d84da21ea1abc35712a20532136c81d098e1c720a4c43d03ee19641368671029112d61e2835083eb12d41d7404f809e07d2134c26904de07da138c26b04e207da236c46d00a514f62d2859b0baa162c47d45338d021992260c6fb201e130433b452d85221ca2241c4831441146e1e483508a2f1c8c21b45118dda268a284ce9b0b463df2282c2e90be9140e3e385a70b463dfa275c005184d0d160c38344893f08dc24f441789d6105c68c44eb835206bc77444df89c204a226ec5211052141a11ac365046a0c92260c64f01ed074e18d81d2897f09a4127401d80660072258c0350ed5079e27981e6895b0a6c48742ff85fe06d2254c4fb1ffd0b6e01684ea85930b2416d41b58a4206d2252c4b70b29128e29186a4833306640ef9012893f08ec77644999c4a08dc70944778cfa19dc1e682d50aaa11be259812888bf0e9422ac0290f0911461458fc686ab0d540c08183185d10ee30f8d6e885b0a2c0bd442b8aa2154c3074429883e185a20bc1ab1a85029625780a4882b359c6878d2319c22d046bc440d8a6e0f420dec2d703790f461e8850d2055102e00488c0880b117c24484811e0d0fb66f382391b810ede153844085470bb40b582a2875f14842a48128875b14842a5903686e737841f38ce486db152424b85830a0d03b6076829501a50d5661081871a190d161d290c4868700b40d785d68663186c2ed4327864e0cb62d48daa864f334c016830e86270d9438c90d2861f073400142e3824e0b440b18144839b00246c981cd0b4636ca0e6c0091b2616740008cd3039a0cdc0048d931b62169c18782e3049636ba187c00718760c3c6d683651fce11cc21e844106b2116c27683db05be0e420e6c1cd1b590c3e669800103990bd62be82f4861703ac0294309805a1daa06ec6a90c090126024834701ba296217fc57b0b06439217cc70d20cd0bd61fb89b685e71c3481c4041881e144c02042ef9cde0d9473a42e3a15636ba16dc6b513950b562be858b09250b4e0148386857b0ed4094413f92a6167c8078597020604fc4ca42b18cf619dc1788896855f08545d5429386320c8410882a48513001c3bb42858d861bec32586bb098609e43b7843684fb132c29f843884ef0d940718fe684e715541774265843607da0eeca530c2e07744344263843609860fc82791fed09661458fc884af08ec395424b86ca1cdc21b420b87ce43ca0eac2eb05ea034a0e9c58105f2034a0e8c4891fcd07361cf8bba8393162c3ae41bd856207ac13b876d052506e615e88d0836b152c20d8128832b12e445a416b862e0c8c0db411f8756061c2f0411d82fa059208ac391072a42c4290860f02021bfc35b8504821710fc21e84e1091a04a2084c559146d041e37d8a53136e18bc85840e984e60232073c00d00a5039606a82ef01b1038e239879b0689035e1918329044d03361cf907e817b055c1ab40b986b21c6c1a140b787b61c9a05ac4ff10e21bec3d440a789f6029c22040b388ca430a055c467218502a6864808a814f13ec184843e814b12d4045409783e61952048c3bf072502062a588b906a210741fd807f887a13840e2403f8726222401f4075874a28b2039c35d13f2053a028c4b1025101062518339207500e616982cf0072010440b842b12de01444ba842712e20ce4216897b0e2610841578321059225b416a888f00e6145c2be84050b0a047403a85770f3e1d2c3c880e50f9611440588979085e0e44281407585a60b3c01c8041102e10844b9842b12de10b44bd82d5111e01444ba85170afa0b244b68321055e0c5c2a1853d0a6e25fc4bb89790d660dcc495870512fa25ac32d825905fe02f2020c05100720b3c16982d5111e0b244b68321055e0c5c03a856300fe25bc211841d085225c44b9897b0082150c29e853703aa25fc4bb89790d660dcc495897d12d6096426f82d710c501fe18b82af06420b5416782d3059225b401c805100ea223c03989750a2e101426f80e50e8a1d1c82087910f0e02044bd809112e6106c03f897100820ce422883af099628e2048c0390afa0b3c1698321062e150c29e85370a8a25fc4bb897911ae1acc1b989930e0a25f44b5865b04b202f2040c2af05aa0b4c167888f00a225d428b82c900720c5c4b684df01ca1d1c3c387450f22))) (q (q (ReplayFast.packedGroup 6 0x91423c8e42848b39140398e3d0882130c21e84430b2e39042da81fd08b607dc0fc903f04f20dd450c8244866b106471f4245876e392207bce3d13be01ce70780731c7e03dc1228e2d1fd216a46fd424580e614ec71f412d9fd237ec2d38a211c8903de7078229020238840fb82171c7a04b472380730452383c0808e2103ee11cc71f8fe71c5a099407b8e4503f619dc2d08e411ffe076613c84c30d6e2864724412d80e638fc7078dfb02072d046c340738c4616740394101846e361a039cdfb1c1e361c039840b1c4101ce2398e0f0b3204047238e3d09a237ec72285ad0c5e390c2cb8e410206110c0ce82971c921b1419a85b506ae19cc03941039c7a040472384731c1e1664246848f09a218bc721843f025a040c3398247048a38f421f85cf0b0a18ac1ba850703b218422e7ce3d087e04a4292808f042a18ca1bac3750c56173a268cd871c7a37ec72285ad1c1e08a411b8e21025a10fc221833583ee07f40b3c5b50ffd04b60fd82791c8a130c09685971c82286472486fb125a1342096ce430e4a33c2080cdfb1c1e04046fd860f1c41040670785991c8a196c2398e3d0c6218bc72185971c82040422184af033a16d40fe81f702ce392449586c506ae01ce039812d1751059e2cb833502cd040671e843f0cb60db471e843f0b2e196c7078473012e04041278267119904062cb8097055e196c0fb81fb04220404319c1270c5a01ca318c23f1b0d18be7f58cf08c53060c49346238b3638b230fc22904c918764f08e428c1f00244608d868c1b119471645d386f2174c2408d7e8c0f11fc510453d8b4214f2302d0f30beb0f9c67445e788b238142e887a306ca2cb459486a10bea37f42f38e070bf703046bf45f5889610d421b832521e611d404d45e78ba21e8c29d813e8bcb16b422c85ab06f233a41f3907f160a297c1ac839708e6130c1af844106a237f448b85c508fe381a22cc637103e1f541b284591c06151c67444598c6e207c2f28dfb0faa11646fe84ab1afd11662cf8e01024613842768637103e1f541b28759189217b40948459206517962cf8e010faa0eee0668ce886e30dc41dd45918352164226ec47309ba024c2e9cce9160a37ea26ecdf90b3611cc2e9848d091e168421f835b06be0d441d783c5057a13722e9ce091c0e37fc6fc84730b4a1e4c2d089110d02190c51081fd045208e40fb8df68b8b1bec4a984b90735170e1c98a6711150b9603182e488df0a3478e407180e20fc41f38f948593152423740518a920142100c2c91dc1073e38882050402073a2e0c28b111916fe0c18181191d16c626984d91c4516be2d7828d0516398a2d7cf530522389a2cac18115c50e6e33a839b0cf9042e08584ed087d107614781ee838b427423281c506a101fe1a8841d00fd163e0d781ab1a3515ce2b985668b031384201457388ae18ea2b3c39107260fd425b45639e7e1b1479b451b8d8a357a22ec45d0a3515760c18ae287770dbc094403980721baa15ec3bb057915562718402810f142c043454787e20d622a1c183165d05be0b7814a8a33112c144450583f60b0c0fb44df8012221225fc6c5023d12de27684de890f1c5c242c291051a387a233c02d006233ba15fc02d057d0fe6016803119d10df669581a91d9d0bde0c3818318c1078e82e819b03c6184a178c39f0bc1090e5858242859f162c2be8504826704cc0f74097853a07ec0fc82f7012e2aca164ceef09a63b8a03fc99b07f20b2403f843e8593121425b81288293119c0a442b5897e0512136c1830269067e0cf807d0acd067e03e85a3022231941368481187106560fd81f70d6e03dc33b41118b4601f462e807d0b4630e403e85a30fa6157408881d118dd0446088807d0aba15cc3e941118b4601f40888c5f0aaa06540fb819f0cf611cc136c07d0fa63f9c2ae41958b4601f4114894d184105c61ad8ab508e61e6a03ec07d059205c203ec17100fa3fa20b8c1710b2e065465285970ac506560b885970b42325c00480030b2e168464b800904da06542a3844b0a320f6c167835c832b165c053803118a505c665d859b19320ad42a38171194e029c62a84cd005630ba0b8ccbb0b36326401a848682cf075c35c407d845205c43ad837d188a08fc6628cbb0b36326415a85470222150c0b3847303f601f42218195125a13446608725185d01f665d859b19320ad42a381110a8607dc0fe81fb04da01f40ca85e50ced065621f84c304f21bb42c7407d82ce123424781f703f60b0c04281950cee0bc4108812708c201f4094419583fa17920b3c1f703f60b0c21e84410cf619f404281950d2e0bc40b3807d024d0df6088854306fa165c2d08c97045207ec13c858118a600c40bd814706ad160611481fb04f2029c1ab8ca5028e3f221bec5970b42325c1368547089610d4167c481188505c60b882c998fa167c2d08c8118ea3f9c20c84730886112c2ca417182e208a40ab814b03420d947f383590b7a16ec23983db0cfe198430c85fd0cf6184c665417182ae05c42d0814b035230ba0b8c157029641ac6134111822216840b882c900120b3c63a82d918790b2608885a318ba308439a8c3882e30b241be82cf040a04442cb81710b420d3463a437d8b0204442cf859702e20b241b2800301720d6486d837d1955165621e8c788b030b2410281110b2e05c41b2825b156a) (ReplayFast.packedGroup 6 0x13bc2718473091a04a41b88351096a0e5c0da810705a63f0c62b40e1837a00e407b8073077616940818e4b1ca2055c26e8e550b42053472682290d8a246c0fd89a304f2038226ecb4d16921a842d08e4d09a300d40b4410381ee00e408183d0889f15341cd43d188ca3ffc21e8473091e0dae1ad850706be22241a8410381ee06f401c80730b42040c1e8844f00e6075c01a818309961bec1b586ba89971a845ad8b5d02d1113e72c82970986113601a8a9919e90f467308297098600d454c8cf68207168408184111cad040e0818072877737f419b846509ba10f219fce031c020cd60d582b187ca428a0edc5a5007106f62cd803880bb0ac40fd40398072017403981bd1c7600d44cf83e719dd06f602e8039048a01cc7048101806a1e14001833f135101760808df9037a38c40ab805d1c3e053411b8d8480bb040407b8df9037a38c40ab8e2f00e60534114805d08e62c1467741bd8b2e113c6fc4101820201cc28783bb00e5040612280730b2e18146ff403981ee04041e88073066a38cc0ed8b3b167e1a8401a80391c6205a60ab8183029605340d185f3037a05e201cc3351c66076c0c18073089a387c0b486fb0b3238dc1028fe304f21eb435d85230071113619a8e3303b6060c0398035089a05a437d817904f20492226c26319dd0cd60ed859706690f46080824503b701cc6fc81db07770eec70041db80e6076c2268dff165a2ca421b843509960d94879820b08ea0c9446283dd07a1076e0ed8072889b112c2cf8e0483b700d42cb8e010bea1de20b3c67f0c810406039810109a238ba080c10101ee01cc0b381db1c621134227ce3303062b8c677444d82ae07642088e3483b31bec09f855f091a052c0ec81a10c210d5e4dd844083b701cc080824502cd07662f1841f054e1ae20b3cdf91bfe07640b341018b3204047178dfd1ca22d345a486a100e6165c726839f0b0e42144a78b47089a113c20485371ff904062cc80f700e6165c0ed835700e6143c71b81011c3e08140f68743028e12c2080c18300e600d40eb81011c6a1bec5d086ba86af091471941db8b2e37e4700803503b6380c37d8fe10986100c84441db806a195c7004169820638d207bc07303b6386c1ab8e1101ee16d470e40f783b6386c07b80730b4205a21abc1db01ee01cc2fd85a11c2a057470d41db80e6076c1ab8e6b01ee17ec7298d8f07031204873435783b6179c1ab8073070216d472f8b411b21179e1ab80f703b6166c2f385fb88ca3ffc1b6843c8bcf392c0ab814d047e36222b6c0350ada2d1a1abc0f700e60d5c2cd8dff1506380c2d085e486af03dc6fe83811bfe0d5c6fb82390b4a3814510847321390d5e2b78ce883b7076c1c083571cba21cc67e43578702076c07b80730b420d5c0ae887319ed0e062cd80f68273254409c4375800a00a400141db81ee01cc2d08e0102ba381a07bc07301ee076c71c8e3b0b6a076c70680f700e637e419a8e2f1bf238ec2cb8e3306ea130c220847306ba0e041bd856d830615b42f0437594be33ba0edc07306ea091407b81db00e638242dac47f21cd076e03981db06e911661f281ab006a05ec06e838883b701cc0ed850f1bfe0d942fd41db80e603dc0ed85b50452143c22c45cf81be05ea0edc07303b616d66fa8e110b2e0edc70a453b82fa249a0edc07303b6165c2da853b09a116d6155850f1c1238046fb891101be0e7c11c89e914a2279229dc56f19d20edc67b44d18a1e37f20edc0730a1e37f401a85971c02076c7f0446387420b4c85b909488b3253467443b7801200d485c40f780e603dc71c83758a1e381a07bc07301ee0dd47068e1306ca03046c043758b2e05a21abc15d1cad0cd619a8e30825b15bc67b40f781ee04b47188df9066b21cc677412d80e603dc2878dff025a07661b288c50bce380a07bc07303b2165c07b41d980e60764122c50f00e507662cb812c82d3057470a416788b216aa096c15d1c01040e0c18101806a3fb207bc15d1c6501ce03985a9020101ce6fd8e0f01ee391403982451c4101ce6c3810301ee39147078dfb025a38fc0ab810100e62d0c5a285a11c82120448d8435029a27c42238229092a10e40fd89a306ce14dc13c86ed134e021a07bce0f1bf604b471f815701ee38844a38d8681ef383c07b8dfa820704042d48dfb1c8e383c081812d8b360406707810100e638b42ce812c820338b40808dfa825b38fc2558d86820301cc0808e4505c2361a080c1010b3205a2080c0f70202388207bc63704ca08a47f487d880e7383c07b8d87046e059c71e812d00e6277c21e845b08820e6c2a690c70b8a187207bc12d02ce03dc71e8e210b4e39140398441087a406422d85a307360764720412d9c8e383c6c3848902ce38fc11f812c82cf167407bc0f71c7e01cc71e843d088637ec23284191c5903de2cd8e2d1b0e383c07b840b1bf503de07b8dfb00e638f47108e0f00ba08a40b381699fd238fa0b3ce3d00e610f43068e211c1e059c0fe81f904f23fdc67841679c7a01cc6fd843d02d239142d6844302cd0176220843d03f619f42a6805d0df6431a0b4ce3d00e610f42218dfb08c638b42cc833481ef37ec707816901ee3914122c2d91b0d05a66fd8e471c1e05a4081c1031c7d05a66fd86231c1e3884004824502a205a409c81fd041b07dc10681f8848b391c71080f71b0e)) (q (ReplayFast.packedGroup 6 0x1f402b8871077e0e5c39383db10ee036c23e89f10a9911f686d84b311da131c66f8cdd0da611f2259c4c713e233521d6c23707be07c202bc05700fa0eb42598a3b07b627c46bf44b3875a015c6748df91afe23b46fb81a905c2381430f814e84bb08a4182405780fa015c03e83ad04ba00246778d85096638d44a6906304520c1471c44b39fd61ca4114823704f207ec70f425d84ba119c001425d875a01f44c58ccf11da33b42fa857719e901f603e83ad096609746108c4903521c9c43880db07b60ef462f8c69119e31bc2cd8c6720a21754635425d80fa097439383db0c0a097439383db09fe009c26e425d875a01f467484b30b42097457144b380fa12cc06d85bf18be31844768c388b7f01f425980db004e000c00385d90aaf3a040d490771b2d13760d4817b11ce1372259c07d075a37e462483f90219106e11b88c1026307b4098814c87b321c4393841b09fe165c1ec85c30af2192c200407d875a1ee4259887101b6155c1de85bf00fa000401688c1183901f6350859b00fa2a345448c2f02d230b22dfcc250b7e2b8a2eac5a50169155e25980db0f72155c2ea8003005a309c4768c1c8bab0024613906b20ee30f22abcc25098e321a259c7b9075a307c259859b10e6314a259c3ad0f72313c00484b281b713fc39382a101b6155c36040dba1020a845cb80da89bb00b40d4806a8967262c00183c1804e307a1d6c42f05ee04bc25985e5075a28ec1ed89f1078233421d6c2f7075a04bc4548cd0875b0bdc4a68237114e04bc6d284b305ee04bc05885a109ba166c306859b1b421bec2d282f50c1e0f3416a8493211217541d686448c1f23ec2e28583015e02a2306cd9f036636722f2c2f7025e22fc8758cd089670bdc0978a790bca0f06145860c860b403c04f84b303ce0e4c1e083048c1b00047fa45e59a0a232466845d99a0a001c61044bd93e23652250c4810bb10bde09782f7094212f468485e51a0a28ec1ed860593e233422f2c12f1a1612ac66844bd89420bdc09785e51d0a3a1c3028e81077e28ec2d0839307b61694744896703660d747478e8b08e617140f38953097a0d42302c12f1d0e12ac6ca44a185ee04bc2cd84a11a0a17d62cc80168943166c09784a10bcf15bc74044a1825e1794742812f1b2a16641708e8c85ef04bc25082f71a1231942c886bc85ef128409782f71a06317c74085910b423a2217bc4a105ee04bc01885e51a0a169468885e71a26246c1aa8d0f0df6268c66881dd07b627c21aac1ab06a9179e685908d0c0d179601884df83520afe15f894c89430bdc25084df025e0c4c75744a185ee04bc4488c67095630e217bc4a105ed16d674790631b290bde09782f70b36341217bc12f0b5a166c34182f715c5128609784a11122317a250c56f112230821aac9e1057f29040bd412f86aa12840978093057e015c7b388731a790afe0978093099a02c415f44a1825e166c25080931a7a165c2ae8f6888fb1664671412f825e0cfe0188586825f04bc1aa8057877e28ec1c984f307b616841ac835f06a200f42108056825f0d5409785b514f2002419f8f2906fa284a19fc5e508fa179c69f84111fd20cfc6a145e783522484509830907b643647b945e5a0e2418c0ab8d3e8bc717b486c85d48b6b04bc53c80091ba2055c7fd8cd6825f0d542da8a79001204bc2f18d2b0b2e157479545e394f20024018847d0b2e15bc6a08183113605e44f88d4304f20f6c37d81dd03f511f60188d4701f606a4035830907b643647c0412f890200c4838823f025e11f40bc45b594f200246de856f19ad15366e9855d19ad137624080fb0e150d56018835509ba15342c38c2489bb0d5426e8031035216545098c8d0b0f0a2c096435589ba161c25080310b6a30b40ab8c270b420d542e9c14d0452288c0bc45b58302001459745878a9a01f20d9c3f10365154e27c8ffe8a9b001453c45059a5605d42cc8d4489c7154c84444dd8062128426e8a79000a166c61344dd8006001403ec55d00f913468768333825e3fb20ccc23f0e55020e0978ae280af0efc1a8833300ae020c0cc80208997060c0ab90e289333d044398d2e87a315747a143bb87ca22ec4624357874208d2122c181165d07961f28fc308e60d5a0edc489144106f6146812c82db119421e8fff091e123427182a706e212d20a4c4650267424c21e412d800604cc0bc40f784360522070c1d11b0500e6039803901c236042408b0519d5038601c80f701c1040e8438a5e81ef01cc7088465087a218467540e1807237d41228e0c807303840de80730206076c01c85d30776055c0f2871501ee14746c640f79cd2052c7f1816d149900e6070810303b600e407b807307a2174c0ab812d089b1bec0a6814b045206848078fcb0c2d04b62d086a102ae052c09688a302ae10443a18e6487a3040c0ed81bd077737fc72d8e25040a07b424c8d8a83cb21cc676412d966e2cd42688e26820703840de803901ee01cc0ed8103025a174c0ab814d045207ec282891b03ca268a096ce5f09a61132081c5a1025a040c2f28157029a0cfe11484c103ed04b60968d8b090227c421a83db0886041c0dac63506a104b672b83351cb1040e19f803502ae052c0d584cb025903860de80e1020637f47258e2302ae053411b8d88820700e407b83d101ee06f401c80730b4211947ff843d0986) (q (ReplayFast.packedGroup 6 0xc640e9416f800205ba16ec54505c904462e88110809b04ac0264049800e0122078c57901e2139407241ff847207b40f88a210a66053410181ff05ba14fc0ac82f2855b15bc684426f809a09bc74a820b1a1109be026826f1d0a0ab4759804d059b06c46cd42ad809a09bc74282ad1d6e01344538d08855b013402b8d0904e72184215426f809a09bc75983e5066e01340d590510d7909be19b804d04de3adc0ae86bc84df01342d286fb0b42049413c8ff71a1109661d090da83bb00cc2c341d9800605be0ab816e8383135401c4131846e04c20ddc4891e91065611b83fc80fb000403e416988fe12046ea407d866642fa026c057009a00e4350807d032a00040dd81c103b202540ee82591ab22b9c57285a102d2356a12cc057009a00e403e8195000206ec0e081d903d204b413c8a7f139a29a427b8117062e0c642d2822683bb015c026803900fa06540dd81c10b36076600480951a7a03ac66b823709020bf419541c183760654002800900fa309c2cd8c2d02ae053411c8c35089a42fc61841bb832a020e0d48082832b262c03e8057098a230466c409581d613f45a7845304e629fa03ec057009a00e43508095000201f40ca81bb159e2b4c2cd8d310b4205a469941bb80ae013401c809500fa06541aa81bb0352297c26183de837700142cd88731919065600280091a563c9464380eb06fa297c26180d904f2206203ec09500ae013401c9081045201f47f482a12102001400481950b3605d4616419585424204613817587d2273427b8b9682671bec58987ac812b131404a41078896145a04ac09500ae041c1568d2c820f015c0268039045a42040fe8229069a25346a640978df621bc23e4095898a015c0268039131634b411681fd0b2e400c6a7407d80ae013401c85ef2101013603e817500ae29e40048005012a04cc04b8195037611947ff8149087a16840e0804d091a0a9c074c30d06a222e4083404d9ffe13bc232843d0aaa3ef424b834b0b16043c0528749011a03a4026826f004106ee66b8d4505b234aa0cac5a51a7e335c38a8d2a812f015c099855501ee06ec2328fff029210f40e080970df606541de81dc812f168404b84ef087a3ef424b8913117209620e0cc3102da10520ddcd3f19ae055c5a084111a8e07646a1413399b2353469d8c2902da2d046aa409594f2002403e859b0a0a29e4004807d02ea166c66b80571a760abc04a8d430b2e350404b818302ba351c48d81270c5a0b343084095816227cc2fb83e5026606ac86081c103760bdc0428fc3012a2152164c6fb0852184203ec2c9005601f21dec8b903890b260ba8057059243ac00483bd079a06a452f84c31ffe284c79443cd8b360df418485971e550ef679283558b360ab2164c175172a0b22128c37104a107660ec85aa85ef07040dd841711c10b26875800902ea015c16482f70b4a11947ff85a1087a0d54831894d093208a40ca43558aba376a17bc1a909250b262cd81a90b2e0c247ae42598d6e162c4db417594f2002412c82c91a7a0bdc69781750b4a357a17bca7904b20b240048d3d0002166c6ac815706aa05346ae822903ee130466d823f1ac10b2619f82c885ab00042c342c984b229e4004800100ae0b242cd82d509aa0e241ed83e510861dd41a98cdd02ae284c2dd81a10c32184c6704041870e0e2421b840707c6144c020835b08ea40ea16acd2d1a9a055c2d08d4f04db0534114893304d90b2669d84d51292335a15fc6911495096612c805714f20afc1648a5f03520f9c000806b017e05ea164c1a90b36284c7c442bf801219a4041c0830295096641a805714f2096415f82f7114e253411482371bc21bec21585a50cee168416a83cd0592422217bc28b129a08dc000889d1bb90afe02b8a7904b20afc1de84b30bee3cf42cd82f68967015c53c8259057e0ef40d4859b09321bec2d2891b1fb2268a24cc1a914263e62215c5a511f6072429e43bd94f2418c02b83bd1b7d0afe53c80570352000421582bf1e7110ae00084d084b310ac24c81a904b112662158009129a08dc6e7442b801210ac41a8f24885720d400481a909323d7c215849394263d6a215c2af1b9e418c4a68f6304521bec48d8a55201e19dc09386950c5a10ac249449980020d5223ec6fb0f5a0f6635d85230dd50f466448cab05b230fa1dec00109bd0bde79a8f3902ae1132156c8731e69059e0b38952825f150c6a0407d85163fd202bc093025e01f402b8d09129a08dc6cd412f80fa015c74282f701b637f203ec09300fa04bc02b83bd055a33cc43883bf1a7a102c66d42ad80ae04bc23e84c705590ef61de8cf301b634ba1dec4c7055a21c406d83bf1e4d0ab671785a10aba393203ec05707b201f4393887109fe0ab41e883bd185600144608cda877b015c1ec807d09fe1c9c43882ad03521b9c64a83bd061232ca1e8c4ff0e4e21c415680db1e4e34bc1de83d087b3015c004807d0e4e21c427f8397055a0f64869849919b6356411b85990cce357a24cc72710e213fc15681a920ee19ac620447d8e4e13fc1ed802d09b90f6619b887109fe036c39382ad1b82126469781a907b2417c7a4407d825e015c0498cf30b2a314202bc47d00fa015c43883bf01b612cc2ab8d04896701f402b847d09fe12cc4768cd103520f7e01683df02f512ce23e805701b61c9c1ed84bc88fb) (ReplayFast.packedGroup 6 0xb40d488a70bae3b3205fce6f05de39c41ac83db21b214f4071406b8372165c1f3802d085e2c141c283890a6a143484182ef081e12740d4814b15c63fdc0a7806b04aa072c15982d7023602fc04c877f0b7205045b741b983722e542b78517812639c20dcc1b90ade364a264c56f07df145c73741b983d200b431686310c5e0de415685990ade39fc73d8b6b1cde39f473b8df501820a44362811f13d603ec49e80c30e420d8c1b083ef099206e2317cb950c5d18c65ca80a70c5d18b62cb862c8c5f39c48318eaa8c5b07a45ca82ac8c5722bc4c546239726428474983651d49115e22b834f0acd007e148801e848b0014122461f80ee0c2a307c031199d032607d80a080c705ec03180c88c1b153c08b4529a1e63afa25bc6fb096e10fa276c9671d3d0af614580c7118e07ba06fc4c301bd043e6388ead0a523b1a040c4650b0202a42328fff0102043c27682bc87ef0a4451741e783ce0e4c1ca83f705bd182e6e585eb1b85181e25582e11ea114a61f3860a878300c41e042f3835e0f9c01683851fb6227428682f2896f192c2949088824712dc0914605898600fa2ffc3a711d22a022fec0a5092d042627d80eb01aa042407245f9806a227a2f8ca81097623922f2c4ff0e4e03542ac80e48bbb088c45e456980120014650456186ca37ba00fc03309b2007a070c0e11c3d135e13b8f3481c303847124479899e05e2214c5dd145d0ff60c185e087f33d847ad86071ec5007e00f8560860f0a341f4428f851e07c418386b087d3009c2f84245804e091215ec2bd07210f7e7a08f271e861d6464543ad875a26f44e085f9125d0eb60d0892f0bfe17f451942cd94b639da0f2c53d1cdd07360d090768363160c2bd850081bb037426b40df851e24f206ec0df03ca037206fc0df1b32341c0d884531d0506c62148d0681bf15a406e82cd07f2024c06f81b1035e07341d683df134a15bc6fa43df9c121cb473f43ad9b4e14b46bf41b183d2334468a8d01055a06ac23c859907d234442cb8d0d0d8a3f641fe40df81260eb40d883df01be1ca21efce0911023a421d6c4fb012606c40d783df075a1ca40038279051a03640758c5e875b126474883ad1cfd0f7e0008da70bae36520d8ccd107be06c468043f981ba15a41fc85c389f61104239843f08860d1c2cac8d306b915a606e82cd1d26365c2f28d051cde07342ca43e587e221f20e6c4fb0e5209e42b440dd81ba368475982cd1d3618340168d0e81bb03742e18d9b1d0a06c473940dd859a073430283e50c0a07a415680dd0c1e00b42408a770b32344230ec05701b637d2307c60d01bb03740168cd081bb36646c980571b4e06ac66883f104c6368c0bd80dd1fe5183645780028c0b365c24087251a0907361668605039a0f9601a83e50cae43cc4568760839b18140e68d9509021c9468141cd8c1a000c4578d99039a06ac02b85d71b4d18360168cd111da3402302cd970bcb3a040d88e6e87f30fe400145dd84f22c8a166c2cd09af135c687856f1cf1135e7458d0f1b421cd473c42cd89ae0b340a485be89af135c16685e51d0a170e684856f1ce5135e26b85c31d450b3616681490bb917d60a08eac859b17d41668e728beb17742f2c8ad0b4217922eec4d70bba39c22f2cd93066a367a2eec1b11b3117668438a188bab009c0c390568b771b142ee44d78b360de415684d71cf2015c765828d13aa368226bc4d70b76168473b45bb9cea186c2dd8d0089af015c1bc82ad09ae278411b8da689af0de415681b10686334207ec4d701f917161bc85bf8b360ab21fec1f707fa01722ddc3f115b50ff60fe867f0c850ab61568e830b7639c2156c2ad07fa12846ca43fd87fa0ab42508d9287fb0ab42b784a119a10ab61568e6d1d0a0ff47408d031d0e015c87983db146e37dc44c8e9087fb340c02b8e91095222646fb42ad855a16fc73a42ad855a39cc1fe82ef1cde17641ac44b7896e116c08543fd8aa634040538df51cfe0a442d280a70246168426185c4855b0ab42ea83fd0ade341487985d98e3608d22eac2ad0baa0ff66fe8d090062015c1fe8eb88bab015c2b78ce91a2a0a442d28d11024616842618a191a1917162e2893d1b3e28646d345c59c0a24f46d142ad814e0ab22e1cd0707e227c46cc45bf8ade342a2ddc56f1a0d01fe1df846500fe28ea2d5c37106a116566fc8d970e5a3412071c0e306b5019607c80648b0f00a4266430382fa0c0a2bbc94d21c2358a2abc1a90bad153600384c48a7f23542d388b284df09bc0268eae87db22541f68dae8a7b00240038c5c8a6742b44524075830e01d2291c29114b5145e3bc8e768a0b060c39044eb8742001c1a390b705a5137e146828b1b2113760c38fec89a30a2c03944cf806a00c403944bd800e311a259c5a51df11266750800718e1124e016854288a715bc7384429899e39c220acd1b009a341a208cd99009a36b2195ceab114e39c211fcd471a3234fc11f832a881b136407e43fd85223fd21f4cd130012351a1efcd03001234aa1e6ce6f000a31d21decd01001234621bec5d9001213aa1aac1cd1b550ae60788a7105720c2a15ac217056a07da1a6c5b30bb50d2e10b901903ee0bac127832104e20aa4472827486671b14178432b9a8e28846a242fd9a26057468642f78b8a10f200fc3db003d0bce14185b900d50b96203840c83a7))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc0178d0b06b60d741bd834c824b040c15785a1001634040818057082a037417e842b08fa11cc150877519d1040e0058d150206046e681828d00163404087c9d519a1040e07a81e90b7d03d60058d150702334206fc443057903261468574816b0a4449e406983d2040a01fc2a102ea4202017c389070e10dc1ed8397088606d2005c03f001601a473980b500ae3a8c1f3802f04de166c06f40b59ce606141318e8480d301a400585a51cde00b400188af1b2501a600580b500d20f9c2d2815906ba11fc1f38e9f21e6165c75f4069801602d403483e701ba032452f85a50df60de426184d50dae1eb401c82a11d02253c74440c9801602d403480dd14be130c3d68279160a12440f8406980d20c741318e9080d30de42d28068816b002c05a8057019202d402b82b3016a015c00581a901ba1bec07a82bf1d4903d605a800b00ae169474980570956104205ac00b016a046c08140b5816a002c07a81038b320ab207ac069131603742cf81030bda16640bf810f01ea22dc23985ef0cf503d6326864f0d2603d4047410f8002155c7504103805a000c2ab84988193098c74140b58b4a002e01f8103001602d47398e9500ae3a8c1f3802f0191037e74a80c9865e015c751859704dd02d605a8103001603241f38e6f21e639d42cb80cd1ced03267378e7b0896037473880df1cda0ab430e85971cee0a245d68c5d1cfa0c146c982290191037e7378e7b0896037c5d68e7c81bf39ec06e8e6f0896011205ac00b020602d4087812501be056601783e702b22e4c3bc8e9e824b037402b83e7005e1bec09285e70ba20f9c4f890f30ec1049616b812507120a840e0410f816a00bc1f3800b02b613b43bc810f01bf165c06f415b816a040c005802f07ce03741c48003160a0e14218804521060cec74e415997263b12087c9671d89037e1f38b930a523a7a05ac10300ae037c081805700163aa4749844b016a2eb475540b580ae3aa422580dd008b10d4142847302cd002e081803f001639cc02b8ea30b3609ba005c00b008a166c15683e713e2364a022c00b008a39f42f48b931ce1011600580dd020601141398e70808b168405a8df50516072c0f8825d18b9002e00585bf008a2e4c2b78e8e808b040c00581e50b7d002e00583e7020607944f8810e8017011408181a9006e00b402b8b7516f20cdc2cd8ea5000605ec0a5827b050605640ad800a808b040c01681cd07ce07940d2800307ce0e140228ae283cb015c13980dc839b015c6318057066e16443b341a592ce31ba087c9671b49040e01f8103039a043c0f28e6f034a39ea034c02d0aae000c034849883cb040c087802d0aae3a844768da6821f040c01f810f039b39cc0c2c1411d71043e0818185021e39fc18e8e70821f043c034c02d0aae3ab40d48ae307ce41fc2e58068821f00b42ab85a1021d06160818185039a06e462e41cd9cfe0a340e5c5a1059906160c281b9877e28ec1c983db09860c5421b4185820616840a08c710b223b1a0bfc6ff05e9042e4f882370de60282081c03f0206196c0bf810b030a39b47408b6f16da3a3474881a9005a052c0bd8ae304fe0a1c0e582e1129a09541204185830a15bc73781a585c2364a0c2c56f1cf505fe0bf85c5030a3a4418e8e82830b114c1f3802f133e15bc73f417f807e042e0dc8e72820700fc08181cd021617a40d2410b86f20ab42d680dd0bee39cc5be8eb51d723adc75886c5129a2b8c085822f047a05fc0c283db07c240141c883970bb5073608181ad86f201aa0d2c4a11b49042e4f58d9a8207069401f81ad0206042c12181e48217073474a8ea307ce165c879810a848711fc5c98a771d25079674a8ea3019a3ac20e6c5970c45069601f81cd1ce6069473e41cd8b8a00fc0d681b9034b166c0d241b98ade3a120d6ceb71d560c74766410382063aa20d2cb930559042e5c98eae82072e4c75a403f807e040c2a980dd020600fc2d281a508ae042c2c583b50acd06960d281ad020600fc254811b1cee39fc73d85c10bb106b62d0803e834b040c1bc85bf007d040e06e803f035a040c2d081a508561694239848d096e0a9c58282c91ce207346cc410382060caa0d2c1a5172a17d20d6c1a5172a037e2b78e82817f2674072406b8b2e0ab201fc0dd017e01ac01f813f01be00b40d281a9172a3a0c0bd827905161eb427e8038834b2e54738413f89f2182425b86530c95037e01f856f00d602fc0f480df1ce20ab427c8599052d037e05f8e77019a39ba01fc02d027e06e401f81a901be175c75680a7085a382206fce911d06029c2e7403f827e02fc035865b005a39fc5b48e6d1cee39c4146817b035a0694053817903de07c46fa818504a6090c06f803e837315bc09f81e9055a16b405f806b1cfe39dc73880a7110e37d41488605143104fe05f802d07ce04fc1f781a90372175c75087791d8d06e61f3802d05ad04fe1f380bf005a132205fc06b017e04fc7e5855e817f165c01680bf03522e5415685d70e6a369a05fce6f05de39d407190f3172a07941ed90d91ce101ae0dc806b017e103c02b8b9505663a0a207ce7d1cee057428b40bf837202fc08d85b485af3a043bc8e88817f06e473f8e6d1cfa0a3482c8d9280d701ac2cb80bf00ae2e5415682b3914e3aaa05fce6f1cea43cc7f383e708e6265c738406b8b2e01ac15680bf0237) (ReplayFast.packedGroup 6 0x3dcc1dd8f7c817705ac23e82a305da03ac05d80cf036d027e37d82c90c2e07241fd85510735025e0aa859d03d2070437d844d02a2051c0a782290982027c4d18145020a0c6404b88e511b907062ce8015025607040e58243020e07ac879836507b602e41c8839500020e5c261832508860af46798ff319f507ae6b3886b19e9041e7fd894d03523fdc5718151046e09e40f5828b02fa051455986ed024237940838e64838316740aa86a1038201c40fa8fe721e60d94239843b038a053c114867d0dda0dfc6a8820b1ab907160d581c51aa2082e6bb844b171d07d60ce8d4c80e300b47fd894d03523fdc5718151046e09e40be814515661bb4090807104163772038c0711f2a1de47d641c1802a04ac20b8243029e08a411b81c11a8234ec1588d42838302c400a8ff704f207d47b582f31eb1055600a859d047a04ac0cd81cb04861e2c0e081550482053c1298fc71fee307a129c27903d60a2c0838c588487105c233817b051638d471887a3036633ba11ec23d03371bec2268151028e053c11484c11346051419483210335051e0a881a1028e184416481ed0ed22e7a11ec0f5000608f400381c102aa09040a7817b04f207ac0838cbd199228546194241828e25344f08c30847b03d4095841703ca05440bb817b02fa09e40a28ab30dda08f469f8d411a76350c1a28c26847b048428485911935055685f8154845f0f6436041f5939a29fc26184370872110c23983a7020a058433c41e58296113420b41cf889629dc0e6c353171d072e27f88710e4e299c20085590af22402023c397008d07160d588aa836b296c13c83a505a62bf45354015802a01340ad419d9aca0cd46b3415381ea353c6a884dd1851006e6ac8d5f15ca07fa00ac5a902a6119421f843d0396005400d854908ca0d4425a845d03ea0e9c283401b839a054a00ac1cb02a6119400d843d087e1524261801509ca0dc41a88397001615bc5a38245185100562d08465087a10fc2a485fb0a0e161400a40518b020142040c4a9010101461df81c51475006e2d081cb02a616942cd800b08ca006c1b78351096a0e5c7ff84c3168e06740da815f07a1006e0a981cb00a2079484e801b039d07962d28465074e17fc54080eb001a0c8c15b8052839f072c0a9909d039e054a00dc5a508ca12342478fff075e04a41a885250b6e022c06b82b70036016a028c465002a42742fd81e51ffe0d44272805083cb20a41ea8583092d073e1b68ffe802b119421e8fff091a123c52e812906a2149400a41cda13a0d7c83941cb82a602a623281cb213a11cc254858108ca0d6c1ae835f07b60d4451d80a903ea3ffa0e5c36f076a0d420e0ccb5196232cc0d98c2a807b152c322803d0f060d4400ac0150115069e2408dc6834b146c6ad419d9f423cfc16c8de282ab3fec61841538b4216a4005859b02aa06740d281c102a506760aa859b001606742ae8d590aba060c0e5419d8016054c0aa85a50aba12840d341558b36054c0058155033a07060c284a119bd05560aa855d04da055c2508cdc830b00b40c241a799aa339c28e8ce282a71694005859b02a6069c0e041a59f463d0c0d28faa838307040b788731aea06f469941c19f663d3428e8fae834f069c2d281830aba07040e5c16f1fd217cc51781eb1a5d07067d38f410a3a3e920d3c5a5030615740d38fe90be605bc0af81fd145e09e40f58c251a7229a43908cec834f069c7cd81b59f2e147479a41a78aba00d4517817f9ada0a3469841538b36002c0a9819d0016166c0a9817f1f2621cc6a7417f8016166c0a981a710e605fc6ba41a79f660e046f541538b4a054c0aac55d04da055c6ac415383061574136815702a605546a68035096228bc7f681a7030635b44cf827f07ba35a457590050b7506960b781bc833b356c4398fa2830b020c001417f9ab6353c1c08cde82eb05f407a817882cf3d1c7998e23052216c450c415b8b52002a0acc0290ac9049619b8532823f07a41f6411b8ad21262087c53d079903d601685f880d3097c0e7402f804e15c2005c00b005e342403485991a161694087406981ea002c0178d090b42341403480dd0b2e342c87983db0abe344c0e88cd081eb002c680806900ae105401a802f1a120374686815d1a2612dc26180f51fc2341207ac00b005e342403480dd1a02015c20a8d0d02ba344c25b84fd0856067424682a705920c340b584b508fa3084035c27914b501a607a800b00d600bc68480690b2e342c087cd050b263f9a07ac5a500d501a60058d1500d6340407a8069021d03d601a800b1a1a01ac0178d090b4a1ecc68284c31fc101ae0058d1501ea047c08d81e900d5043e681828d021d047e005802f1a12345408f8d0501ea165c685835702b1047e2d080f58016344468686c501ea0494682811f02b3005c61041258016341c0058d0d005e34242548ce90522176207ac00b005e34246888d0d0d8a0de45358c2101ea34141cf82f1003a05f415c8ce881eb00d407a4103806a1b1450c838714061aac14383a307c60be207ac00b005e3424232843d1ffe11cc261835b0c420e1a017c00b01ea34040178d0500ae105401a8003115e334207ac00b020600bc6828d0101ea01a468188ed19a1040e005802f05ce3412017c5a50b42002c0928d031a2234040818057082a00d406e8d0d05fa10ac142844d0b36)) (q (ReplayFast.packedGroup 6 0x130c2ce8393072e0d042b081410d09026e04b809b021a307204dc141097a262a02dcdf30282338a024c0151a9100662d3801b002a012404d821703ee07e417580c70552063c07983d7028a24d425d84710032149c02d40c7842e07dc0fc82eb0ad6239413882e28137006c02485a30136038c01a8037002a033c08380c702ce3d0a063c035051a050487085d719e608cc11581a309b2031c3da86ae820f3d2c72a828b1fee358a071cf331f2205046a5409b8092026c07180350b46006c0958015019e041c269899f1fc20f6c2d7817b1f7e1ac47f981a11662220a083c1071f6e0c7c7344107837e398c0668cfe81c7026c01a801b009200dc0958015019e2464243847914060e1c0bd84070346062435780e31e61033e08382210286033a071c9191c76037e06f84368137006c04d8fa11e7605046a9409b8036168c02480e30b3a0054225809b13c601cc08381fd0442191c03a856309860322083ca8111ca12ec238851f0a4e01d40c78a708137112c2a08f3f17ca3e6c21b84351aae43cc19284751fee0a2c04d40e3803600547928f65028234ea067c075161229c203ac0eb11e229fa024c01b0256167403a8049020e15340cf80cf0f7e32c465c86c50662258c65a83db0bb6186430981a118560b042b78c8a819f00d43c28ccd197e112c1b28b8e8093167400d8049194632bc614856f028206da024c5a3003601247c88f8d097e3e2a024c01b0b46033c013812b01c620b40c383ab0baa012410b8f3a81c7001c095851904b60d9440d40cf9f4214647cf4075802a006c2d1812b019e00d40718f710f82325403a8f6881c7006c00a80e3193a067c65084d314320e1c13c828d203242ba071c59d0b46006c00a80e309a6168c095801508aa267c1d283db0a0603243ca821703f209e40bd8fbf0d620684598850881c73e0c7bd8187074a0d144b183eb1f0d033e00d812b002a324c7b2876714b609e414690191e4902ee11f8cd68037006c049801b01760e7410b811e8177033c2ce85a30036038c05d8b95028f34c411a839f1a65045608382350f16323205dc0e3019e16742d385a30036045405d8b95046a43cc7f3839f08e62d3c21d82f719ee3fbc6b940bb972a067404a80bb02aa3fbc67a411581c6033c00d8107046a006c2ce8b950f1630b2071c0cf0b3a169c00d80e31e6a43cc7f38473138a045417b8f3c81c7033c2ce85a70b46006c0a380e302a635342fb86a11aa62b7405d81ff1aa9054e067801b0b4616740a381bb01c502ee05d809e81c7006c2ce815306ca17dc2d385a30d42066c0718007155a32ac0ff8cac82a71e2c65241478f16051c0dd8d4d1fce11cc5a7807310d635420a3cca9033e32940d98152819f006c00a81a7172a34ac0d385a30b3a006c09581c1019e00d400d8b950bee16742d385a300361a840958015012a1d7c56a8d4519de07fc1458d4702f6051c0f240cf802a2e5406783351a85070600a85a30036069c2ce85a70d4200d484c81c1192e2a9464e8c9b033607fc64f41c18036069c00a85a3172a06d46a041a7802a006c0958f250ece069c6498d3b03773fdc04a84d0834f00542c88d3a82431bf411741159e6a07446df40b9873e08d200dc01b2032085c0fb822d024202e413c81a7045206ec1578114823b047417141158b3a09e40a6811502a2392c0a280311fad06ee00a8e2f006219a40bd41158b3a168c0a690f302a20f6c0a281e3031604520d3c21703ee08a40a68151029e05140d5817d131a393a090c01b042e08b408fd01904f207dc114811e8037006c05c859d1e82169c2d18f430242005479381a703823d141ef8fe721e60f6c2f181bb1b81070630d81ab1fda3efc85f860102fa09e40a886ed156605120d3c02d1a5d048600a80b900363c9c79985a31e860334697411f838211e205cc121203209e410b822d023e085c0fb82290b3a15bc0a68151028a05f40bc84790002128434280b88243168c08f801b0b4e1674090860719a904860d48ae3129a3fdc0a5817d045209e40a881451566048426086070c15048637681a9038a3f9c09081a6838b04847a741b78c0e36fa08fc11f036e085c80c827903ee08a401a8179038305f439d41b78036047c00a8d2b07ce27c46de411f803616742d3811f002a05cc10b901903ee08b414e822907f2093c15a8271119a0224221852f070610da08fc5a3002a047c0b98217055e246c52a82e282e73c942508dbc823f04ac00a80710216085c15790191236295413c812702c63f5c0a2410b8f2a34ac2c887a6820f0e7c1d0819e816f00b43074097805a009c60e4071805a009c613401b8b46169c2ce80970216006c0388107114e3fbc6ac80b719e5041e6b0811f129901c647681071bda43cc1ed872719ca0e547fb84c305163fcc733401b8b3a025c038810b0bee1a840b981b7114e006a0dbcd611f1e03347d4417391da041c0aa837321e505566b58fb1019a3e62085c015025605cc0aa89251a8e042c6ea41739ede229c69e41559ef2229c3af410784723f948508bad029e05cc19e800280e3167400a809702aa01c40e5810703d643cc1b283db01720e441ca8001072e130c1928443057a33f42f58cf280e300542ce809702aa01c40fa90f306ca10ec0e2814f046e08e41b94155882e053c11c8f791f02351c0d98f84816f02dc87940cf8ece) (ReplayFast.packedGroup 6 0x3bc6908187008e34641d58007004e03a4694872119d613ec84f80be80cb01942ce800a80cb03bc6908183008e34640748d290e4233ac6908065076e346a0a6c5a3001503be0238d190b46002c2cb858c808f056c0748d290b4a34942d08d210306119421e8a2d08e6011a073c5a70b46039a074c14f028e15540778d190b36154c2328fff0b42346c21e84ef0292123409480e91a4503be0a380ef0126346a077c14701de347c19b814c81df0de40a7815321e6051c1ed855f01dd054e0a380b9817234820a7c14f0b36053c0a6c14d0006051c2ce83bc829f051c68f814f02a334641b280e2829f051c0a680930aaa11947ff8d1b098613bc1288386829b051c04980351a35051e00c804d001505067798ee10bd63bea09ccc85000e3bba097c0151bad047e1cc8002821705bc0de801681eb050400b40e789f2110430484af092e15e427140e39a4e030466940e194f2384205dc4a11b6d01c610284b280af31ec8798c7480833c842cc8f12802f010400b81130176015c0388009009a262c53c8d2f19da33544e98481088610e454084c3044601d202bc0410226005c02b80e301c21332071c4fb087e110422184730b2a4252070c02d006233b205dc0410226002400b805700e202ec0c28d37023e34ba05dc109030a29e467640718012262c085406589f603ac05f40578082044c026801700ae04bc79f8d2d1132019403940578a1e32240c08ae31a59005e020801901c2015c0898009002e098c132821b1646038c13c82eb07d201c405d82a901e6177416280e6817700645408443068e022e1cb809a80e31664616401780e202ec00c856f002d01c6045807080cb03ac01681a915c63fdc0be827900a627340368064811703ac004801901360e5c1a3844301162a0400681fd0a760c2a038c0090b860cdc2b780f500e2133207ac245185502ee05d84cc81c30104089812f01c2006426684cf005a02b404d8397212a110c54081fd0c52353a04dc0ad01d6026c53840e181ea1332056c0e1042202b4472412f8082143c089c0190015010600c800b008200540c28d2a82171ee461240418082005408581131a7a128466b4113825e029c2338cef0226165c69f41138032002c0268d490522057c0bc8c2702fa122c1e180590986044a097c019001601346a48d4103061c840538cee821700640c2800a82070efc2b94041802a00640058041030a34ea020c0190016061402040e18ad603ac2568127031a187a020c0e11a7a0064005804d1a922b5456c804081c300d400c800b01c204bc00c800b0b2e34fc071c15702723fa2070c019001601346a484591a86038400f8cee81c300641be800b009a35242b580eb095a03846a080e302fa0c2c006807711ca084409340e38032002c2cb8d3f02ae00d42e940e186fa03ac00585d1030603dc6a28a2d072e016404dc05503c20382020c0350f0a134c3dc843721ce144c23a809b008103860cb82b7058a07e2067c6e30326100a007c00f00a502ee01683c080e3009c0388c3305c2307204dc4d3006a11643c2899f080e0f8c87387a108fe1e1c08183b28037016c4ce40198136406410b81f705d6006c00c80c705520f5c0c780130289006604d9019042e07dc17582290036006415482c50e75006604d8019042e07dc13a901905d609e40538295024e058c0ba81448137026c00c80150256168c2ce80bb0f1e1e540678d2b172a06cc7928f2d014e17b470f8dbd0246066479740cf802a026c05d85a30256042a05dc0e3013716742d185a70136006400d80bb019e051c5ca80e11e7e22640394147828e34b2070cb951e6a2b8c1818234819f029c06780e119da34e45698acf1a6634c466a82910b9a43cc7f38235143211ec17240e1802a2b8c0be81150246038444c8f5720c63732070c0e11c5504561dc86cc8177026c2ce8019022a053405d8c88829b006400d80a70f1632446128899189902ee00384eb09ad026e00c801b0176168c2ce809b029a2e540a7823713aa43840f6827903fa028c140414f99ba02e466f414d829a08dc870894d1aad053666c81411bc5026e00d878b013608dc870894d186d028e4e688e501f2028a05dc0190036029c05d814d046e2754870894d0501053626f80b71fca3fdc7df8ce519c2041e2f681228177006c00c80a7013627543c58376805f00bc0ac405b8af6152422740198032016c10b80150176098469e40bb8032016c10b8015020e16740b485a704c202ea083c217002a07e4808891b0452091c13c814d02a205140be82d100e205e200cc05b0b4e00642ce8217003607e480885a304f208a47fb8d591ac60d944f0814f034a0d646ae81a1207a1ab200cc05b0032167410b85a704c2041c22582e104963372083cce3095635a202dc05b020e0054793801b1ee2050469e410780b6041c00d8f4b00320054697802d03522b8c0a5817b0b4616740be815104f20a447a183df1e82051471181b321e6088403a89cd1e8a0f6c27a8626820f016c00d8107046e15da083ccdb028237a202dc5a700b6041c00c8379002a05ca083c05b01c7006c00a80e31bae1cd46a440e38282438411b8cd680b7006c02d80e30b46041c08fc2e119a9041e0d48ae3029605f40a8814503fa0b846e686f11b89038e6e4862b1a6d033e7aa8d37113238a202dc019003623b402d844b1fe6))) (q (q (ReplayFast.packedGroup 6 0x3c3c1b2853f017638640388f1b1122320401980cd008a17b409180c11e3d022e01e85a91cf500f601e816700121684775403d80e23c6c0458167001200147758c810bda28ec1df803d0725022e04e8f1f008a00d478b8183025601c478d8a2f04f240b40d081331e420a44146802f0ada386476d808b1901027604e8f05018a01145c98032818b02742f48f04813b3c5c0c1809d1db61b2470c80c5008a024c790830702123202062cf17025600d40ae8a2f051a3c8204ec09d1c3202ee05380b380e6011204ecf17030604ac0188721145e3c8413c815d03ae1afc27c804480e301c40598f0480e72e54019407180e639ec0388eeb001229e40628e19013a02ec0848f04818b011401a80c521323c12062c8ad1b6d02760398e7b0f723202039c073013a011405980931e0902ce01987011b6d02762d48eeb025602741cf853e813b41fc019407180e205240224073806606bc0168f2102f609e414690191db501c62a985a100a212a47908f171902148c70c40638b423c0202dc183076101160648063008a3bc402d8ed11ce2169c77c859d1de636b410b90190b4607dc77a822905d601c477e82af0166083c0ed8efa80c7038c0b88ee080b70114778805b00c61e2c63b4063808a3bc40b88e7100c601cc019859d1de60d946d680c51df2030411a90f31fce3bec1cb815308e60bdc5388efd03220272062c1710189018e0228ef101ae3bcc0718ee102e643cc7f38473088200cc261828b00c5038e022815881af0114778859d1ce205c402dc05b1dc101160718ee1008a12ca043c2db0065011604380451da1032663b815f1dc2001c08f409d80e23bd2022c185008a05c41028fe31dc2260413c828b1dfa01cc04e8205025607a431b85d1030604ec53f89cd14d2000427b80d7056e05dc53888b90c4e0552022c18503d218dc2178e71008a3bf4870828d019208a4261868b0b463bd403a86c50642167435685a90a2205020c2cc7702ea39c40228efd0baa168c77a4175840a11a2022ce710b523b842ce8ef3066e112c1b28141008a0d640a98032810f021c0718ee082e700ac01941718012059a071c0e31b5905b6875803282b3016c7784087810e016e02d809d8b423bd2043c5a51df216a47388ef117362e642cd8ef31b5a274c24089f1092a10e4221850b088e1684204835f0a6e0d443cf87a11dea0e5c39c878d02b2060c862809d07e603ec04341599df216a402d86c51ce205a40028c7702b2026c1cb83fc82b31a84778868b02b105a6249803282cf262c019415980e6133c1488179086e060c2258e710b523b82071c033005a274c2258ef900060024062c5a71ce102ce10b82e280e301c4062805b1dc202cc55a859d1ce1031602d8ee10d8a10bc5cd8b9906ca0d841b18ef30166082432081fd04be16740198e71212a1b3c1d48ed103f207dc13c822914321ab429c879f0efa41043cc868d09b61cac6d640b380b63b8436280b3067216741fe8e7081671674738805b02e23b82038c05b1dc23bcc2bf805b1dc23bcc36286370c821a047f38efb08e610f4220845b0986129c1cd405b8b5201c40598efd1ce2016c2d28ef90d8a09141fe808b18ed016e25980b30c6e11942cd8fff087a17ec02d847306d501c60ac80b31dfa3b4403889808167057c0598dad00021a8421785a908ca3ffc0b68033087a038c26184ef01f6125c06280a48167000c05984ce82bf31dc08f800502b316a473840d988e619ec20240d381b218340694089843a02220a8c1511de105562c78ef682a70fc41f38ef682a30e7c780414f9dc60d9477f40e380723bc48618efc808f091c0c6403381c616940a88033008d03be0758a8111ca12ec238857909d20392071c0ef1a3100ce68d814f1a5200cc0718cea806700cc68e884319a5038e0198d1d09a6038c2cd86370b42348422f86c51432308c479827914fe2734376805b172e11da0a7c0e30b3618dc68d814f013e16842d481a11a4212c4005414f8066347468d8d23115a334a071c0331a3a349c23f8acb029e347c340866302a2346c66980e321761f3c456836906ce09f42248fce82a300cc68e84a119a5053e693859b1a3203c601985c71a3903be0198d1d19a6120407780331a3a334c25585991a3d03be53b8046817f00cc05cc1e9002d011e02380151a49011e6a2804719c6002c69280b18816005a023c0191a4900ce0328d270066002c0238d1919a612247f3859d1a3d00ce0748d2901623484019850519d500ce0538032816302c401980010b42346418985971a3d02c609585a1077a000a019c0331a3202fc0748d290162349468d803501de002c28e8d17145e2c4405c40ef806616a468c40bf8b42348205cc0e91a52019469380b11a4a1b140198d192166166c68f403381d234a403280b11a4a00cc67580bf01e202e205fcd1b0a9a308a05cc3371a3603ac07183651a3e165c690833302fa0ffc18540b1806633ac68d80650162277c2d387b3001615242318c2301d617f2058c5a51a3100ce0748d291a36136401980b10b3634647f085971a4102c6058806501d2347c2fd815080cb019468f80ef1a42011c68c80bf184602e40be8235073e346c08a81228173019468f80ef008e34640748d290172346c87983db146e1c8467540bf808e02fc68c4065808e34640328c23017f02fc2758d1a817f) (ReplayFast.packedGroup 6 0x82038c93d0986136421f8441133a011425782df0acd01b6033803d1dda085c0fb859d04523b9451084891b55019e0008e6f021e0034706805907ee3bba02cc0330126008202bc057007a0164018842880b31c7c7674057938e0a4477782790e3e3b3c31b8031030617440fc81fb042a099c0bb841708fa04841274055801a3832027c59700aa024c0a3804e80ab16840a3804f0e4e0f6c02a8ee313e236aa02ac147009e21dc2d080550f1631ea02ac871072e1c9c1ed90d500ad014e0068c72809f00342d185a1021e047a01fc59f007900865ca8044801b008402a8021001a29c4029807b0a4204a42a789cd09ea09e426181fd072e2d1c03b400d809e008453880670b0615ec2f8805303620efc00689cd007e0e9c235806d022d00fe010808a801b013c01085f10616004401f82930586089c235800d074d014e027803f0159013e0108a71072e013c27f8147008a130c062404f80b20084027805300420d3c53840598042015604588e4809f0084027805381160e9a027ca7f053e0a6407580d5004201ec5388011007e149c027822708d6167c09483cf0ab21c9a027c02114e2149c033821f08e215ec08b4021807e013c18b802114fe0a7c03a402180b205f4029854f139a09e4010807100ce00440be805900a6153c4e6827900aa0e5c02783170636065c1e58a810886002c4b290951eb2274c6e7405580a6153c4e6827900b203ac02a80f302fa07f44b28077808a07bc00b405381d60304029407196ce005a029c0590022013c18b831b032e014c14f89cd05f616844ec806d86320c5c0088067007e089c06340598022013c18b831b032e0c6401f80eb09160f0c86c84e909ea0154210800d02520e9c472846b2041013e01f80eb01a60b1415285e501d600fc0be80d304f20b1402782a480a7019c01f850100e9013e0a3802192ca0112008c067007e03ac2d4804f0022014c02a8191031e01d42908059079e13d42d382df018e02bc09e8021074d0166290857d07721402008c01100ee013c01f809d0a42109c80f401181d601dc01f804f0b4e16a403380ef044201d427a82df014a0bfc26185a300320164038831b03a60034008859d074e42c422184b901b2184c33d870300da0eb4219814e80ef29c4006814311c901b621b8f02809f03ac036804f00a901b6075806d0af21484072406d872e01dc0c585a7003200cc2d48067018e08741128a7f11c6130c04d8044809f01dc0c5803f00e203ac2d38019006616a4033804f001a21c41d38089008a01b423884b9044a02944e681610cf21014582407781d60c2c538807b0116059403b83a7044a01b4471901e80db15e428f80e48043013c0104067821201b422d8461007e03ac04a80bb00ce0154006807911ca04a416584f100e9019e03680bb08b6019c04a8085012a00fc06482c511e903260758a7f01a613c418b831b05d2065a042c45b007e03ac4e680d509e20ba404240bb812a01b422d8461007e022c03d88e5025213c4056ca7f058601d2033c019008a0254036845b08c200fc075809d09e204a403c80551172109405689cd0b92019a056c27908d902161628875054901ee185842714e101b61d3808b218600fc54082cb00ea13c426183a701d600340578055072e0ba402c831b032e0064062804480cf01541cb803302c2185423682bb08de3b6202cc2a501a500fe0f4803f015a042401f81e9015a01ec108805903d203ac86c83c307b60154538806d031a0a6c4e680f9002e00cc016806680f7016407588e501c60f0c05d405980f615ac02c407b807e07a405681e9002e03ac04289cd01da035413c829b09ea00cc06480ef0422049c03d817d0c3d0326075821b150203cc23582df00a9031e5408a9311c9021606380ef01d62c8c07980d1010a014a063c0db018e07f410d803d02660e9c22180c914e20e5c00590951212191a064c133074e08540638197010a03240f081df0a9e008625280208267031c10a80eb0116065c042831b1296034a079c00d11c9038e01f80d781720112056c0170089021653f817d04f200cc03dc02d02f1016601f80c701d6005402283bf00b100fe01f81f904f2239407580d6807f03ac1088215095a049c064831b00f60de4075803f0af6045c2bd858320f614c201fc0b906f200fc07580d5010a03ac06a8a7f01ca1e7405683c6810b0e5c1bc83c9078a1684094859b0ab2156c4db8033005a054c1c2403f86f201ec01f80eb010a153c4e6827901af003423640c58066026e0168386810b148428080d7210101ee01f808501d610fc25684f1022e022c29589cc807f085410880eb074e00fc22d84ad024e032403d82e9071613c406a407b842a0844075803f095a049c06483a708c211941bc83cf00f6108c099403f874e08541088379018e03ac079803f018a0a6c04d80ad024e038c03b83490267014c0ef802081e7085410880c701d6149c53880c9095a06340cb40e38436085410880eb08e212b42c58127079e032202cc0590192065a06bc1f314fe27342a78b96819303ac02a81e114e103160758a7f139a153c28080c18a3e14841d380bb801a015204ec00f00e9022e006830a801f03cc190831705a20884007814480e303ac0ea824904d6099c472403d80e23c140458eeb007a39ec2ce8f0f095636da038cdb701163bac01e8e7b0b3a)) (q (ReplayFast.packedGroup 6 0x1d600b8ed880df132c06e405d80a2017406e80090fee132c189804480bb1e2c028801906ca00cc0668089012600ac2a390f307b603041ca80ed1c2e130c05a4051808e014400c805d00de3c5450a80be80df014400c80471e1501760288019008e003c76b4051808e0374004805106ca076478a854700650146023898b1ac9011e02380f700e9011e03a806f0172027402280bd0916138404c8051014e02b486c85970246041c2c5841f0d3e0b3c023805c817b01d405c80c3008a168c08885a1017a153406940bd817a01d2061c07503d2168c0d680bd848a0442056c31906420aa452b406f815a01bc03a80b90b4202f406190d907b62c9477640c380ea168405c8c74817b1e04002814c80df1e2c08880bd00ea0d9405c806f016302c402240bd8b2e1e2c056807501723c4463d90d907b627ac6d840ad813a035c03a409d816201d204dc4cd01b9026603a80510196128c0fc4075801e01d400b85a31cd901d603a8095801e005a034c1571fd2052c119841700120d9420c8fe7017a04dc2de849b038601a203ac5970b4201d476a8ecf0012434c1cb80950012014c0b68e0a812b16847678051004609640c080450e4224a4705407580a2008c1468fe3007d01c600a803c80a3168c005804d00b1003e04a800f00a200640ca800a80a3003c04a80010135003e038800f00a201d42e885a1021e0264071828d07d2067a04cc5a11cde165c1898e7480eb0de403a8c5d1cee1754072407581c6016c14683e90a3a00f43d984fb0d92312a028c5a300a2003c03885a901c60a3403a80270f163f34773407581c60a340568c7e80a3168c038800f012a01440738023051a02742d380a70b3a00f40f88075130209dc7f390f3046a080c000800708e611ec04c84071162312c147882501850276007809521c208ec64185d51e3101d663d88911c25014603880e3001e0a342d480751dcd003e03880950126008c028800f020e027424f90e0801f01c40498023012a034400585a3051a00cc2d3803d0e52003c08c81e9001a0aac78a89150d8a032447f409d80e2024c011809501a2002c2d1828d006616742d3803d001a041c870809d0476130c7888393072e08d2068c033098e00340288093004607a424387291dd2041c1888eec80e302540598071022608dc333804d21c23e8409884c4816f0024005409581aa03a404a85a119c237c40768da10aba36d204ac0e90b4a03440f485a9016e025427389811bc502de07485a9066e12a4081800b016e03646c086e9187503a6074801901d5039e09f80e681db00646da40e981d203ae1aa816681d3002c0a380971bae03d466b40d58bee035407480d5003216a41aa40e98002034406e8009000a03640228c3b00a20d52072c04501c7024c01140d581aa036e00c816681ab17dc06e8a79012e03544c580d119b212a46674097899a025c00680b681ab262c66b40d181a2006401a830f01a2006419640d181a2143c00540d1806a035406880d9809a06f409740d59b2636ac2d2803d040a26045ca80e9004502c65ca80be80e303dc2d380d500e200d42d2800b098a002402b80ab009a06f4006811a8157005c76740718b4a169c06a8045002e01c411b90e101b202ac0588eac81b33a4c0268f6480e301142d38d99012a166403840d58b4e169401c800b01aa005c53c800901ee3b3a06ac33f0015034e05c8e6e81a300546cb4069847201a2064c95d0c4a1102063c0fb07ce071a062ca5f006503060068c7e8177003461d40a5801a0492051cc7b001a384a02ac05518e9027650c8db3127a3852040c057000501ee7088041801a31e2011c029004602ca014c07b1dde3c2401180450052003405d4029990a00a4051402380463c240158c850102030477740238066008c0208eee804700ac6428023021900ae019802b1b7501ee784804180f636ea015c0a500563bbc03d81031e1100ae052802b020e3c24255848114ee0102015cf2313d60f6c51d8eef0bd23c2404e8a3700563872052c0331e3a0fc46dd89f11e1202940198f1d1b760fc44f88f090e4a11cc22084fb1c3a00ac04ec4cd1cfe027405d800d014503060038003004600ca05dc0bb1c39028e19b80a2817723246dd409d9e12029c78483371c3a00c404e80a38272000a04ec0a31dbe169c04e40a381463c7480c80af84f202b639480328147169c083809d06963b7a04ec03d013a3c8c05180a580a23bba051c0f11b7608ec82c825703da09e470e81fd014502762ce8f1300a23bbc04e8a1500c902760838f1c8137230400b409581121042045c019064d022600c8044810b00d4022407b80f63214240842f13e20f6c21c8a3b001a1a2a03dc5a91cfe0dd4250804480f3003470a4077802e36a2038cde302163762033c00d18e9015e006810e804b39bc033802500ae36aa012cecf021e31d47378181004a2cba02bc48100ae104c773406d80ae3b9a033c0450066237c6d540118022169c03340118022019e036810e8023019c7068217002231d403581f880cf019c771803d00e203f47774071842e07e413c8075007a019c109821703ee07e414e8ee30b3a3b9411482e312363bb42418daa80db39bc02b805480cf019c036901904f201c403aca5b18e901c680c901105d6085c1078071055e0b8a038d01904f236ac77780330e523ba40388e0d014e) (q (ReplayFast.packedGroup 6 0xd42258ff314ee135470a81cd0ef1003e0098019008a000400c8033019a003a009c001003200a40008019006600b40098c7900363b4c1099019042e09e414e811d02f1006e0008019002631e46d780330082384412b830108a2169c78384c300c223ba009c00701b50026005801b0012022400080190026007c00e800100323b4c14684430d423844155841d0b3a168c2d381fd1e0200f4047808d0d8a18f407f8105142d007e00984430d42085c49a801f03f207dc1638206803f000410b80190082168c0fc806b1e01004e0008019002600763c580408027000435080191c221c840be801d1da6085c0a285a303f207dc78082eb05120aa463c801307ad007600080190e4205f42d3803d134a0684148841d0b3a168c0fe8f01028a17543628c790d5a04540b186ed1386162200dc01b0016274c045401b8016006422580708013000400c810100120104017800f8b463c02004c00102020de400c8e11003a168c0a84005805604ac0f4801f00120114002800f004200e2007c00f02560014040400f80120212002c009008a00d42d080030012011400f800f0256001463e800d007600e2004c01b0046002424584c3003e3fcc01f401b804600242d0803703d204ac00d40098012003c011803100f1002600480028047003c122819e8013007c095800503d20024026801a803f000409580231dc602dc0078f01003e01142cb83131dfd008e000800f00c5007e000800f1e02007c2d08ee2803f000401a8337004a008c2c3807b0002010c00f8f02804b1334000800f1dce04ac0f48ee3009e0094706400f8256003c2e88053008e015c013400f800201440c19001001e011401a84b112ca09e42d2803d00aa150c0fd80050452012c63c8c3b014227c44e9884305ba15141ee84470892145202ac00f00a2060c022896504f200d4800812b03f6003401c8001006e012c01983e7018e08c46d7400f801e169401e400f8306003c02a87b9187602ec1df80911b02130c39084370046110c22284f30b5501560c189f113a6120424a83db087228ec261838f072e17842ef863f08d204d42d9859b18f5003e0008051001e017463c400f8002060c2e8812b077e00347088031001e05dc011864503ce1622029c02b025602dc0b4404780da3832015c02b00a2011c01940278006009c0334047825600b4266833f01023832015c02b008a011c2508da880a300ac0238045009b06e401986e7094230ea023c0011da6011c01b804d0b423c0438f807a809b000401b812b1dc602dc02080e0808f00043dc8c78805700ac0008ed306f204ac023804d03ba00e2026c001006e0102023c03500021d9463c402b80561ee4019803507ce000c1bc812b05aa00e44f880ba805700ac705803b89aa0312015c7b900a50086450802480370004771802500a9003e01d80010e6239ca000c0950002003c0b38005003600cc01580471dce31f408180208003003c0b38005000200cc0158059004628bc148804d172a01142548103189501360b3801b001e04ac02b80110909006e0b8800f80160064007801b0152011200dc05b0015003e00d8019009a003c03b8ecf1dba12247f3859d1da9013600d8217203209e400c8033005a05e40be814504d2083200dc019003600ac02d8045020e029c028401b805600642d3803d009a4064808859d04f20bac03280450036017c034806f00461f2404f406f8032169c206803c80bf09e452d868f00cd006e00c802b0b4e00f402690190b3a40441758065008a006c08b8217041e00cc0168047098612dc01180cf0d8a1364034800d0ad642b41e98127121624e4410805f070901a601980cd1c19019613c802b008e04fc053812300460aa41fa832302d6286430984c321620e32026c00f0099016e00c8072809b00640158033009a3b3c08380cd008901460238c7d1dce224470a404d9d9e1e2c639402b809a00ac04a80b0809b0254023805b1e2a014401e80e3009a00ac0fb81fd03f609e410490b71431014602d80471e2a013401581f703fa169410c80511dd1016e026802b015e07ea028c62901b900ae01580510b3a0372028c00f012a3b64023806f1dad0136007809500a2011c76b8ed9009a03740c1824d05b60192028c0b9008e016c0288f15008e36cc0348e1507ca00ca034c4fb088211cc39280be80a3013406e805100d2060c05f802d165d01a6004801080b702e4028804d00d2016c7744069808a00d4026809a80a3166c015404d8b3a00ae034804d0056014401983f1035e011c392860308e601d484e8ee680eb186c2d48ee480d30134015805100b7037401981af008e0b6c184805b1dce01fc010404d80d2014400c80b9002e06ac06e814b00fa01347f18157131605fa034c06901ba0064038c5a7007901a6028802b00d200f42d280471dce01be0c1808680d301440158047002e06ac00a80690686175c0b78d3e80d301347c1855d1a91014602885a500e2014403485a901b901a6023805100d200540378075048a31fc03f80b280df1c7c0ba80c11c2d01a600a8f1480a300ac0288f7480bb0014013854280a32f347748019002e01a406e402b801e01bc02e80510f16005c786802b11860112015c093005600cc29680a280df1e2c02e800f002e31ea02ec05d00a21e2c0378c7f003203742638c3080df1a8c019801900dd) (ReplayFast.packedGroup 3 0x200140058003005a025c00a8cd68007001c0028001099a04b4001828d01060022005c007000a106c0004009800a01240a38004800f005c002c0050003056c00585a3000e002c00480890002006477184a11b550026003800b00323b9c00480ab00221312004c00106f2001c00580191dce002463a90ad168e06d41004009800200647718035001a383426a80de800f002c0048007001e0224250808a800f002c2d1800b0012003c00c8013001a029400d8c7d000e437c038401b801600240078035070a00642d381cf0079004e0058009001e0064038800b0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33957 : (runProg 6 (evenMask 217) (s33957,get4 s33957 0) p33957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 51] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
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
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h35 h50 h51 h53 h57 h67 h68 h74 h85 h99 h114
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u134 := (R Z3372 u194 194)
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
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s33957 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4768,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1312,Z5727,Z1312,Z1312⟩,⟨(R (R Z2028 u71 71) u99 99),Z6672,(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7406,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z497 74),Z5068,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1476,Z5934,Z1476,Z1476⟩,⟨(R u35 Z2204 35),(R Z6968 u83 83),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3054,Z7512,Z3054,Z3054⟩⟩,⟨⟨Z738,Z5267,Z738,Z738⟩,⟨(R u32 Z1630 32),(R Z6166 u71 71),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2342,(R (R Z7082 u71 71) u83 83),Z2342,Z2342⟩,⟨Z3255,(R Z7613 u83 83),Z3255,Z3255⟩⟩,⟨⟨(R u21 Z1101 21),Z5453,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1886,Z6376,Z1886,Z1886⟩,⟨(R u112 Z2476 112),(R (R Z7294 u75 75) u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3620,Z7761,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4874,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u74 Z1350 74),Z5764,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2065 112),(R Z6887 u71 71),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2864,Z7436,Z2864,Z2864⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5127,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1511,(R Z6050 u83 83),Z1511,Z1511⟩,⟨(R u48 Z2249 48),Z7000,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3105,Z7530,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5312,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1648 96),(R Z6282 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),(R (R Z7102 u71 71) u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,(R Z7631 u83 83),Z3335,Z3335⟩⟩,⟨⟨Z1148,Z5496,Z1148,Z1148⟩,⟨Z1931,(R Z6427 u83 83),Z1931,Z1931⟩,⟨(R u114 (R u113 Z2554 113) 114),(R Z7316 u75 75),(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,⟨Z3759,Z7816,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z262,Z4927,Z262,Z262⟩,⟨Z1383,Z5801,Z1383,Z1383⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6925 u75 75),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7463,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z638,Z5167,Z638,Z638⟩,⟨(R u32 Z1535 32),(R (R Z6108 u71 71) u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),Z7027,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7557,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u114 Z924 114),Z5387,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6312,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2408 48),(R Z7132 u71 71),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3451,Z7712,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z5550,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨Z1959,Z6540,Z1959,Z1959⟩,⟨(R u114 Z2667 114),(R Z7346 u75 75),(R u114 Z2667 114),(R u114 Z2667 114)⟩,Z3861⟩⟩,⟨⟨⟨Z310,Z5007,Z310,Z310⟩,⟨(R u32 Z1430 32),Z5850,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2169 74),Z6949,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3009,Z7479,Z3009,Z3009⟩⟩,⟨⟨Z680,Z5227,Z680,Z680⟩,⟨(R u32 Z1578 32),(R Z6139 u71 71),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2326,(R (R Z7064 u71 71) u75 75),Z2326,Z2326⟩,⟨Z3204,(R Z7589 u83 83),Z3204,Z3204⟩⟩,⟨⟨(R Z1015 u4 4),Z5420,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u35 Z1819 35),Z6340,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u48 Z2458 48),(R Z7156 u71 71),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3542,Z7745,Z3542,Z3542⟩⟩,⟨⟨(R u96 Z1241 96),Z5649,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u35 Z1984 35),Z6616,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7375 u75 75),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1325,Z5738,Z1325,Z1325⟩,⟨(R u48 Z2035 48),Z6686,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2822,Z7410,Z2822,Z2822⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5072,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1482,(R Z6029 u71 71),Z1482,Z1482⟩,⟨(R u35 Z2209 35),Z6984,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3073,Z7517,Z3073,Z3073⟩⟩,⟨⟨Z747,Z5280,Z747,Z747⟩,⟨(R u32 Z1634 32),(R (R Z6241 u75 75) u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2348,(R Z7088 u71 71),Z2348,Z2348⟩,⟨Z3262,(R Z7617 u83 83),Z3262,Z3262⟩⟩,⟨⟨Z1121,Z5464,Z1121,Z1121⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),Z6388,(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2480 112),(R Z7300 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3677,Z7797,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4903,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1360,Z5771,Z1360,Z1360⟩,⟨(R u112 Z2073 112),(R Z6893 u71 71),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2869,Z7441,Z2869,Z2869⟩⟩,⟨⟨(R Z590 u4 4),Z5139,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R Z1516 u85 85),Z6063,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2259 48),Z7012,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3121,Z7543,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5330,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z6293,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),(R (R Z7106 u71 71) u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3392,Z7691,Z3392,Z3392⟩⟩,⟨⟨(R u21 Z1160 21),Z5505,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1941,(R Z6433 u83 83),Z1941,Z1941⟩,⟨(R u114 (R u113 Z2558 113) 114),(R (R Z7321 u75 75) u83 83),(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,⟨Z3763,Z7825,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z272 u134 134),Z4955,(R Z272 u134 134),(R Z272 u134 134)⟩,⟨(R (R Z1407 u75 75) u83 83),Z5814,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2142,Z6932,Z2142,Z2142⟩,⟨Z2984,Z7467,Z2984,Z2984⟩⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z5184,(R (R Z644 u9 9) u141 141),(R (R Z644 u9 9) u141 141)⟩,⟨(R u96 Z1549 96),(R Z6115 u71 71),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2305,Z7031,Z2305,Z2305⟩,⟨Z3165,Z7561,Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5394,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1749,Z6321,Z1749,Z1749⟩,⟨(R u112 Z2428 112),(R Z7136 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3456,Z7716,Z3456,Z3456⟩⟩,⟨⟨(R u32 Z1210 32),Z5568,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1968,Z6550,Z1968,Z1968⟩,⟨Z2672,(R Z7350 u75 75),Z2672,Z2672⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u135 135),Z5056,(R (R Z323 u3 3) u135 135),(R (R Z323 u3 3) u135 135)⟩,⟨(R u96 Z1444 96),Z5862,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2177 74),Z6954,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7487,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z697 u10 10),Z5247,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1582 32),(R Z6144 u71 71),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2330,(R Z7068 u71 71),Z2330,Z2330⟩,⟨Z3208,(R Z7593 u83 83),Z3208,Z3208⟩⟩,⟨⟨(R u68 Z1035 68),Z5430,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u35 Z1826 35),(R Z6349 u83 83),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u48 Z2462 48),(R Z7160 u71 71),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3572,Z7749,Z3572,Z3572⟩⟩,⟨⟨Z1254,Z5661,Z1254,Z1254⟩,⟨Z1991,Z6629,Z1991,Z1991⟩,⟨Z2775,(R Z7382 u75 75),Z2775,Z2775⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),Z4779,(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,⟨(R u74 Z1336 74),Z5746,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2044 48),Z6698,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7416 u83 83),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5091,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u21 Z1486 21),(R Z6038 u75 75),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R Z2236 u99 99),Z6991,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3080,Z7521,Z3080,Z3080⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z5293,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u32 Z1639 32),(R Z6264 u75 75),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2352 48),(R Z7092 u71 71),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7621 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1140,Z5478,Z1140,Z1140⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6400,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u112 Z2484 112),(R Z7306 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3710,Z7802,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4913,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1370,Z5784,Z1370,Z1370⟩,⟨Z2084,(R Z6897 u71 71),Z2084,Z2084⟩,⟨Z2890,Z7447,Z2890,Z2890⟩⟩,⟨⟨Z618,Z5143,Z618,Z618⟩,⟨(R u32 Z1520 32),Z6074,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),Z7016,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7547,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z897,Z5368,Z897,Z897⟩,⟨(R u96 Z1656 96),(R Z6297 u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2390 112),(R Z7122 u71 71),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3397,Z7696,Z3397,Z3397⟩⟩,⟨⟨Z1166,Z5534,Z1166,Z1166⟩,⟨Z1948,Z6493,Z1948,Z1948⟩,⟨Z2646,(R (R Z7326 u75 75) u83 83),Z2646,Z2646⟩,⟨Z3828,Z7835,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z293,Z4965,Z293,Z293⟩,⟨(R (R Z1412 u75 75) u83 83),Z5832,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨(R Z2158 u10 10),Z6939,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2988,Z7471,Z2988,Z2988⟩⟩,⟨⟨Z660,Z5191,Z660,Z660⟩,⟨(R u96 Z1559 96),(R Z6126 u71 71),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,(R (R Z7054 u71 71) u75 75),Z2311,Z2311⟩,⟨Z3181,(R Z7580 u83 83),Z3181,Z3181⟩⟩,⟨⟨Z989,Z5410,Z989,Z989⟩,⟨(R (R Z1760 u66 66) u97 97),Z6325,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2432 112),(R Z7148 u71 71),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3463,Z7720,Z3463,Z3463⟩⟩,⟨⟨(R u32 Z1218 32),Z5585,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1972,Z6558,Z1972,Z1972⟩,⟨Z2734,(R Z7356 u75 75),Z2734,Z2734⟩,Z3877⟩⟩,⟨⟨⟨Z377,Z5060,Z377,Z377⟩,⟨(R u96 Z1451 96),Z5867,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z6958,Z2183,Z2183⟩,⟨Z3035,(R Z7493 u83 83),Z3035,Z3035⟩⟩,⟨⟨Z706,Z5259,Z706,Z706⟩,⟨(R u96 Z1602 96),(R Z6148 u71 71),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2334,(R Z7074 u71 71),Z2334,Z2334⟩,⟨Z3228,(R Z7605 u83 83),Z3228,Z3228⟩⟩,⟨⟨(R u21 Z1050 21),Z5434,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u68 Z1859 68),Z6362,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u48 Z2467 48),(R Z7164 u71 71),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3595,Z7753,Z3595,Z3595⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5692,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1996 35),Z6644,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u114 Z2779 114),(R Z7388 u75 75),(R u114 Z2779 114),(R u114 Z2779 114)⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4802,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1342,Z5751,Z1342,Z1342⟩,⟨(R u48 Z2050 48),Z6710,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2840,(R Z7420 u83 83),Z2840,Z2840⟩⟩,⟨⟨Z531,Z5104,Z531,Z531⟩,⟨Z1502,Z6044,Z1502,Z1502⟩,⟨Z2242,Z6996,Z2242,Z2242⟩,⟨Z3092,Z7526,Z3092,Z3092⟩⟩,⟨⟨Z777,Z5305,Z777,Z777⟩,⟨(R u96 Z1644 96),(R Z6274 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),(R (R Z7097 u71 71) u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7625 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1144 u85 85),Z5486,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1925,(R Z6417 u83 83),Z1925,Z1925⟩,⟨(R u114 (R u113 Z2550 113) 114),(R Z7312 u75 75),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,⟨Z3735,Z7806,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z256,Z4922,Z256,Z256⟩,⟨Z1375,Z5788,Z1375,Z1375⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6918 u75 75),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2958,Z7451,Z2958,Z2958⟩⟩,⟨⟨Z628,Z5147,Z628,Z628⟩,⟨(R u32 Z1531 32),Z6090,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),Z7021,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7551,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5375,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨Z1723,Z6308,Z1723,Z1723⟩,⟨(R u48 Z2404 48),(R Z7127 u71 71),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3434,Z7708,Z3434,Z3434⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5541,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1954,Z6524,Z1954,Z1954⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7330 u75 75) u83 83),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5001,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1420 32),Z5837,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2165,Z6943,Z2165,Z2165⟩,⟨(R Z2995 u121 121),Z7475,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5211,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1574 32),(R Z6131 u71 71),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,(R (R Z7060 u71 71) u75 75),Z2315,Z2315⟩,⟨Z3191,(R Z7584 u83 83),Z3191,Z3191⟩⟩,⟨⟨Z996,Z5415,Z996,Z996⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),Z6332,(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2436 112),(R Z7152 u71 71),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3510,Z7741,Z3510,Z3510⟩⟩,⟨⟨(R u96 Z1232 96),Z5621,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1976,Z6568,Z1976,Z1976⟩,⟨Z2754,(R Z7371 u75 75),Z2754,Z2754⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z392 68),Z5064,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1466,Z5872,Z1466,Z1466⟩,⟨(R u35 Z2197 35),(R Z6964 u83 83),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R Z3048 u121 121),(R Z7497 u83 83),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z724,Z5263,Z724,Z724⟩,⟨(R u96 Z1606 96),(R Z6156 u71 71),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2338,(R Z7078 u71 71),Z2338,Z2338⟩,⟨Z3236,(R Z7609 u83 83),Z3236,Z3236⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5438,(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨Z1871,Z6371,Z1871,Z1871⟩,⟨(R u112 Z2472 112),(R Z7168 u71 71),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3616,Z7757,Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5707,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R Z2024 u99 99),Z6660,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2795,Z7401,Z2795,Z2795⟩,Z4758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z4769,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨Z1314,Z5728,Z1314,Z1314⟩,⟨(R (R Z2029 u71 71) u99 99),Z6676,(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7407,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z498 74),Z5069,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u21 Z1477 21),Z5942,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2205,(R Z6969 u83 83),Z2205,Z2205⟩,⟨Z3055,Z7514,Z3055,Z3055⟩⟩,⟨⟨Z739,Z5272,Z739,Z739⟩,⟨(R u32 Z1631 32),(R Z6234 u75 75),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2343,(R Z7084 u71 71),Z2343,Z2343⟩,⟨Z3258,(R Z7614 u83 83),Z3258,Z3258⟩⟩,⟨⟨(R u21 Z1102 21),Z5455,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6380,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2477 112),(R Z7296 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3656,Z7762,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u74 Z1352 74),Z5765,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2067 112),(R (R Z6888 u71 71) u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2865,Z7437,Z2865,Z2865⟩⟩,⟨⟨Z565,Z5133,Z565,Z565⟩,⟨(R Z1513 u85 85),Z6058,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2253 48),Z7009,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3108,Z7539,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5314,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1649 96),(R Z6284 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),(R (R Z7103 u71 71) u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3336,(R Z7632 u83 83),Z3336,Z3336⟩⟩,⟨⟨(R u21 Z1149 21),Z5497,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1932,(R Z6428 u83 83),Z1932,Z1932⟩,⟨(R u114 (R u113 Z2555 113) 114),(R Z7317 u75 75),(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,⟨Z3760,Z7818,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z263,Z4932,Z263,Z263⟩,⟨Z1385,Z5811,Z1385,Z1385⟩,⟨Z2136,(R Z6926 u75 75),Z2136,Z2136⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7464,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z639 u9 9) u141 141),Z5173,(R (R Z639 u9 9) u141 141),(R (R Z639 u9 9) u141 141)⟩,⟨(R u96 Z1546 96),(R Z6110 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,Z7028,Z2295,Z2295⟩,⟨Z3158,Z7558,Z3158,Z3158⟩⟩,⟨⟨(R u114 Z927 114),Z5388,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R (R (R Z1735 u33 33) u50 50) u162 162),Z6317,(R (R (R Z1735 u33 33) u50 50) u162 162),(R (R (R Z1735 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2409 48),(R Z7133 u71 71),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3452,Z7713,Z3452,Z3452⟩⟩,⟨⟨(R u32 Z1203 32),Z5555,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1960,Z6542,Z1960,Z1960⟩,⟨(R u114 Z2668 114),(R Z7347 u75 75),(R u114 Z2668 114),(R u114 Z2668 114)⟩,Z3862⟩⟩,⟨⟨⟨Z320,Z5028,Z320,Z320⟩,⟨(R u32 Z1431 32),Z5857,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2170,Z6951,Z2170,Z2170⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7482,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z692 u10 10),Z5230,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1579 32),(R Z6140 u71 71),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2327,(R (R Z7065 u71 71) u75 75),Z2327,Z2327⟩,⟨Z3205,(R Z7590 u83 83),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z1027 68),Z5423,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u35 Z1820 35),Z6344,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u48 Z2459 48),(R Z7157 u71 71),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3563,Z7746,Z3563,Z3563⟩⟩,⟨⟨(R u96 Z1242 96),Z5651,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u35 Z1988 35),Z6620,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R u114 Z2771 114),(R Z7376 u75 75),(R u114 Z2771 114),(R u114 Z2771 114)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z4774,(R (R Z61 u4 4) u10 10),(R (R Z61 u4 4) u10 10)⟩,⟨(R Z1330 u10 10),Z5743,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2038 48),Z6688,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2823,(R Z7412 u83 83),Z2823,Z2823⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5077,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u21 Z1483 21),(R Z6030 u71 71),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2212,Z6985,Z2212,Z2212⟩,⟨Z3075,Z7518,Z3075,Z3075⟩⟩,⟨⟨Z748,Z5283,Z748,Z748⟩,⟨(R u32 Z1636 32),(R (R Z6243 u75 75) u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2349 48),(R Z7089 u71 71),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,(R Z7618 u83 83),Z3264,Z3264⟩⟩,⟨⟨Z1133,Z5467,Z1133,Z1133⟩,⟨Z1899,Z6392,Z1899,Z1899⟩,⟨(R u112 Z2481 112),(R Z7301 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3679,Z7798,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4904,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1362,Z5772,Z1362,Z1362⟩,⟨(R u112 Z2074 112),(R Z6894 u71 71),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2872,Z7442,Z2872,Z2872⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5140,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R Z1517 u85 85),Z6064,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2260 48),Z7013,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7544,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z883,Z5336,Z883,Z883⟩,⟨(R u96 Z1653 96),Z6294,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2387 112),(R Z7118 u71 71),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3393,Z7692,Z3393,Z3393⟩⟩,⟨⟨(R u21 Z1161 21),Z5506,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1943,(R Z6437 u83 83),Z1943,Z1943⟩,⟨(R u114 Z2574 114),(R (R Z7322 u75 75) u83 83),(R u114 Z2574 114),(R u114 Z2574 114)⟩,⟨Z3764,Z7826,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z287,Z4959,Z287,Z287⟩,⟨(R Z1409 u75 75),Z5815,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2144,(R Z6933 u83 83),Z2144,Z2144⟩,⟨Z2985,Z7468,Z2985,Z2985⟩⟩,⟨⟨Z647,Z5185,Z647,Z647⟩,⟨(R u96 Z1556 96),(R (R Z6117 u71 71) u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2306,Z7032,Z2306,Z2306⟩,⟨Z3175,Z7563,Z3175,Z3175⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5401,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u114 Z1750 114),Z6322,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u112 Z2429 112),(R Z7145 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3458,Z7717,Z3458,Z3458⟩⟩,⟨⟨(R u32 Z1212 32),Z5581,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1969,Z6552,Z1969,Z1969⟩,⟨Z2673,(R Z7351 u75 75),Z2673,Z2673⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u135 135),Z5057,(R (R Z326 u3 3) u135 135),(R (R Z326 u3 3) u135 135)⟩,⟨(R u96 Z1445 96),Z5864,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2178 74),Z6955,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7488,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 Z702 74),Z5253,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1599 96),(R Z6145 u71 71),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2331,(R (R Z7069 u71 71) u83 83),Z2331,Z2331⟩,⟨Z3210,(R Z7594 u83 83),Z3210,Z3210⟩⟩,⟨⟨(R Z1037 u83 83),Z5431,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R Z1844 u4 4),(R Z6351 u83 83),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2463 48),(R Z7161 u71 71),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3589,Z7750,Z3589,Z3589⟩⟩,⟨⟨Z1255,Z5671,Z1255,Z1255⟩,⟨Z1992,Z6632,Z1992,Z1992⟩,⟨Z2776,(R Z7383 u75 75),Z2776,Z2776⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),Z4780,(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,⟨Z1338,Z5748,Z1338,Z1338⟩,⟨(R u48 Z2045 48),Z6700,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7417 u83 83),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z518,Z5093,Z518,Z518⟩,⟨Z1489,(R Z6040 u75 75),Z1489,Z1489⟩,⟨(R (R Z2237 u75 75) u99 99),Z6993,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨Z3081,Z7523,Z3081,Z3081⟩⟩,⟨⟨(R Z773 u75 75),Z5298,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1640 32),(R Z6268 u75 75),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2359 48),(R Z7093 u71 71),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7622 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1141,Z5479,Z1141,Z1141⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6405 u83 83),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u112 Z2485 112),(R (R Z7307 u75 75) u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3719,Z7803,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4915,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1371,Z5785,Z1371,Z1371⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6898 u71 71),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2891,Z7448,Z2891,Z2891⟩⟩,⟨⟨Z620,Z5144,Z620,Z620⟩,⟨(R u32 Z1521 32),Z6076,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),Z7017,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3134,Z7548,Z3134,Z3134⟩⟩,⟨⟨Z900,Z5371,Z900,Z900⟩,⟨(R u96 Z1657 96),(R Z6298 u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2401,(R Z7123 u71 71),Z2401,Z2401⟩,⟨Z3399,Z7705,Z3399,Z3399⟩⟩,⟨⟨Z1167,Z5537,Z1167,Z1167⟩,⟨Z1950,Z6494,Z1950,Z1950⟩,⟨Z2647,(R (R Z7327 u75 75) u83 83),Z2647,Z2647⟩,⟨Z3829,Z7836,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4969,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1414 32),Z5833,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2159 u10 10),Z6940,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u114 Z2989 114),Z7472,(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5197,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),(R Z6127 u71 71),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2312,(R (R (R Z7055 u71 71) u75 75) u83 83),Z2312,Z2312⟩,⟨Z3182,(R Z7581 u83 83),Z3182,Z3182⟩⟩,⟨⟨Z990,Z5411,Z990,Z990⟩,⟨(R u35 Z1770 35),Z6326,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2433 112),(R Z7149 u71 71),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3464,Z7726,Z3464,Z3464⟩⟩,⟨⟨(R u32 Z1219 32),Z5586,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1973,Z6560,Z1973,Z1973⟩,⟨Z2748,(R Z7357 u75 75),Z2748,Z2748⟩,Z3878⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5061,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1452 96),Z5869,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,(R Z6960 u83 83),Z2189,Z2189⟩,⟨Z3044,(R Z7494 u83 83),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z714 74),Z5260,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1603 96),(R Z6149 u71 71),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2335,(R Z7075 u71 71),Z2335,Z2335⟩,⟨Z3233,(R Z7606 u83 83),Z3233,Z3233⟩⟩,⟨⟨(R u21 Z1056 21),Z5435,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u68 Z1860 68),Z6364,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u48 Z2468 48),(R Z7165 u71 71),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3596,Z7754,Z3596,Z3596⟩⟩,⟨⟨Z1281,Z5697,Z1281,Z1281⟩,⟨Z2001,Z6648,Z2001,Z2001⟩,⟨Z2780,(R Z7396 u75 75),Z2780,Z2780⟩,Z4750⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4819,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u74 Z1343 74),Z5757,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2058 112),Z6712,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2841,(R Z7421 u83 83),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5110,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1504,Z6045,Z1504,Z1504⟩,⟨(R u48 Z2243 48),Z6997,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3101,Z7527,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5306,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1645 96),(R Z6276 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),(R (R Z7099 u71 71) u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7627 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1145 u85 85),Z5487,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1927,(R Z6419 u83 83),Z1927,Z1927⟩,⟨(R u114 (R u113 Z2551 113) 114),(R Z7313 u75 75),(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,⟨Z3739,Z7807,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z258,Z4923,Z258,Z258⟩,⟨Z1376,Z5792,Z1376,Z1376⟩,⟨Z2110,(R (R Z6919 u75 75) u83 83),Z2110,Z2110⟩,⟨Z2959,Z7452,Z2959,Z2959⟩⟩,⟨⟨Z632,Z5152,Z632,Z632⟩,⟨(R u32 Z1532 32),Z6092,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),Z7022,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7552,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5376,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨Z1725,Z6309,Z1725,Z1725⟩,⟨(R u48 Z2405 48),(R Z7129 u71 71),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3436,Z7709,Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z5543,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨Z1955,Z6528,Z1955,Z1955⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7331 u75 75) u83 83),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z3858⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5002,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1424 32),Z5847,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2166 74),Z6945,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2999,Z7476,Z2999,Z2999⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5213,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),(R Z6132 u71 71),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2317,(R (R Z7061 u71 71) u75 75),Z2317,Z2317⟩,⟨Z3193,(R Z7585 u83 83),Z3193,Z3193⟩⟩,⟨⟨Z998,Z5416,Z998,Z998⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),Z6333,(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2437 112),(R Z7153 u71 71),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3512,Z7742,Z3512,Z3512⟩⟩,⟨⟨(R u96 Z1235 96),Z5622,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1977,Z6605,Z1977,Z1977⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7372 u75 75),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z3882⟩⟩,⟨⟨⟨Z395,Z5065,Z395,Z395⟩,⟨(R u21 Z1471 21),Z5879,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u35 Z2198 35),(R Z6965 u83 83),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7498 u83 83),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z735,Z5264,Z735,Z735⟩,⟨(R u96 Z1608 96),(R Z6158 u71 71),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2339,(R Z7079 u71 71),Z2339,Z2339⟩,⟨Z3248,(R Z7610 u83 83),Z3248,Z3248⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5439,(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨Z1873,Z6372,Z1873,Z1873⟩,⟨(R u112 Z2473 112),(R Z7170 u71 71),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3617,Z7758,Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5712,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R (R Z2025 u71 71) u99 99),Z6664,(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2796,Z7403,Z2796,Z2796⟩,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z4770,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1316,Z5731,Z1316,Z1316⟩,⟨Z2030,Z6680,Z2030,Z2030⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7408,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z501 74),Z5070,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u21 Z1480 21),Z5943,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u35 Z2206 35),(R Z6970 u83 83),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3056,Z7515,Z3056,Z3056⟩⟩,⟨⟨Z740,Z5273,Z740,Z740⟩,⟨(R u32 Z1632 32),(R Z6236 u75 75),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2344,(R Z7085 u71 71),Z2344,Z2344⟩,⟨Z3260,(R Z7615 u83 83),Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1104 21),Z5459,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z6382,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2478 112),(R Z7297 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3658,Z7764,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4900,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u74 Z1353 74),Z5767,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2070 112),(R Z6890 u71 71),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2866,Z7438,Z2866,Z2866⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z5137,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R Z1514 u85 85),Z6061,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2254 48),Z7010,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3109,Z7540,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5323,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1650 96),(R Z6288 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),(R (R Z7104 u71 71) u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,Z7689,Z3337,Z3337⟩⟩,⟨⟨(R u21 Z1151 21),Z5501,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1934,(R Z6429 u83 83),Z1934,Z1934⟩,⟨(R u114 (R u113 Z2556 113) 114),(R Z7318 u75 75),(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,⟨Z3761,Z7820,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z266,Z4933,Z266,Z266⟩,⟨Z1390,Z5812,Z1390,Z1390⟩,⟨Z2138,(R Z6927 u75 75),Z2138,Z2138⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7465,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z640 u9 9) u141 141),Z5178,(R (R Z640 u9 9) u141 141),(R (R Z640 u9 9) u141 141)⟩,⟨(R u96 Z1547 96),(R Z6113 u71 71),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2300,Z7029,Z2300,Z2300⟩,⟨Z3163,Z7559,Z3163,Z3163⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5389,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1736 u33 33) u50 50) u162 162),Z6319,(R (R (R Z1736 u33 33) u50 50) u162 162),(R (R (R Z1736 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2410 48),(R Z7134 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3454,Z7714,Z3454,Z3454⟩⟩,⟨⟨(R u32 Z1206 32),Z5564,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1963,Z6544,Z1963,Z1963⟩,⟨(R u114 Z2669 114),(R Z7348 u75 75),(R u114 Z2669 114),(R u114 Z2669 114)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u135 135),Z5053,(R (R Z321 u3 3) u135 135),(R (R Z321 u3 3) u135 135)⟩,⟨(R u32 Z1432 32),Z5859,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2171 74),Z6952,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7483,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z694 u10 10),Z5236,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1580 32),(R Z6141 u71 71),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2328,(R (R Z7066 u71 71) u75 75),Z2328,Z2328⟩,⟨Z3206,(R Z7591 u83 83),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z1029 68),Z5427,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u35 Z1821 35),Z6346,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u48 Z2460 48),(R Z7158 u71 71),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3564,Z7747,Z3564,Z3564⟩⟩,⟨⟨(R u96 Z1244 96),Z5654,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u35 Z1989 35),Z6625,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R u114 Z2773 114),(R Z7379 u75 75),(R u114 Z2773 114),(R u114 Z2773 114)⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),Z4775,(R u68 (R u67 Z172 67) 68),(R u68 (R u67 Z172 67) 68)⟩,⟨(R Z1333 u10 10),Z5744,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2039 48),Z6692,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2833,(R Z7413 u83 83),Z2833,Z2833⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5083,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u21 Z1484 21),(R Z6031 u71 71),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2218,Z6986,Z2218,Z2218⟩,⟨Z3077,Z7519,Z3077,Z3077⟩⟩,⟨⟨Z749,Z5284,Z749,Z749⟩,⟨(R u32 Z1637 32),(R Z6250 u75 75),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2350 48),(R Z7090 u71 71),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7619 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1137,Z5473,Z1137,Z1137⟩,⟨(R (R Z1918 u97 97) u117 117),Z6396,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u112 Z2482 112),(R Z7304 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3684,Z7800,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4910,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1364,Z5775,Z1364,Z1364⟩,⟨(R u112 Z2076 112),(R Z6895 u71 71),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2873,Z7445,Z2873,Z2873⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z5141,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R Z1518 u85 85),Z6069,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2261 48),Z7014,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7545,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z894,Z5337,Z894,Z894⟩,⟨(R u96 Z1654 96),Z6295,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),(R Z7120 u71 71),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3394,Z7693,Z3394,Z3394⟩⟩,⟨⟨(R u21 Z1162 21),Z5507,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1945,(R Z6440 u83 83),Z1945,Z1945⟩,⟨Z2628,(R (R Z7324 u75 75) u83 83),Z2628,Z2628⟩,⟨Z3826,Z7833,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z288,Z4960,Z288,Z288⟩,⟨(R (R Z1410 u75 75) u83 83),Z5816,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨Z2150,Z6935,Z2150,Z2150⟩,⟨(R u114 Z2986 114),Z7469,(R u114 Z2986 114),(R u114 Z2986 114)⟩⟩,⟨⟨Z648,Z5186,Z648,Z648⟩,⟨(R u96 Z1557 96),(R (R Z6120 u71 71) u83 83),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2308,Z7035,Z2308,Z2308⟩,⟨Z3176,Z7566,Z3176,Z3176⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5404,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u114 Z1752 114),Z6323,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u112 Z2430 112),(R Z7146 u71 71),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3460,Z7718,Z3460,Z3460⟩⟩,⟨⟨(R u32 Z1215 32),Z5582,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1970,Z6553,Z1970,Z1970⟩,⟨Z2674,(R Z7352 u75 75),Z2674,Z2674⟩,Z3875⟩⟩,⟨⟨⟨Z353,Z5058,Z353,Z353⟩,⟨(R u96 Z1446 96),Z5865,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2180 74),Z6956,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3031,(R Z7490 u83 83),Z3031,Z3031⟩⟩,⟨⟨(R u74 Z703 74),Z5257,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1600 96),(R Z6146 u71 71),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2332,(R Z7071 u71 71),Z2332,Z2332⟩,⟨Z3211,(R Z7595 u83 83),Z3211,Z3211⟩⟩,⟨⟨(R u21 Z1044 21),Z5432,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1856,Z6357,Z1856,Z1856⟩,⟨(R u48 Z2464 48),(R Z7162 u71 71),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3591,Z7751,Z3591,Z3591⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5679,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1993,Z6636,Z1993,Z1993⟩,⟨(R u114 Z2777 114),(R Z7386 u75 75),(R u114 Z2777 114),(R u114 Z2777 114)⟩,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z176 67) 68),Z4782,(R u68 (R u67 Z176 67) 68),(R u68 (R u67 Z176 67) 68)⟩,⟨(R u74 Z1339 74),Z5749,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2047 48),Z6704,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2838 u115 115),(R Z7418 u83 83),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z519,Z5097,Z519,Z519⟩,⟨Z1498,Z6041,Z1498,Z1498⟩,⟨(R Z2238 u75 75),Z6994,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3086,Z7524,Z3086,Z3086⟩⟩,⟨⟨(R Z774 u71 71),Z5303,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u32 Z1642 32),(R Z6270 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),(R Z7094 u71 71),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7623 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1142 u85 85),Z5480,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6409 u83 83),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u112 Z2487 112),(R Z7309 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3724,Z7804,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4916,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1373,Z5786,Z1373,Z1373⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6899 u71 71),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2892,Z7449,Z2892,Z2892⟩⟩,⟨⟨Z621,Z5145,Z621,Z621⟩,⟨(R u32 Z1522 32),Z6080,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z7018,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3141,Z7549,Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5372,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1658 96),Z6305,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),(R Z7124 u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3432,Z7706,Z3432,Z3432⟩⟩,⟨⟨Z1173,Z5538,Z1173,Z1173⟩,⟨Z1951,Z6510,Z1951,Z1951⟩,⟨Z2648,(R (R Z7328 u75 75) u83 83),Z2648,Z2648⟩,⟨Z3830,Z7843,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4971,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1418 32),Z5834,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2162 u10 10),Z6941,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u114 Z2990 114),Z7473,(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5203,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1561 96),(R Z6129 u71 71),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2313,(R (R Z7057 u71 71) u75 75),Z2313,Z2313⟩,⟨Z3184,(R Z7582 u83 83),Z3184,Z3184⟩⟩,⟨⟨Z991,Z5413,Z991,Z991⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),Z6328,(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2434 112),(R Z7150 u71 71),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3465,Z7731,Z3465,Z3465⟩⟩,⟨⟨(R u32 Z1221 32),Z5597,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1974,Z6564,Z1974,Z1974⟩,⟨Z2749,(R Z7360 u75 75),Z2749,Z2749⟩,Z3879⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5062,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1457 96),Z5870,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u35 Z2191 35),(R Z6961 u83 83),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7495 u83 83),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u74 Z715 74),Z5261,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1604 96),(R Z6150 u71 71),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2336,(R Z7076 u71 71),Z2336,Z2336⟩,⟨Z3234,(R Z7607 u83 83),Z3234,Z3234⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5436,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u68 Z1863 68),Z6369,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u48 Z2469 48),(R Z7166 u71 71),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3614,Z7755,Z3614,Z3614⟩⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z5704,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2006,Z6652,Z2006,Z2006⟩,⟨(R Z2784 u117 117),(R Z7398 u83 83),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4848,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u74 Z1347 74),Z5759,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2061 112),(R (R Z6885 u71 71) u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2861,(R Z7422 u83 83),Z2861,Z2861⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5116,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1505,Z6046,Z1505,Z1505⟩,⟨(R u48 Z2247 48),Z6998,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3103,Z7528,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5309,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1646 96),(R Z6278 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),(R (R Z7100 u71 71) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,(R Z7629 u83 83),Z3331,Z3331⟩⟩,⟨⟨(R Z1146 u85 85),Z5492,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1929,(R Z6424 u83 83),Z1929,Z1929⟩,⟨(R u114 (R u113 Z2552 113) 114),(R Z7314 u75 75),(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,⟨Z3741,Z7809,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z259,Z4924,Z259,Z259⟩,⟨Z1378,Z5794,Z1378,Z1378⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6922 u75 75),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2962,Z7461,Z2962,Z2962⟩⟩,⟨⟨Z633,Z5160,Z633,Z633⟩,⟨(R u32 Z1533 32),Z6098,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),Z7024,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3155 u117 117),Z7554,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z920,Z5381,Z920,Z920⟩,⟨Z1727,Z6310,Z1727,Z1727⟩,⟨(R u48 Z2406 48),(R Z7130 u71 71),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3437,Z7710,Z3437,Z3437⟩⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5547,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z1956,Z6532,Z1956,Z1956⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7343 u75 75),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z3859⟩⟩,⟨⟨⟨Z308,Z5004,Z308,Z308⟩,⟨(R u32 Z1425 32),Z5848,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,(R Z6946 u83 83),Z2167,Z2167⟩,⟨Z3005,Z7477,Z3005,Z3005⟩⟩,⟨⟨Z671,Z5217,Z671,Z671⟩,⟨(R u32 Z1576 32),(R Z6137 u71 71),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2318,(R (R Z7062 u71 71) u75 75),Z2318,Z2318⟩,⟨Z3194,(R Z7586 u83 83),Z3194,Z3194⟩⟩,⟨⟨Z1002,Z5417,Z1002,Z1002⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z6335,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u48 Z2456 48),(R Z7154 u71 71),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3533,Z7743,Z3533,Z3533⟩⟩,⟨⟨(R u96 Z1236 96),Z5624,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u35 Z1978 35),Z6608,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7373 u75 75),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z398 68),Z5066,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1472,(R Z5883 u71 71),Z1472,Z1472⟩,⟨Z2201,(R Z6966 u83 83),Z2201,Z2201⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7499 u83 83),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z736,Z5265,Z736,Z736⟩,⟨(R u32 Z1628 32),(R Z6160 u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2340,(R Z7080 u71 71),Z2340,Z2340⟩,⟨Z3252,(R Z7611 u83 83),Z3252,Z3252⟩⟩,⟨⟨Z1095,Z5440,Z1095,Z1095⟩,⟨Z1875,Z6373,Z1875,Z1875⟩,⟨(R u112 Z2474 112),(R Z7171 u71 71),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3618,Z7759,Z3618,Z3618⟩⟩,⟨⟨Z1307,Z5715,Z1307,Z1307⟩,⟨(R (R Z2026 u71 71) u99 99),Z6668,(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,⟨Z2797,Z7404,Z2797,Z2797⟩,Z4762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z4771,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1322,Z5733,Z1322,Z1322⟩,⟨(R u48 Z2032 48),Z6684,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2821,Z7409,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z504 74),Z5071,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u21 Z1481 21),Z5951,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u35 Z2207 35),Z6982,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3060,Z7516,Z3060,Z3060⟩⟩,⟨⟨Z741,Z5275,Z741,Z741⟩,⟨(R u32 Z1633 32),(R Z6238 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2345,(R Z7087 u71 71),Z2345,Z2345⟩,⟨Z3261,(R Z7616 u83 83),Z3261,Z3261⟩⟩,⟨⟨(R u21 Z1105 21),Z5460,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),Z6384,(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2479 112),(R Z7299 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3675,Z7765,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4902,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1355,Z5770,Z1355,Z1355⟩,⟨(R u112 Z2071 112),(R Z6891 u71 71),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2867,Z7439,Z2867,Z2867⟩⟩,⟨⟨(R Z588 u10 10),Z5138,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1515,Z6062,Z1515,Z1515⟩,⟨(R u48 Z2255 48),Z7011,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3115,Z7541,Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5324,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1651 96),(R Z6290 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),(R (R Z7105 u71 71) u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,Z7690,Z3339,Z3339⟩⟩,⟨⟨(R u21 Z1159 21),Z5503,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1936,(R Z6432 u83 83),Z1936,Z1936⟩,⟨(R u114 (R u113 Z2557 113) 114),(R Z7319 u75 75),(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3762,Z7822,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z267,Z4953,Z267,Z267⟩,⟨Z1399,Z5813,Z1399,Z1399⟩,⟨Z2139,(R Z6931 u75 75),Z2139,Z2139⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7466,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z5183,(R (R Z643 u9 9) u141 141),(R (R Z643 u9 9) u141 141)⟩,⟨(R u96 Z1548 96),(R Z6114 u71 71),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2304,Z7030,Z2304,Z2304⟩,⟨Z3164,Z7560,Z3164,Z3164⟩⟩,⟨⟨Z941,Z5393,Z941,Z941⟩,⟨(R (R (R Z1737 u33 33) u50 50) u162 162),Z6320,(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R (R Z1737 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2411 48),(R Z7135 u71 71),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3455,Z7715,Z3455,Z3455⟩⟩,⟨⟨(R u32 Z1209 32),Z5565,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1966,Z6548,Z1966,Z1966⟩,⟨Z2671,(R Z7349 u75 75),Z2671,Z2671⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u135 135),Z5055,(R (R Z322 u3 3) u135 135),(R (R Z322 u3 3) u135 135)⟩,⟨(R u96 Z1440 96),Z5861,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2172 74),Z6953,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3022 u57 57) u187 187),Z7486,(R (R Z3022 u57 57) u187 187),(R (R Z3022 u57 57) u187 187)⟩⟩,⟨⟨Z695,Z5242,Z695,Z695⟩,⟨(R u32 Z1581 32),(R Z6143 u71 71),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2329,(R (R Z7067 u71 71) u75 75),Z2329,Z2329⟩,⟨Z3207,(R Z7592 u83 83),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z1034 68),Z5429,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u35 Z1824 35),Z6348,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u48 Z2461 48),(R Z7159 u71 71),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3566,Z7748,Z3566,Z3566⟩⟩,⟨⟨(R u96 Z1247 96),Z5658,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u35 Z1990 35),Z6628,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2774,(R Z7381 u75 75),Z2774,Z2774⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),Z4777,(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,⟨Z1335,Z5745,Z1335,Z1335⟩,⟨(R u48 Z2041 48),Z6696,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7415 u83 83),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5089,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1485,(R Z6032 u71 71),Z1485,Z1485⟩,⟨Z2227,Z6987,Z2227,Z2227⟩,⟨Z3078,Z7520,Z3078,Z3078⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5287,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u32 Z1638 32),(R Z6254 u75 75),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2351 48),(R Z7091 u71 71),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7620 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1138,Z5475,Z1138,Z1138⟩,⟨(R (R Z1919 u69 69) u97 97),Z6398,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2483 112),(R Z7305 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3708,Z7801,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4911,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1369,Z5776,Z1369,Z1369⟩,⟨Z2083,(R Z6896 u71 71),Z2083,Z2083⟩,⟨Z2876,Z7446,Z2876,Z2876⟩⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z5142,(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,⟨Z1519,Z6070,Z1519,Z1519⟩,⟨(R u112 Z2269 112),Z7015,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7546,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z895,Z5362,Z895,Z895⟩,⟨(R u96 Z1655 96),Z6296,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),(R Z7121 u71 71),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3395,Z7695,Z3395,Z3395⟩⟩,⟨⟨(R u21 Z1164 21),Z5508,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1946,(R Z6444 u83 83),Z1946,Z1946⟩,⟨Z2645,(R (R Z7325 u75 75) u83 83),Z2645,Z2645⟩,⟨Z3827,Z7834,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z289,Z4961,Z289,Z289⟩,⟨(R (R Z1411 u75 75) u83 83),Z5819,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2153,Z6936,Z2153,Z2153⟩,⟨(R u114 Z2987 114),Z7470,(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨Z654,Z5189,Z654,Z654⟩,⟨(R u96 Z1558 96),(R Z6125 u71 71),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2310,(R (R Z7053 u71 71) u75 75),Z2310,Z2310⟩,⟨Z3180,(R Z7578 u83 83),Z3180,Z3180⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5405,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u114 Z1755 114),Z6324,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u112 Z2431 112),(R Z7147 u71 71),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3462,Z7719,Z3462,Z3462⟩⟩,⟨⟨(R u32 Z1216 32),Z5583,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1971,Z6556,Z1971,Z1971⟩,⟨(R Z2679 u115 115),(R Z7354 u75 75),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3876⟩⟩,⟨⟨⟨(R Z375 u4 4),Z5059,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u96 Z1450 96),Z5866,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2182 74),Z6957,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3032,(R Z7491 u83 83),Z3032,Z3032⟩⟩,⟨⟨(R u74 Z704 74),Z5258,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1601 96),(R Z6147 u71 71),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2333,(R Z7072 u71 71),Z2333,Z2333⟩,⟨Z3222,(R Z7596 u83 83),Z3222,Z3222⟩⟩,⟨⟨(R u21 Z1045 21),Z5433,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u68 Z1857 68),Z6359,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u48 Z2466 48),(R Z7163 u71 71),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3593,Z7752,Z3593,Z3593⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5686,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u35 Z1995 35),Z6640,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R u114 Z2778 114),(R Z7387 u75 75),(R u114 Z2778 114),(R u114 Z2778 114)⟩,Z4743⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),Z4800,(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,⟨(R u74 Z1341 74),Z5750,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2048 48),Z6708,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7419 u83 83),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z522,Z5100,Z522,Z522⟩,⟨Z1499,Z6042,Z1499,Z1499⟩,⟨(R (R Z2240 u75 75) u99 99),Z6995,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨Z3087,Z7525,Z3087,Z3087⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5304,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u96 Z1643 96),(R Z6272 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),(R (R Z7096 u71 71) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7624 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1143 u85 85),Z5484,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1924,(R Z6412 u83 83),Z1924,Z1924⟩,⟨(R u114 (R u113 Z2549 113) 114),(R Z7310 u75 75),(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,⟨Z3733,Z7805,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z247,Z4921,Z247,Z247⟩,⟨Z1374,Z5787,Z1374,Z1374⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6900 u71 71),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2946,Z7450,Z2946,Z2946⟩⟩,⟨⟨Z622,Z5146,Z622,Z622⟩,⟨(R u32 Z1523 32),Z6084,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),Z7019,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3147,Z7550,Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5374,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨Z1712,Z6307,Z1712,Z1712⟩,⟨(R u48 Z2403 48),(R Z7125 u71 71),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3433,Z7707,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z5540,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨Z1953,Z6516,Z1953,Z1953⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7329 u75 75) u83 83),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3831,Z7847,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4973,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),Z5836,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2164,Z6942,Z2164,Z2164⟩,⟨Z2991,Z7474,Z2991,Z2991⟩⟩,⟨⟨(R Z668 u69 69),Z5209,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1573 32),(R Z6130 u71 71),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2314,(R (R Z7058 u71 71) u75 75),Z2314,Z2314⟩,⟨Z3189,(R Z7583 u83 83),Z3189,Z3189⟩⟩,⟨⟨Z993,Z5414,Z993,Z993⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z6330,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u112 Z2435 112),(R Z7151 u71 71),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,Z7732,Z3467,Z3467⟩⟩,⟨⟨(R u96 Z1229 96),Z5603,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1975,Z6566,Z1975,Z1975⟩,⟨Z2750,(R Z7361 u75 75),Z2750,Z2750⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z391 68),Z5063,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1458 96),Z5871,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2192,(R Z6963 u83 83),Z2192,Z2192⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7496 u83 83),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z721,Z5262,Z721,Z721⟩,⟨(R u96 Z1605 96),(R Z6151 u71 71),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2337,(R Z7077 u71 71),Z2337,Z2337⟩,⟨Z3235,(R Z7608 u83 83),Z3235,Z3235⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5437,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1865 u99 99),Z6370,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u48 Z2471 48),(R Z7167 u71 71),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3615,Z7756,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5706,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2017,Z6656,Z2017,Z2017⟩,⟨Z2787,Z7400,Z2787,Z2787⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4854,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u74 Z1349 74),Z5760,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2064 112),(R Z6886 u71 71),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2862,Z7434,Z2862,Z2862⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5122,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1508,Z6048,Z1508,Z1508⟩,⟨(R u48 Z2248 48),Z6999,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3104,Z7529,Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5311,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1647 96),(R Z6281 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),(R (R Z7101 u71 71) u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,(R Z7630 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z1147,Z5495,Z1147,Z1147⟩,⟨Z1930,(R Z6425 u83 83),Z1930,Z1930⟩,⟨(R u114 (R u113 Z2553 113) 114),(R Z7315 u75 75),(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,⟨Z3758,Z7811,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z261,Z4926,Z261,Z261⟩,⟨Z1380,Z5798,Z1380,Z1380⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z6924 u75 75),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2965,Z7462,Z2965,Z2965⟩⟩,⟨⟨Z634,Z5164,Z634,Z634⟩,⟨(R u32 Z1534 32),(R (R Z6106 u71 71) u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),Z7026,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7555,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u114 Z922 114),Z5386,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1730,Z6311,Z1730,Z1730⟩,⟨(R u48 Z2407 48),(R Z7131 u71 71),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3439,Z7711,Z3439,Z3439⟩⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z5548,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨Z1957,Z6538,Z1957,Z1957⟩,⟨(R u114 Z2665 114),(R Z7345 u75 75),(R u114 Z2665 114),(R u114 Z2665 114)⟩,Z3860⟩⟩,⟨⟨⟨Z309,Z5006,Z309,Z309⟩,⟨(R u32 Z1426 32),Z5849,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2168,Z6948,Z2168,Z2168⟩,⟨Z3006,Z7478,Z3006,Z3006⟩⟩,⟨⟨Z679,Z5224,Z679,Z679⟩,⟨(R u32 Z1577 32),(R Z6138 u71 71),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2319,(R (R Z7063 u71 71) u75 75),Z2319,Z2319⟩,⟨Z3203,(R Z7587 u83 83),Z3203,Z3203⟩⟩,⟨⟨(R Z1014 u4 4),Z5418,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1818,Z6336,Z1818,Z1818⟩,⟨(R u48 Z2457 48),(R Z7155 u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3536,Z7744,Z3536,Z3536⟩⟩,⟨⟨(R u96 Z1238 96),Z5628,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1980,Z6612,Z1980,Z1980⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7374 u75 75),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z3884⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5067,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u21 Z1475 21),Z5930,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u35 Z2203 35),(R Z6967 u83 83),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3052,(R Z7500 u83 83),Z3052,Z3052⟩⟩,⟨⟨Z737,Z5266,Z737,Z737⟩,⟨(R u32 Z1629 32),(R Z6162 u71 71),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2341,(R Z7081 u71 71),Z2341,Z2341⟩,⟨Z3254,(R Z7612 u83 83),Z3254,Z3254⟩⟩,⟨⟨(R u21 Z1099 21),Z5442,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1880,Z6374,Z1880,Z1880⟩,⟨(R u112 Z2475 112),(R Z7293 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3619,Z7760,Z3619,Z3619⟩⟩,⟨⟨Z1311,Z5720,Z1311,Z1311⟩,⟨(R Z2027 u71 71),Z6670,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2807,Z7405,Z2807,Z2807⟩,Z4763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33957 ok33957)
