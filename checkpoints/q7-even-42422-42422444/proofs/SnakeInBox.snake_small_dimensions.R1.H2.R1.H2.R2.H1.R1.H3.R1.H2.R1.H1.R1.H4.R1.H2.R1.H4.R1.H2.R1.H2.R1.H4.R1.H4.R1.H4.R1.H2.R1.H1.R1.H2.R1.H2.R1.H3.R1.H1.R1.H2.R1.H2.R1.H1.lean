import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36503 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3490121) (lf 2113542) (lf 2113542)) (node (lf 1026915284316102788) (lf 7822338307344378200092) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5302181895) (lf 91268122722342) (lf 5302181895) (lf 5302181895)) (node (lf 1941733) (lf 135247849472020) (lf 1941733) (lf 1941733))) (node (node (lf 1207006483456327693) (lf 3375485) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879702671) (lf 7379508369780556333096) (lf 11879702671) (lf 11879702671)) (node (lf 13893197967) (lf 7231817306008113594376) (lf 13893197967) (lf 13893197967)) (node (lf 16175177905) (lf 8707601877799440515098) (lf 16175177905) (lf 16175177905))) (node (node (lf 1243022086335823893) (lf 6862891436130552741904) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 135802505322647) (lf 9372081032898448162936) (lf 135802505322647) (lf 135802505322647)) (node (lf 999917878962176150) (lf 8707610877302113878028) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8389500989) (lf 9076707901557701165092) (lf 8389500989) (lf 8389500989))) (node (node (lf 8043492070650799079562) (lf 7379517368183718068248) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341791) (lf 1062927586042937358) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 909805195020877838) (lf 8389369933) (lf 8389369933)) (node (lf 3424537) (lf 945866977925742662) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3342675) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174565) (lf 7527046288075924013086) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 129753177489458) (lf 1663051) (lf 1663051)) (node (lf 16712081609) (lf 6051225692985136201750) (lf 16712081609) (lf 16712081609))) (node (node (lf 7527046286980976582794) (lf 954870333587488792) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 7822239241346715402292) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 7748380183268449107976) (lf 14027432081) (lf 14027432081)) (node (lf 8121147447) (lf 1107970178647736346) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256777044238889312262) (lf 8043564121643404345360) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416639145) (lf 747686057956655112) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 9224317869750525509644) (lf 14564384921) (lf 14564384921)) (node (lf 17114783935) (lf 7453367402570055188518) (lf 17114783935) (lf 17114783935))) (node (node (lf 990895282853224602) (lf 8043744270026546003992) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9371806279240076607646) (lf 115459526115348) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087631) (lf 9076707889463073259534) (lf 6376087631) (lf 6376087631)) (lf 3440927))) (node (node (node (lf 40133852274697) (lf 3178861) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342749833) (lf 9150395795362336374814) (lf 11342749833) (lf 11342749833)) (node (lf 59928551710733) (lf 141303082745926) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639371844329504812) (lf 747680004871340054) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 113811198828687) (lf 878301994975412276) (lf 113811198828687) (lf 113811198828687)) (node (lf 168228903354419) (lf 9298122882434240004148) (lf 168228903354419) (lf 168228903354419)) (node (lf 8043744303020015894674) (lf 8707773004689676255240) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2039929) (lf 9224281848650087874586) (lf 2039929) (lf 2039929))) (node (node (lf 31337759301641) (lf 9371846788543219826704) (lf 31337759301641) (lf 31337759301641)) (node (lf 67624193450011) (lf 725164211797442572) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626072694859) (lf 7231799294908138962958) (lf 67626072694859) (lf 67626072694859)) (node (lf 3285391) (lf 9224317884044176670758) (lf 3285391) (lf 3285391))) (node (node (lf 105014032031895) (lf 9371657643955939688476) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548449) (lf 738678859909857306) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 738675003700232212) (lf 14967038111) (lf 14967038111)) (lf 3506477))) (node (node (node (lf 900812294652559497) (lf 3342709) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686309) (lf 9297996769550045495326) (lf 11879686309) (lf 11879686309)) (node (lf 8707854109071898132676) (lf 639585917232857096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114734799) (lf 7748515298953851863062) (lf 17114734799) (lf 17114734799))) (node (node (lf 79724190736521) (lf 963886881576763476) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 8855419042361449857082) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 6125012663782550487052) (lf 1761367) (lf 1761367)) (node (lf 139105067229371) (lf 945846087204618276) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 50029859676187) (lf 7379409281792660979736) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107765) (lf 141296773791758) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 738668408912248846) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 1062960569982206002) (lf 3211535) (lf 3211535))) (node (node (lf 1319071) (lf 8043591149838238384156) (lf 1319071) (lf 1319071)) (node (lf 178126521434181) (lf 1157516374705487908) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105567) (lf 1062939679260966932) (lf 2105567) (lf 2105567)) (lf 3408193)))) (node (node (node (node (lf 1204363) (lf 3244363) (lf 1204363) (lf 1204363)) (node (lf 3691323431) (lf 8043708243428550230044) (lf 3691323431) (lf 3691323431)) (node (lf 44535120453701) (lf 1157540564095877158) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 1062957271447273492) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049483) (lf 3473789) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745419407) (lf 9298113868637915480104) (lf 11745419407) (lf 11745419407)) (node (lf 5436465169) (lf 9076491713382424199176) (lf 5436465169) (lf 5436465169)) (node (lf 137455464243410) (lf 7231871359099246788634) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 1237015) (lf 7822122127965194256400) (lf 1237015) (lf 1237015)) (node (lf 1107989974287310998) (lf 10805583892) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1777753) (lf 76970511974412) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910140) (lf 9224317882944665042980) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 8043618172539877081226) (lf 7527109335172172431384) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 88520752545812) (lf 8523341871) (lf 8523341871)) (node (lf 14832853197) (lf 882783596988366862) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 1062964968028782662) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 2617368583) (lf 2617368583)) (node (lf 10920724719606218129416) (lf 8043564129339985739806) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 181425459003467) (lf 141300398080068) (lf 181425459003467) (lf 181425459003467)) (node (lf 136355549839560) (lf 693636810684973078) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 17043571204103) (lf 954870333855924252) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879702701) (lf 8043618184630142189620) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 882780298319118344) (lf 1728595) (lf 1728595)) (node (lf 136905775538359) (lf 7748515301152875118618) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118209782161559) (lf 7822230214356251344912) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 88519813414920) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 78068681179150) (lf 16711885001) (lf 16711885001)) (node (lf 1056895) (lf 9224254833649393369126) (lf 1056895) (lf 1056895))) (node (node (lf 34636696870935) (lf 6420178592157042720796) (lf 34636696870935) (lf 34636696870935)) (node (lf 499769) (lf 137449758998548) (lf 499769) (lf 499769)) (node (lf 8523604055) (lf 9076861011850404134926) (lf 8523604055) (lf 8523604055)) (lf 3227941))) (node (node (node (lf 9740205143287027277830) (lf 3285391) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745468555) (lf 7896026205547059920926) (lf 11745468555) (lf 11745468555)) (node (lf 100344827939109294114897932) (lf 141304022384710) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091597) (lf 7748380190965030502422) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 927837191354318991) (lf 981891933230809140) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 33538661834789) (lf 8043618185729653817398) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 639588116256112652) (lf 1744981) (lf 1744981)) (node (lf 16712130777) (lf 9224480007033692536858) (lf 16712130777) (lf 16712130777))) (node (node (lf 84628054252200188107210772) (lf 8043708236831480463376) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845873339) (lf 1157516373094875148) (lf 16845873339) (lf 16845873339)) (node (lf 104576584825608357357895706) (lf 9076473702282449567758) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 107756837699634) (lf 3350935) (lf 3350935))) (node (node (lf 122606218043535) (lf 6862963500321660567580) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105529) (lf 882794047985975322) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 84667093172244) (lf 778333) (lf 778333)) (lf 3195187))) (node (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 11611185293) (lf 8043708244528061857822) (lf 11611185293) (lf 11611185293)) (node (lf 8707854107422429315212) (lf 9076437670186895654920) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17047617742) (lf 1062931982679851030) (lf 17047617742) (lf 17047617742))) (node (node (lf 7674566190327676371080) (lf 1135023667417153620) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638307680279) (lf 9298276008120105762874) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641470487) (lf 9076491715581447454732) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204578660539) (lf 7453367401470543560740) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1270064574955225115) (lf 9150296712871999160344) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685107381) (lf 747686058359308302) (lf 12685107381) (lf 12685107381)) (node (lf 8191345281055680184474) (lf 9076536752677232869390) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457297) (lf 1108000964973576242) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 7379535384781250838556) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 141298250596388) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105565) (lf 882796790993436692) (lf 2105565) (lf 2105565)) (lf 3522881)))) (node (node (node (node (lf 9463472261) (lf 3457357) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012546469894) (lf 9150566931048665137180) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12101460473106039078920) (lf 1157560355305472038) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 581671) (lf 129749620408340) (lf 581671) (lf 581671))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433743) (lf 9298077842039919706156) (lf 1433743) (lf 1433743)) (node (lf 7583965257) (lf 7453223270889304653832) (lf 7583965257) (lf 7583965257)) (node (lf 8389304373) (lf 8707610884998695272474) (lf 8389304373) (lf 8389304373))) (node (node (lf 30238247673863) (lf 6862900443329807499280) (lf 30238247673863) (lf 30238247673863)) (node (lf 1515577) (lf 137449759055994) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 7748515293456293724172) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 882796790993535014) (lf 2089087) (lf 2089087))) (node (node (lf 33537051025421) (lf 8043681219631762702360) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325087) (lf 141298250317844) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 9076680867865308987406) (lf 16980353237) (lf 16980353237)) (node (lf 3375389) (lf 1126029657402867782) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 97318121824393) (lf 6862999530218191224862) (lf 97318121824393) (lf 97318121824393)) (node (lf 981896882577490058) (lf 1157554859760517188) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136355549610152) (lf 6125057705276382412822) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 43433863553039) (lf 954870333990141982) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686313) (lf 7822347327737772490804) (lf 11879686313) (lf 11879686313)) (node (lf 185823505596499) (lf 1062924286098292744) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310421687) (lf 909811792090808346) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 819742003801809042) (lf 7379517363785671557136) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16711622809) (lf 1157540562082611208) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 945833992576466958) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 1107976775717666854) (lf 2105599) (lf 2105599))) (node (node (lf 52231030431771) (lf 7526983236581629083676) (lf 52231030431771) (lf 52231030431771)) (node (lf 96718788214909369626001440) (lf 88520752775190) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 82466727706644) (lf 8523603999) (lf 8523603999)) (lf 3211559))) (node (node (node (lf 92919001391241) (lf 3457393) (lf 92919001391241) (lf 92919001391241)) (node (lf 12483657866) (lf 7379535385880762466334) (lf 12483657866) (lf 12483657866)) (node (lf 121509793849541) (lf 1108000967859552338) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127590573) (lf 882787994900512790) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361898509) (lf 954870335600754742) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538661720085) (lf 8043681238323460374586) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704818709) (lf 747674506507747340) (lf 5704818709) (lf 5704818709)) (node (lf 69827377979483) (lf 7453232293481722200100) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 119307280507017) (lf 6198808653873847435288) (lf 119307280507017) (lf 119307280507017)) (node (lf 138001528610971) (lf 141296639983628) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139083) (lf 7231817309306648477710) (lf 138003542139083) (lf 138003542139083)) (node (lf 3547567) (lf 1107993268392067122) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627843104918) (lf 6862972507520915324956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445588753034933305504) (lf 141297579507738) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 1107970178647539732) (lf 761937) (lf 761937)) (lf 3326259))) (node (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 15906218125) (lf 8855419026968287068190) (lf 15906218125) (lf 15906218125)) (node (lf 43435743043599) (lf 74771488473096) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 9076743922658138800150) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 1144052856904466556) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 9372081008709192351820) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 7453223273088327909388) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663316666) (lf 9224254832549881741348) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 120407060603027) (lf 7527046284777389129752) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058221) (lf 88520216068110) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 747675608167006222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 945863679390826564) (lf 3227925) (lf 3227925))) (node (node (lf 160532187643941) (lf 7896044218846057807900) (lf 160532187643941) (lf 160532187643941)) (node (lf 8412634141899923931268) (lf 1107975676205760545) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1777825) (lf 1062940778772611092) (lf 1777825) (lf 1777825)) (lf 3227973)))) (node (node (node (node (lf 13221601413) (lf 3195219) (lf 13221601413) (lf 13221601413)) (node (lf 12215189671) (lf 6862945487022662680606) (lf 12215189671) (lf 12215189671)) (node (lf 119310502109321) (lf 10805100594) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175112361) (lf 1062960569982205972) (lf 16175112361) (lf 16175112361))) (node (node (lf 112711552966797) (lf 878288798419763216) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226767) (lf 8043618181331607306286) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 747672308289945608) (lf 14027448521) (lf 14027448521)) (node (lf 204517484953652) (lf 84667093368858) (lf 204517484953652) (lf 204517484953652))) (node (node (lf 47830836371463) (lf 9150296708473952649232) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825541145) (lf 141296371138568) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 1107962482066505740) (lf 8120901657) (lf 8120901657)) (node (lf 14093889002893308837950) (lf 1062940778772709414) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 103914386186381) (lf 8043699234030272217112) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325175) (lf 107762944606228) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 1062927584633339918) (lf 16980353181) (lf 16980353181)) (lf 3490077))) (node (node (node (lf 40133315338247) (lf 3490145) (lf 40133315338247) (lf 40133315338247)) (node (lf 11342766217) (lf 7822230222052832739358) (lf 11342766217) (lf 11342766217)) (node (lf 59928820162635) (lf 111061479538758) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722466349) (lf 7453223278585886048278) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961593097067841052678) (lf 981891932425502760) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16174686353) (lf 8855392017465150701620) (lf 16174686353) (lf 16174686353)) (node (lf 133604958691475) (lf 945830694041993224) (lf 133604958691475) (lf 133604958691475)) (node (lf 1144050661371822262) (lf 1125984577425817626) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 963870386419851410) (lf 8043618164838932889616) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 67624059232307) (lf 725157614727577612) (lf 67624059232307) (lf 67624059232307)) (node (lf 67626341195859) (lf 5682272792713718054926) (lf 67626341195859) (lf 67626341195859)) (node (lf 3162371) (lf 9076707902657212792870) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614550798358) (lf 8043492070646436053020) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564833) (lf 945844442500841494) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 945838390622994452) (lf 17114587355) (lf 17114587355)) (lf 3506473))) (node (node (node (lf 756688309946753156) (lf 3178869) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 59926403915789) (lf 7896044219945569435678) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849485) (lf 630578717978099720) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399366828) (lf 1062931982679687190) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 82209907356971112272592904) (lf 981894683016511560) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12617973941) (lf 7896134307331279798330) (lf 12617973941) (lf 12617973941)) (node (lf 120960776315090) (lf 6051207673089068548108) (lf 120960776315090) (lf 120960776315090)) (node (lf 1702428837122097210) (lf 9224119724561060380708) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 972878685320454294) (lf 7895909108658213191704) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124077) (lf 1062938032141598732) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 9076491716680959082510) (lf 138003676356811) (lf 138003676356811)) (node (lf 3244301) (lf 129749620408370) (lf 3244301) (lf 3244301))) (node (node (lf 270367) (lf 7379508363183486566428) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 1062938033081122842) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 882795691481792532) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506491))) (node (node (node (lf 24740957921293) (lf 3244411) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 9150666011339979096094) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300559) (lf 675614715594063880) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188794928) (lf 7231862351899992031258) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 29139004497941) (lf 7526956208386795044880) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 9298276025712291807322) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 7231871351402665394188) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389615725) (lf 1107975676206039076) (lf 8389615725) (lf 8389615725))) (node (node (lf 102815008776331) (lf 7379508360984463310872) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091053) (lf 909805198712061966) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 9076545759876487626766) (lf 8389369947) (lf 8389369947)) (node (lf 3211543) (lf 8707773037675025088580) (lf 3211543) (lf 3211543))) (node (node (lf 99517145063557) (lf 9297996768450533867548) (lf 99517145063557) (lf 99517145063557)) (node (lf 5839069255) (lf 882796797234806822) (lf 5839069255) (lf 5839069255)) (node (lf 1990885) (lf 4698030100) (lf 1990885) (lf 1990885)) (lf 3211591))))) (node (node (node (node (node (lf 1138821) (lf 3539273) (lf 1138821) (lf 1138821)) (node (lf 1026919682362613892) (lf 8043699236229295472668) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5839052807) (lf 141298384814118) (lf 5839052807) (lf 5839052807)) (node (lf 1876165) (lf 137447141163028) (lf 1876165) (lf 1876165))) (node (node (lf 1207006484530069517) (lf 3391869) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1450159) (lf 7379517376979811090472) (lf 1450159) (lf 1450159)) (node (lf 14966972559) (lf 693629114103578632) (lf 14966972559) (lf 14966972559)) (node (lf 16846348531) (lf 9076536759274302636058) (lf 16846348531) (lf 16846348531))) (node (node (lf 1243039678521868309) (lf 7379400270195359711248) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 135801968320663) (lf 88519813898248) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 9076545758776975998988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672121417788) (lf 9224281854147646013476) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618172539944263826) (lf 7527091320773662916632) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8523341883) (lf 1157554856136638478) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 945833992576712718) (lf 6241755165) (lf 6241755165)) (node (lf 3473689) (lf 1062960569982206022) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 8043555122140730982430) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 135250735710258) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081577) (lf 6125012669280108625942) (lf 16712081577) (lf 16712081577))) (node (node (lf 7527046286980775231620) (lf 981891931351760920) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288670225) (lf 7896026217641687826484) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 8707610875103090622472) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 1125984577425653786) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10256777044239291965446) (lf 7379508356586416799760) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416639129) (lf 1157516372826439688) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 675618010907705358) (lf 14564368585) (lf 14564368585)) (node (lf 140204310257855) (lf 7748515307749944885286) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8117414157133615939724) (lf 9372080980121890029592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516157) (lf 129753177489428) (lf 516157) (lf 516157)) (node (lf 8523604059) (lf 8707809036785230168078) (lf 8523604059) (lf 8523604059)) (lf 3490079))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416524425) (lf 9297969747952281223198) (lf 12416524425) (lf 12416524425)) (node (lf 59928820162629) (lf 135250735710278) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639378441399271468) (lf 7231871356900223533078) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 783713206245908618) (lf 900827139937992756) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 168229171789875) (lf 9298140896832749518900) (lf 168229171789875) (lf 168229171789875)) (node (lf 8929188018558074372242) (lf 5534662810227242549260) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147481) (lf 8707809043382299934746) (lf 8121147481) (lf 8121147481))) (node (node (lf 31337759285257) (lf 8043699229632225706000) (lf 31337759285257) (lf 31337759285257)) (node (lf 67623924949019) (lf 738678858970333196) (lf 67623924949019) (lf 67623924949019)) (node (lf 50033349713947) (lf 675618014128947214) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 9076861025044543668262) (lf 3293443) (lf 3293443))) (node (node (lf 105014032031887) (lf 6862945485923151052828) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105533) (lf 747686059164614682) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 747682203089190932) (lf 17114587343) (lf 17114587343)) (lf 3522861))) (node (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 11879686285) (lf 9371783745845017919518) (lf 11879686285) (lf 11879686285)) (node (lf 8117504253868195217548) (lf 7231763262812585050120) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734767) (lf 8707745990788493377558) (lf 17114734767) (lf 17114734767))) (node (node (lf 97316510998665) (lf 981901280086278228) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772796967) (lf 9150566947541339553850) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 693631311784656908) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067032763) (lf 1062939679261081636) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 50031738724379) (lf 7526983234382605828120) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 725162012908371982) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 7453223274187839537166) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244303) (lf 1107996566926999602) (lf 3244303) (lf 3244303))) (node (node (lf 1319069) (lf 6863008536317934354460) (lf 1319069) (lf 1319069)) (node (lf 178126521466949) (lf 90170758414372) (lf 178126521466949) (lf 178126521466949)) (node (lf 1826977) (lf 1107975676205760532) (lf 1826977) (lf 1826977)) (lf 3440961)))) (node (node (node (node (lf 1597579) (lf 3260747) (lf 1597579) (lf 1597579)) (node (lf 2751782919) (lf 8043735265026314502172) (lf 2751782919) (lf 2751782919)) (node (lf 48933166964805) (lf 1062940782329954342) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 1107993268392067092) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433767) (lf 9372080988917983051816) (lf 1433767) (lf 1433767)) (node (lf 5436448841) (lf 6125057697579801018376) (lf 5436448841) (lf 5436448841)) (node (lf 8389599317) (lf 747682205236772890) (lf 8389599317) (lf 8389599317))) (node (node (lf 17044108140551) (lf 8043483056850111528976) (lf 17044108140551) (lf 17044108140551)) (node (lf 1107986675685179542) (lf 88520753422358) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973401685) (lf 945832893065084940) (lf 5973401685) (lf 5973401685)) (node (lf 1153060609606779068) (lf 9076861023945032040484) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1286173) (lf 8043618169236979400728) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 141297310679060) (lf 8523341855) (lf 8523341855)) (node (lf 16980353243) (lf 7453367389375915655182) (lf 16980353243) (lf 16980353243)) (node (lf 3277083) (lf 1108000964973576262) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 97318121824421) (lf 9150368773764572102686) (lf 97318121824421) (lf 97318121824421)) (node (lf 181425459019851) (lf 909834887673495620) (lf 181425459019851) (lf 181425459019851)) (node (lf 136355549839528) (lf 7453178242589612261398) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 43431850270727) (lf 981891931620196380) (lf 43431850270727) (lf 43431850270727)) (node (lf 11879702697) (lf 7822320306140008218676) (lf 11879702697) (lf 11879702697)) (node (lf 50033618231379) (lf 74771488718856) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672215) (lf 8707745992987516633114) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 100615985488019) (lf 7896017190651223769104) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622837) (lf 141296371548168) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 882783596853755918) (lf 14564270233) (lf 14564270233)) (node (lf 1056893) (lf 909818389160575014) (lf 1056893) (lf 1056893))) (node (node (lf 52228882915351) (lf 6641539521041959993372) (lf 52228882915351) (lf 52228882915351)) (node (lf 499761) (lf 725164212468531222) (lf 499761) (lf 499761)) (node (lf 6376054815) (lf 693636807732150292) (lf 6376054815) (lf 6376054815)) (lf 3260709))) (node (node (node (lf 9740205152083120300038) (lf 3375473) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12550774923) (lf 8043600158137004769310) (lf 12550774923) (lf 12550774923)) (node (lf 114912724082885) (lf 945866983227408458) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091565) (lf 8707610882799672016918) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927837191354310794) (lf 1080971125033140276) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 29140480991253) (lf 7896161326730020814902) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933445) (lf 639588117598289932) (lf 5704933445) (lf 5704933445)) (node (lf 16712130745) (lf 747687701452734500) (lf 16712130745) (lf 16712130745))) (node (node (lf 84628054252200188107210760) (lf 8043735258429244735504) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001394393243) (lf 88520081686540) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439179) (lf 6051225688587089690638) (lf 121510733439179) (lf 121510733439179)) (node (lf 3449251) (lf 909834881834975282) (lf 3449251) (lf 3449251))) (node (node (lf 122608365592719) (lf 8043555121041219354652) (lf 122608365592719) (lf 122608365592719)) (node (lf 1450145) (lf 84667093229594) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 909811792090447892) (lf 778329) (lf 778329)) (lf 3227955))) (node (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 15906218149) (lf 9150512888952648220702) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898083468) (lf 738665108095533064) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17047617710) (lf 1107967979624644630) (lf 17047617710) (lf 17047617710))) (node (node (lf 7674638256168252850316) (lf 1117012567442522202) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 9372081006510169096264) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 6125057699778824273932) (lf 65426781003847) (lf 65426781003847)) (node (lf 138005018534075) (lf 7748515306650433257508) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1270064576834273307) (lf 9297870665461944008728) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107373) (lf 1157516373229092878) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 9224110705267177717774) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490065) (lf 1126015363751493682) (lf 3490065) (lf 3490065))) (node (node (lf 29140078370853) (lf 7527109337371195686940) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 909817295487451172) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810593) (lf 91264163037204) (lf 1810593) (lf 1810593)) (lf 3547567)))) (node (node (node (node (lf 11074084997) (lf 3490125) (lf 11074084997) (lf 11074084997)) (node (lf 100617059377319) (lf 9298140883638609985564) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399365) (lf 1125991177113255974) (lf 14027399365) (lf 14027399365)) (node (lf 196820500791334) (lf 135247849635860) (lf 196820500791334) (lf 196820500791334))) (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015105872015) (lf 9372080991117006307372) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 7748371176069194350600) (lf 5436416017) (lf 5436416017)) (node (lf 204517485248596) (lf 9076545766473557393434) (lf 204517485248596) (lf 204517485248596))) (node (node (lf 47830433718279) (lf 7379409277394614468624) (lf 47830433718279) (lf 47830433718279)) (node (lf 3825655833) (lf 725156514947497992) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 909804095509413900) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893577470014) (lf 91264163135526) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 85837127663781805736280084) (lf 9298059816646293913624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325179) (lf 91270269943828) (lf 17114325179) (lf 17114325179)) (node (lf 14832803997) (lf 9224254820455253835790) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 1126035154961088582) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 11879653543) (lf 7379508364282998194206) (lf 11879653543) (lf 11879653543)) (node (lf 981897982089117834) (lf 1107993271278157892) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 738672805616582678) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794823) (lf 963877533244899358) (lf 43432789794823) (lf 43432789794823)) (node (lf 11879686289) (lf 9298086853637220974644) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 1125974681821003784) (lf 120410953392339) (lf 120410953392339)) (node (lf 135805995245751) (lf 945840589646643226) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963857191877664914) (lf 7379535378184181071888) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9150418326558640242840) (lf 1062938031873163272) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 51133398278171) (lf 1062927584632930318) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105597) (lf 1125991174495584294) (lf 2105597) (lf 2105597))) (node (node (lf 34636696838159) (lf 7600770212876601507868) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564861) (lf 882794047717539862) (lf 1564861) (lf 1564861)) (node (lf 105785658223678075989245982) (lf 882787994900283412) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309863))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (node (lf 12483674250) (lf 7527109338470707314718) (lf 12483674250) (lf 12483674250)) (node (lf 130305886871749) (lf 1126015366369067090) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 82468070113302) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361882121) (lf 963877534855512118) (lf 44531361882121) (lf 44531361882121)) (node (lf 3557072917) (lf 8043699252721969889338) (lf 3557072917) (lf 3557072917)) (node (lf 119311307530437) (lf 76969169551372) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827377979451) (lf 7748380198661611896868) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119309428007049) (lf 6862891440528599253016) (lf 119309428007049) (lf 119309428007049)) (node (lf 16845856923) (lf 909815644810723340) (lf 16845856923) (lf 16845856923)) (node (lf 121510733373595) (lf 693632412638461966) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 1126007667169984562) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104910) (lf 7379481341585722294300) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1614019) (lf 909815645750247450) (lf 1614019) (lf 1614019)) (node (lf 729169) (lf 1125984577425457172) (lf 729169) (lf 729169)) (lf 3359031))) (node (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577741) (lf 9150566932148176764958) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104534031) (lf 5682272789415183171592) (lf 52232104534031) (lf 52232104534031)) (node (lf 1657395039200706640) (lf 9224480004834669281302) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 14161207443) (lf 5756068777307456864272) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 9372081009808703979598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 7748371178268217606156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135045111048782010) (lf 909817289648947236) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 120409073885339) (lf 7379481339386699038744) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058205) (lf 141296774201358) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 7453232281387094294542) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 1062957271447289924) (lf 3277077) (lf 3277077))) (node (node (lf 160532187676709) (lf 8043618171436002656284) (lf 160532187676709) (lf 160532187676709)) (node (lf 8412670170696942895236) (lf 1107975679092113444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2105553) (lf 1107976775717404692) (lf 2105553) (lf 2105553)) (lf 3260741)))) (node (node (node (node (lf 13221798021) (lf 3227987) (lf 13221798021) (lf 13221798021)) (node (lf 12215238823) (lf 7379454321087469649950) (lf 12215238823) (lf 12215238823)) (node (lf 13490495625) (lf 17247551538) (lf 13490495625) (lf 13490495625)) (node (lf 16711983305) (lf 1107996566926999572) (lf 16711983305) (lf 16711983305))) (node (node (lf 6346382602072256233604) (lf 954870333050617872) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719377) (lf 9297996778346138517550) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 7231871349203642138632) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 909811792090644506) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 9297870661063897497616) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 725162012505718792) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 1125976880844423180) (lf 14564384981) (lf 14564384981)) (node (lf 17114816759) (lf 1107976775717503014) (lf 17114816759) (lf 17114816759))) (node (node (lf 121506572230797) (lf 9298077831044803428376) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 10805100564) (lf 12819226783) (lf 12819226783)) (node (lf 9298154428528259072156) (lf 1107963581578133518) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3522845))) (node (node (node (lf 22541666164743) (lf 3514795) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879653541) (lf 7896017198347805163550) (lf 11879653541) (lf 11879653541)) (node (lf 51132458688581) (lf 111059332055110) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 8707601875600417259542) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105863934074886) (lf 954870334929666092) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 8855234388183685070992) (lf 9150539922645040398388) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 133605361377491) (lf 1062924286098456584) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117028513516011702) (lf 7748542322750639390746) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1253401) (lf 7822320286348798918672) (lf 1253401) (lf 1253401)) (node (lf 67624059232283) (lf 88520081440780) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232909905947) (lf 6051207674188580175886) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 9224281855247157641254) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614550798350) (lf 8855148809891132719132) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 1062938032812687382) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 1062931982679457812) (lf 14967070879) (lf 14967070879)) (lf 3522857))) (node (node (node (lf 900803498022609028) (lf 3228021) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59927477723149) (lf 8043618172535514284062) (lf 59927477723149) (lf 59927477723149)) (node (lf 130305886871693) (lf 639585915219591176) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994217999302828) (lf 1107967979624480790) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 82209907429036952849072140) (lf 954875284275494988) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12349513892) (lf 8043708259921224646714) (lf 12349513892) (lf 12349513892)) (node (lf 118761551708356) (lf 6124994649384040972300) (lf 118761551708356) (lf 118761551708356)) (node (lf 1702429936633724986) (lf 882795691481907236) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 972878685320454280) (lf 8043483061248158040088) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124061) (lf 1107974028415385612) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 6125057700878335901710) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 135247849635890) (lf 3260685) (lf 3260685))) (node (node (lf 270365) (lf 7527082315773431414812) (lf 270365) (lf 270365)) (node (lf 46734412161093) (lf 1107974029354909722) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 90164651393044) (lf 1827037) (lf 1827037)) (lf 3522875))) (node (node (node (lf 42333143965709) (lf 3277179) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 9298239963929923944478) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 6051225685288554807304) (lf 14027448463) (lf 14027448463)) (node (lf 1974509) (lf 738675005982015514) (lf 1974509) (lf 1974509))) (node (node (lf 46731190542357) (lf 7822104113566684741648) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 9372081016405773746266) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 747674508655378444) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615709) (lf 1125990074983956516) (lf 8389615709) (lf 8389615709))) (node (node (lf 120409073901723) (lf 7600869289869380583448) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091037) (lf 945844441963970574) (lf 16980091037) (lf 16980091037)) (node (lf 6241869853) (lf 9224119712466432475150) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 8707809066472044118084) (lf 3277079) (lf 3277079))) (node (node (lf 99517413499013) (lf 9371783744745506291740) (lf 99517413499013) (lf 99517413499013)) (node (lf 47833655336967) (lf 1157532867514368038) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876163) (lf 111055640870932) (lf 1876163) (lf 1876163)) (lf 3342663))))) (node (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049348) (lf 9298077833243826683932) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12027664488512367419398) (lf 909818394999078950) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1876133) (lf 107756837699604) (lf 1876133) (lf 1876133))) (node (node (lf 1207006484530167821) (lf 3416479) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11879702695) (lf 8043618178033072422952) (lf 11879702695) (lf 11879702695)) (node (lf 999913480378728590) (lf 7453178234893030866952) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16577880275) (lf 9224110711864247484442) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243039680132481045) (lf 7526974222785304559632) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 855785096552431766) (lf 88520082333708) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1108004270019068054) (lf 9224119711366920847372) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139105067180221) (lf 8707809048879858073636) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618172539944263818) (lf 7896026202248525037592) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228309023) (lf 1107974028549603342) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1062927584633176078) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 1107996566926999622) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 4764803079) (lf 4764803079)) (node (lf 26940786647049) (lf 6641611579735509680158) (lf 26940786647049) (lf 26940786647049)) (node (lf 1486237360290627659) (lf 137449758998578) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16174882985) (lf 693636809342795798) (lf 16174882985) (lf 16174882985))) (node (node (lf 7527046286980976582788) (lf 878288799225069596) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703081) (lf 7527109350565335220276) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 9076545756577952743432) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672243) (lf 882790194058133530) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 87421443301523) (lf 7527082309176361648144) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622839) (lf 88519813251080) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 738668406630416398) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 8707745999584586399782) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282853224588) (lf 6198817663272125448220) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 516153) (lf 141303082745876) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 9076743918260092289038) (lf 6376087583) (lf 6376087583)) (lf 3522847))) (node (node (node (lf 40134926082057) (lf 3309933) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 6863008537417445982238) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551661581) (lf 141303753916486) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 747680006213517334) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 927828394321764490) (lf 954870335466537012) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 168229171806259) (lf 9372026952319524274228) (lf 168229171806259) (lf 168229171806259)) (node (lf 8929206032956583854226) (lf 6051171644292049518604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147449) (lf 9076861018447473901594) (lf 8121147449) (lf 8121147449))) (node (node (lf 48929945329673) (lf 9150503874056812068880) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104751533025091610) (lf 1157515273583230988) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072694811) (lf 7748308128972945932302) (lf 67626072694811) (lf 67626072694811)) (node (lf 3318163) (lf 9224434977634488516646) (lf 3318163) (lf 3318163))) (node (node (lf 122606218076303) (lf 7379454319987958022172) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515697) (lf 1157516374034399258) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 84665750994964) (lf 14966972575) (lf 14966972575)) (lf 3359023))) (node (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 15906250925) (lf 8043681222930297585694) (lf 15906250925) (lf 15906250925)) (node (lf 8707800064226900869260) (lf 639585918575034376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16174932143) (lf 909809593067552790) (lf 16174932143) (lf 16174932143))) (node (node (lf 114908697043081) (lf 1080980471888609364) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796951) (lf 9298140900131284402234) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587159) (lf 693631313126834188) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204578857179) (lf 1107975676205875236) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 50031738740763) (lf 7822131139562495524888) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107757) (lf 725164211931660302) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 7748371179367729233934) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375377) (lf 1126010965704917042) (lf 3375377) (lf 3375377))) (node (node (lf 1319065) (lf 7379517370382741323804) (lf 1319065) (lf 1319065)) (node (lf 117111747322053) (lf 882795697723179044) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 1125990074983677972) (lf 1810649) (lf 1810649)) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (node (lf 3691372583) (lf 8043744272225569259548) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 1157554857747251238) (lf 40136939708425) (lf 40136939708425)) (node (lf 974919) (lf 111055641034772) (lf 974919) (lf 974919))) (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226767) (lf 7822230229749414133804) (lf 12819226767) (lf 12819226767)) (node (lf 7583965261) (lf 738665109035188232) (lf 7583965261) (lf 7583965261)) (node (lf 8389599285) (lf 7453232287984164061210) (lf 8389599285) (lf 8389599285))) (node (node (lf 30238650343447) (lf 6346391609265000529936) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 88521021857818) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 1062926485121548300) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513899808129212) (lf 9224434976534976888868) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15944730714125) (lf 7822320290746845429784) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 88521021014036) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 7748515294555805351950) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 1126015363751493702) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2617434119) (lf 3211615) (lf 2617434119) (lf 2617434119)) (node (lf 92919941079177) (lf 9297942726354516951070) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410416455883) (lf 945863684692525124) (lf 120410416455883) (lf 120410416455883)) (node (lf 131956697792680) (lf 8707556839604143472662) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 25840603766799) (lf 878300893987373086) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702673) (lf 9298059832039456702516) (lf 11879702673) (lf 11879702673)) (node (lf 185823237144659) (lf 909801896485994504) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672183) (lf 9076680874462378754074) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118209782145171) (lf 8043591143241168617488) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416524441) (lf 909815644542287880) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 78070023356430) (lf 16711884953) (lf 16711884953)) (node (lf 1056889) (lf 945847186716409894) (lf 1056889) (lf 1056889))) (node (node (lf 34636696870927) (lf 6862900449926877265948) (lf 34636696870927) (lf 34636696870927)) (node (lf 466993) (lf 738678859641421846) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 738672804676943892) (lf 8523604047) (lf 8523604047)) (lf 3309861))) (node (node (node (lf 9740205152083657170950) (lf 3408241) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12483674284) (lf 8855256897381701435422) (lf 12483674284) (lf 12483674284)) (node (lf 130306155323595) (lf 1107996569813041226) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 9076545764274534137878) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1187857) (lf 1116999922052169780) (lf 1187857) (lf 1187857)) (node (lf 3557187621) (lf 8043744286519220420662) (lf 3557187621) (lf 3557187621)) (node (lf 46734814781461) (lf 7748272099076415275020) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315055288) (lf 7231871364596804927524) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 84628054252200188107194376) (lf 9372080975723843518480) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325083) (lf 882794047046451212) (lf 12819325083) (lf 12819325083)) (node (lf 138003542139091) (lf 6125012664882062114830) (lf 138003542139091) (lf 138003542139091)) (node (lf 3482023) (lf 945863679390810162) (lf 3482023) (lf 3482023))) (node (node (lf 7010483411371519295630) (lf 9297933718055750565916) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105521) (lf 88521021374490) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 945840589646282772) (lf 778321) (lf 778321)) (lf 3277107))) (node (node (node (lf 1171595) (lf 3473785) (lf 1171595) (lf 1171595)) (node (lf 12684992653) (lf 9298086841542593069086) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 747672307484491784) (lf 1695823) (lf 1695823)) (node (lf 16107815086) (lf 1125982378402562070) (lf 16107815086) (lf 16107815086))) (node (node (lf 7674638256168252850312) (lf 1135026965952036954) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633258023) (lf 9298140910026889052236) (lf 65424633258023) (lf 65424633258023)) (node (lf 47834326425623) (lf 738667308058443788) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144052860663513306) (lf 8707745998485074772004) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1270064576834289691) (lf 6641584554839210524696) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107357) (lf 88520215904270) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 747675606824828942) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522833) (lf 1126035154961088562) (lf 3522833) (lf 3522833))) (node (node (lf 1315079681447624741) (lf 7600896313666168111132) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125908377247941) (lf 945846092506480676) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777873) (lf 909818389160312852) (lf 1777873) (lf 1777873)) (lf 3178821)))) (node (node (node (node (lf 13221568645) (lf 3539279) (lf 13221568645) (lf 13221568645)) (node (lf 100067236446375) (lf 9371927859933582409756) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912455598217) (lf 1157562554328760358) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712081637) (lf 137447141326868) (lf 16712081637) (lf 16712081637))) (node (node (lf 112710479093893) (lf 3506559) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 7379508373079091216430) (lf 12819226791) (lf 12819226791)) (node (lf 7583965201) (lf 9076536749378697986056) (lf 7583965201) (lf 7583965201)) (node (lf 204517485248564) (lf 9224119719063502241818) (lf 204517485248564) (lf 204517485248564))) (node (node (lf 47832447000599) (lf 7526983229984559317008) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 725157614459142152) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 945832893065248780) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634616894) (lf 909818389160411174) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663781805736280076) (lf 9371846792941266337816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292335) (lf 141298384551956) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 909805195021041678) (lf 16980353229) (lf 16980353229)) (lf 3440925))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 13745036271623) (lf 13745036271623)) (node (lf 101716168335497) (lf 7527082316872943042590) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 1126007669787672644) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 7231862349700968775702) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43433863667727) (lf 981891931754414110) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879653521) (lf 7896161325630509187124) (lf 11879653521) (lf 11879653521)) (node (lf 118211795902611) (lf 882780298453483528) (lf 118211795902611) (lf 118211795902611)) (node (lf 140204310192311) (lf 1062934181703106586) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386017198226) (lf 7527109330774125920272) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1531963) (lf 1107974028146950152) (lf 1531963) (lf 1531963)) (node (lf 67626206978075) (lf 1107963581577723918) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105593) (lf 7748542329347709157414) (lf 2105593) (lf 2105593))) (node (node (lf 86440483642843358226989070) (lf 7822131141761518780444) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564857) (lf 88520752939030) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 82468069883924) (lf 14967070935) (lf 14967070935)) (lf 3424553))) (node (node (node (lf 110512261177481) (lf 3506545) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 7600896314765679738910) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1126029660020228204) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 909809593067388950) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44533509398537) (lf 981891933365026870) (lf 44533509398537) (lf 44533509398537)) (node (lf 103366442524836) (lf 9150503897146556252218) (lf 103366442524836) (lf 103366442524836)) (node (lf 990910679573217476) (lf 76970511728652) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727731871803) (lf 8707610890496253411364) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 828750302635278472) (lf 7379400274593406222360) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126004373065261210) (lf 945844441829752844) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139035) (lf 7748326143371455447054) (lf 138003542139035) (lf 138003542139035)) (node (lf 3211529) (lf 111055641034802) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843072142) (lf 8043564128240474112028) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663171) (lf 945844442769276954) (lf 1663171) (lf 1663171)) (node (lf 1056857) (lf 747687700647411732) (lf 1056857) (lf 1056857)) (lf 3522871))) (node (node (node (lf 1663115) (lf 3195259) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 9298140884738121613342) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322848423588720590862) (lf 6051207670890045292552) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161132188794928) (lf 6125057707475405668378) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14161240211) (lf 5829855753602429288464) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 9372081013107238862932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215052822) (lf 9224110704167666089996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052310303523002) (lf 945846087204782116) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 102815008776339) (lf 7527055291976643887128) (lf 102815008776339) (lf 102815008776339)) (node (lf 16980091061) (lf 909805195020738574) (lf 16980091061) (lf 16980091061)) (node (lf 6241869909) (lf 7748380186566983991310) (lf 6241869909) (lf 6241869909)) (node (lf 3293461) (lf 1107993268392083524) (lf 3293461) (lf 3293461))) (node (node (lf 99517413531813) (lf 8855274910680699322396) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 91270270042150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1712289) (lf 1125991174495322132) (lf 1712289) (lf 1712289)) (lf 3293509)))) (node (node (node (node (lf 882795696314450053) (lf 3277139) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1384489) (lf 8043537107742221467678) (lf 1384489) (lf 1384489)) (node (lf 14564270217) (lf 111061479538738) (lf 14564270217) (lf 14564270217)) (node (lf 16711983273) (lf 1062964968028782612) (lf 16711983273) (lf 16711983273))) (node (node (lf 7526974222789667537028) (lf 981891930814890000) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288703017) (lf 9371783754641110941742) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 747672309632122888) (lf 14027448465) (lf 14027448465)) (node (lf 8523817079) (lf 945840589646479386) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632915856673923078) (lf 6641584550441164013584) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8120639513) (lf 725164211529007112) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 7748542315054057996300) (lf 14564384969) (lf 14564384969)) (node (lf 17114816703) (lf 1125991174495420454) (lf 17114816703) (lf 17114816703))) (node (node (lf 121508719730843) (lf 7822347312344609701912) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325167) (lf 17247551508) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 1125977980356050958) (lf 1826911) (lf 1826911)) (lf 3359007))) (node (node (node (lf 40133852209159) (lf 3539297) (lf 40133852209159) (lf 40133852209159)) (node (lf 101716168319113) (lf 8043591150937750011934) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710789) (lf 115459526115398) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639378441600868428) (lf 9076536757075279380502) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 9961593105864873598982) (lf 981891932693938220) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 32439284441139) (lf 9298113875234985246772) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410953375891) (lf 1107960283043250184) (lf 120410953375891) (lf 120410953375891)) (node (lf 1144050661371592886) (lf 8707773014585280905242) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 13745439023113) (lf 7896107262643771342864) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576115739) (lf 141296639574028) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 6124994650483552600078) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 8707809049979369701414) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614550765582) (lf 9150296715071022415900) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 1157560354231730198) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 1107967979624251412) (lf 14967038159) (lf 14967038159)) (lf 3391789))) (node (node (node (lf 900812294115631236) (lf 3277173) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11068532865974057410572) (lf 8855274911780210950174) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306155323589) (lf 6051171642093026263048) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399170220) (lf 1125982378402398230) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849072136) (lf 981896882039767116) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12617949348) (lf 8043735281518988918842) (lf 12617949348) (lf 12617949348)) (node (lf 120960574963908) (lf 675616913275142156) (lf 120960574963908) (lf 120960574963908)) (node (lf 140204713140467) (lf 90164651507748) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1269787) (lf 6641539518842936737816) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 1125988426924900364) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356763) (lf 738668407570071566) (lf 138003676356763) (lf 138003676356763)) (node (lf 3293453) (lf 137447141326898) (lf 3293453) (lf 3293453))) (node (node (lf 270361) (lf 7600869292068403839004) (lf 270361) (lf 270361)) (node (lf 1459212463857270853) (lf 1125988427864424474) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827033) (lf 909817289648668692) (lf 1827033) (lf 1827033)) (lf 3350935))) (node (node (node (lf 42334217707533) (lf 3309947) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142112670088899641358) (lf 9298275992726942973982) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972619) (lf 6125012661583527231496) (lf 14966972619) (lf 14966972619)) (node (lf 1974481) (lf 7453223280784909303834) (lf 1974481) (lf 1974481))) (node (node (lf 46732801155093) (lf 5829873768000938803216) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 9372063014101892137072) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 7453232280287582666764) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727732019261) (lf 7748542328248197529636) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 120409073868947) (lf 7822230218754297856024) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341815) (lf 1062927584633036814) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 882783596854001678) (lf 8389369941) (lf 8389369941)) (node (lf 3375385) (lf 9076861041537218084932) (lf 3375385) (lf 3375385))) (node (node (lf 125906229502117) (lf 8043681221830785957916) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528711) (lf 91264163037217) (lf 4899528711) (lf 4899528711)) (node (lf 1990851) (lf 115454224252948) (lf 1990851) (lf 1990851)) (lf 3424585))))) (node (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 7822347314543632957468) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 945847192018108454) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 909834881834975252) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787531) (lf 3441021) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819226791) (lf 9298077839840896450600) (lf 12819226791) (lf 12819226791)) (node (lf 7583965263) (lf 7748326140072920563720) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 747682203894595610) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243039680132513813) (lf 7600761199080276983824) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1107989974287311014) (lf 88520216551438) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568553951382) (lf 882782497342373900) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606910172) (lf 9076743930354720194596) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8043618171440365453450) (lf 7379535382582227583000) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228243487) (lf 1125988427059118094) (lf 4228243487) (lf 4228243487)) (node (lf 14832853205) (lf 1107963581577969678) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 1126010965704917062) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1543626759) (lf 3539287) (lf 1543626759) (lf 1543626759)) (node (lf 10920724719606218145800) (lf 6862972508620426952734) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 181424653697099) (lf 107762944622660) (lf 181424653697099) (lf 181424653697099)) (node (lf 16711753897) (lf 7231817313704694988822) (lf 16711753897) (lf 16711753897))) (node (node (lf 1171471) (lf 878304192388087836) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 7822257255745224917044) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 9224119709167897591816) (lf 16174948497) (lf 16174948497)) (node (lf 136905775538391) (lf 7453367395972985421850) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100615582834835) (lf 7600869285471334072336) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622761) (lf 882794046778015752) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 747675606019375118) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 9076680881059448520742) (lf 2105473) (lf 2105473))) (node (node (lf 17044242358287) (lf 6346391615862070296604) (lf 17044242358287) (lf 17044242358287)) (node (lf 516145) (lf 135250735710228) (lf 516145) (lf 516145)) (node (lf 6376054863) (lf 9224317870850037137422) (lf 6376054863) (lf 6376054863)) (lf 3178789))) (node (node (node (lf 9740061028098951421958) (lf 3342701) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12550791341) (lf 7527091324072197799966) (lf 12550791341) (lf 12550791341)) (node (lf 100344827939109294114947084) (lf 137449758998598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 7453232285785140805654) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927837190414786698) (lf 963877534721294388) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1482805) (lf 9372080995515052818484) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 6124958620587021942796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259286072) (lf 9224434971037418749978) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 84626873552489231146975240) (lf 9298077826646756917264) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685107355) (lf 747686058225090572) (lf 12685107355) (lf 12685107355)) (node (lf 67626072629275) (lf 8707538820807587446798) (lf 67626072629275) (lf 67626072629275)) (node (lf 3326211) (lf 9224480013630762303526) (lf 3326211) (lf 3326211))) (node (node (lf 105014031999119) (lf 8043537106642709839900) (lf 105014031999119) (lf 105014031999119)) (node (lf 1515681) (lf 88521021210650) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 882790193923571732) (lf 17114587295) (lf 17114587295)) (lf 3162419))) (node (node (node (lf 1155211) (lf 3408249) (lf 1155211) (lf 1155211)) (node (lf 12684992677) (lf 8043699237328807100446) (lf 12684992677) (lf 12684992677)) (node (lf 8707854109071898132620) (lf 7748272096877392019464) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114456239) (lf 945838390623387670) (lf 17114456239) (lf 17114456239))) (node (node (lf 6493974569610265067656) (lf 1117009268907638868) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 34638307680295) (lf 9371927876426256826426) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470535) (lf 7748326142271943819276) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204578857147) (lf 882795691616272420) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1270046982769180699) (lf 8043492068447412797464) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107741) (lf 738678859104550926) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 8707601871202370748430) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440913) (lf 1062964968028782642) (lf 3440913) (lf 3440913))) (node (node (lf 1319057) (lf 8043600157037493141532) (lf 1319057) (lf 1319057)) (node (lf 125907840344261) (lf 90170758578212) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810641) (lf 91262820859924) (lf 1810641) (lf 1810641)) (lf 3506497)))) (node (node (node (node (lf 106662426919044) (lf 3342667) (lf 106662426919044) (lf 106662426919044)) (node (lf 3691307015) (lf 8855419025868775440412) (lf 3691307015) (lf 3691307015)) (node (lf 12101460473106039095304) (lf 1107976778603741222) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 974887) (lf 115454224416788) (lf 974887) (lf 974887))) (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564847) (lf 8043618180232095678508) (lf 1564847) (lf 1564847)) (node (lf 5436448785) (lf 738665110377365512) (lf 5436448785) (lf 5436448785)) (node (lf 8120868917) (lf 7748380193164053757978) (lf 8120868917) (lf 8120868917))) (node (node (lf 47830836387863) (lf 6641539514444890226704) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220062870) (lf 17247551521) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401625) (lf 882782497476739084) (lf 5973401625) (lf 5973401625)) (node (lf 1153060608667254972) (lf 9224480012531250675748) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 51129237069845) (lf 7896107267041817853976) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325103) (lf 90170758299668) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 8707745986390446866446) (lf 14832804045) (lf 14832804045)) (node (lf 3326235) (lf 1108015258624950342) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 11342766245) (lf 6715425577628246376478) (lf 11342766245) (lf 11342766245)) (node (lf 927853687049044106) (lf 1062957275004371012) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136354744303784) (lf 9076491721079005593622) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 43432789811215) (lf 878304192522305566) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686383) (lf 7822338320538517733428) (lf 16174686383) (lf 16174686383)) (node (lf 185823505580115) (lf 945830694041829384) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905775308983) (lf 9224254827052323602458) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782210711) (lf 9297969740255699828752) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622825) (lf 945844441561317384) (lf 16711622825) (lf 16711622825)) (node (lf 9150562459341049888920) (lf 909805195020632078) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056881) (lf 1062940778772873254) (lf 1056881) (lf 1056881))) (node (node (lf 52228882915343) (lf 7379409283991684235292) (lf 52228882915343) (lf 52228882915343)) (node (lf 1056817) (lf 747686058896179222) (lf 1056817) (lf 1056817)) (node (lf 6375989279) (lf 747680004065902612) (lf 6375989279) (lf 6375989279)) (lf 3326245))) (node (node (node (lf 110512261111941) (lf 3441009) (lf 110512261111941) (lf 110512261111941)) (node (lf 11678351498) (lf 9297978755151535980574) (lf 11678351498) (lf 11678351498)) (node (lf 114912724082829) (lf 1062964971585765458) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590605) (lf 9224119716864478986262) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9346855575561) (lf 1135014320561684532) (lf 9346855575561) (lf 9346855575561)) (node (lf 3557187605) (lf 9372080996614564446262) (lf 3557187605) (lf 3557187605)) (node (lf 5704933397) (lf 738667307118788620) (lf 5704933397) (lf 5704933397)) (node (lf 2056315) (lf 747687702794911780) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462601) (lf 5829873772398985314328) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845889723) (lf 88520081850380) (lf 16845889723) (lf 16845889723)) (node (lf 121510733439131) (lf 693632411296284686) (lf 121510733439131) (lf 121510733439131)) (node (lf 3514795) (lf 1062957271447273522) (lf 3514795) (lf 3514795))) (node (node (lf 8191075032088930599054) (lf 6715398554930970476572) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105505) (lf 84671052955674) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 1062934181702746132) (lf 761945) (lf 761945)) (lf 3309875))) (node (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 15906349229) (lf 8043744273325080887326) (lf 15906349229) (lf 15906349229)) (node (lf 52232104534087) (lf 74770146295816) (lf 52232104534087) (lf 52232104534087)) (node (lf 17047339182) (lf 9076707893861119770646) (lf 17047339182) (lf 17047339182))) (node (node (lf 7674638256168252833928) (lf 1144034165206794330) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65424633258007) (lf 9298276018015710412876) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 738667309400621068) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052860663513274) (lf 9076680879959936892964) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 102814874558611) (lf 7379454317788934766616) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980091067) (lf 882794047180668942) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 7231871352502177021966) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178773) (lf 909834881834991684) (lf 3178773) (lf 3178773))) (node (node (lf 160531650773029) (lf 7822257242551085383708) (lf 160531650773029) (lf 160531650773029)) (node (lf 7822338331541218279556) (lf 1062939682818326564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105561) (lf 945847186716147732) (lf 2105561) (lf 2105561)) (lf 3195205)))) (node (node (node (node (lf 11074117765) (lf 3162451) (lf 11074117765) (lf 11074117765)) (node (lf 11678318759) (lf 9372080982320913285148) (lf 11678318759) (lf 11678318759)) (node (lf 14564270277) (lf 107762944606258) (lf 14564270277) (lf 14564270277)) (node (lf 16175112393) (lf 945866977925742612) (lf 16175112393) (lf 16175112393))) (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745419407) (lf 8043591159733843034158) (lf 11745419407) (lf 11745419407)) (node (lf 14027448525) (lf 9224110701968642834440) (lf 14027448525) (lf 14027448525)) (node (lf 204517216518196) (lf 882790193923768346) (lf 204517216518196) (lf 204517216518196))) (node (node (lf 30238650327047) (lf 8043492064049366286352) (lf 30238650327047) (lf 30238650327047)) (node (lf 8120639541) (lf 88519813005320) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 1062926485121712140) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002893577273406) (lf 945847186716246054) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 85837127663781805736230924) (lf 7822338305145354944536) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819292319) (lf 10804936724) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 945833992576876558) (lf 14832738461) (lf 14832738461)) (lf 3473693))) (node (node (node (lf 22541129293831) (lf 3473761) (lf 22541129293831) (lf 22541129293831)) (node (lf 12416524455) (lf 7600869293167915466782) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921925) (lf 111055641034785) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930605) (lf 738672806958759958) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961448981879765196806) (lf 954870334661230632) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16174686377) (lf 8043735278220454035508) (lf 16174686377) (lf 16174686377)) (node (lf 120410819158163) (lf 909801896486158344) (lf 120410819158163) (lf 120410819158163)) (node (lf 1144050661371822294) (lf 1107970178647900186) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 963870386419859607) (lf 7896044212248988041232) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 33539064487963) (lf 1125988426656464904) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232909905995) (lf 1125977980355641358) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105585) (lf 8707773021182350671910) (lf 2105585) (lf 2105585))) (node (node (lf 86441664234464075638292494) (lf 7895918118056491204636) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564849) (lf 909815645481811990) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 909809593067159572) (lf 14967070927) (lf 14967070927)) (lf 3457321))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723173) (lf 7822257243650597011486) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629963) (lf 6124949611188743929864) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399366860) (lf 945838390623223830) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 82208726765350394861289480) (lf 981891933633462330) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 103366442524836) (lf 9298077849736501100602) (lf 103366442524836) (lf 103366442524836)) (node (lf 990910679573217476) (lf 945832893064839180) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827243499579) (lf 9076545771971115532324) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 972865490711134344) (lf 7526974227183351070744) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124085) (lf 1157540562351046668) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066955) (lf 8707556835206096961550) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 115454224416818) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 6862999529118679597084) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 1157540563290570778) (lf 1728707) (lf 1728707)) (node (lf 1056849) (lf 90163309215764) (lf 1056849) (lf 1056849)) (lf 3359035))) (node (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 9371927861033094037534) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448523) (lf 6124994647185017716744) (lf 14027448523) (lf 14027448523)) (node (lf 1657395039200477232) (lf 738675004639838234) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 115459056910483) (lf 7379382255796850196496) (lf 115459056910483) (lf 115459056910483)) (node (lf 101717107859607) (lf 9372081014206750490710) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 747674507313201164) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 1062939679261245476) (lf 2072701) (lf 2072701))) (node (node (lf 120407194820755) (lf 6715425574329711493144) (lf 120407194820755) (lf 120407194820755)) (node (lf 12684992669) (lf 909815644944941070) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 8707610878401625505806) (lf 6241869901) (lf 6241869901)) (node (lf 3326229) (lf 1126007667170000964) (lf 3326229) (lf 3326229))) (node (node (lf 125905692598437) (lf 9150422815860589019164) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302198343) (lf 141298384650278) (lf 5302198343) (lf 5302198343)) (node (lf 9445732885817342951584) (lf 107756703334420) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342661)))) (node (node (node (node (lf 1006706695) (lf 3293523) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663461) (lf 6862963501421172195358) (lf 26940786663461) (lf 26940786663461)) (node (lf 972891882211803272) (lf 115459526115378) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15369576617) (lf 1108015258624950292) (lf 15369576617) (lf 15369576617))) (node (node (lf 7527046280383705464964) (lf 878300893584719896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288702993) (lf 8043708253324154880046) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 7453232278088559411208) (lf 14027432137) (lf 14027432137)) (node (lf 8121147479) (lf 1062934181702942746) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777031044749778950) (lf 7527046280379342618640) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416639157) (lf 738678858701897736) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 8707809035685718540300) (lf 16711885015) (lf 16711885015)) (node (lf 17114783967) (lf 882796791127900198) (lf 17114783967) (lf 17114783967))) (node (node (lf 846764701413228684) (lf 8043735262827291246616) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 17114325151) (lf 111061479538708) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 7748542316153569624078) (lf 6376087639) (lf 6376087639)) (lf 3408159))) (node (node (node (lf 22541666230281) (lf 3457383) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524453) (lf 8855247890182446678046) (lf 12416524453) (lf 12416524453)) (node (lf 42336231399437) (lf 141301337702470) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441600868396) (lf 9224110709665224228886) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 96216999387275) (lf 981891932828155950) (lf 96216999387275) (lf 96216999387275)) (node (lf 1378133375436881971) (lf 8043744285419708792884) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8929206034056162730178) (lf 1125974681821167624) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1144050111280234678) (lf 9076707896060143026202) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 31337759301653) (lf 8043681215233716191248) (lf 31337759301653) (lf 31337759301653)) (node (lf 67624193450035) (lf 725162012774154252) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626341195803) (lf 675618012786769934) (lf 67626341195803) (lf 67626341195803)) (node (lf 3260675) (lf 9076743931454231822374) (lf 3260675) (lf 3260675))) (node (node (lf 87421577519247) (lf 9297870667660967264284) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 1125988427595989014) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 1125982378402168852) (lf 17114587351) (lf 17114587351)) (lf 3457325))) (node (node (node (lf 900812294652502148) (lf 3309941) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 90673421238059478307602444) (lf 9150422816960100646942) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 6124958618387998687240) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 882787995034877974) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 82209907429036952849055752) (lf 981897981551394894) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103366442524836) (lf 8043744288718243676218) (lf 103366442524836) (lf 103366442524836)) (node (lf 120960776315076) (lf 675616914617319436) (lf 120960776315076) (lf 120960776315076)) (node (lf 140204713140411) (lf 909817289648783396) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 32437673631771) (lf 6862900447727854010392) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 88520215658510) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 7231862345302922264590) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326221) (lf 945866977925742642) (lf 3326221) (lf 3326221))) (node (node (lf 270353) (lf 7822230220953321111580) (lf 270353) (lf 270353)) (node (lf 178125984563269) (lf 747687708901818404) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827025) (lf 945846087204503572) (lf 1827025) (lf 1827025)) (lf 3375425))) (node (node (node (lf 42334217805837) (lf 3342715) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 9372080983420424912926) (lf 11879702695) (lf 11879702695)) (node (lf 122609439694991) (lf 693629112761401352) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974449) (lf 7748371185964799000602) (lf 1974449) (lf 1974449))) (node (node (lf 46732801187861) (lf 6641530507245635469328) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 9372081028500401651824) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568621101266) (lf 7748380185467472363532) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 8389501021) (lf 8707773020082839044132) (lf 8389501021) (lf 8389501021))) (node (node (lf 6862900449933387776138) (lf 7896017195049270280216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341807) (lf 1062938032275816462) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 78070023602190) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 9224434994127162933316) (lf 3408153) (lf 3408153))) (node (node (lf 1026919682631073957) (lf 7600977378459460927516) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5839118407) (lf 91270270205990) (lf 5839118407) (lf 5839118407)) (node (lf 16242213058) (lf 129749620244500) (lf 16242213058) (lf 16242213058)) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p36503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a4315860108d609e4578807d15251e16866841b091a0a9456287271429014e866841b054a00cc39987310e6a2c041e785f3079a03ac02a805300ee2a2c4d1831b03ba1464863907715ea2e94549808d142e03ec2e9814d06be1e14563883b213e1ee40f48228974b1cc43998af1158a1cdc12a86390cba30c48678ba4a18f1ccc39887351602146403b85ef0bd202440478a93142e0d8c86385d381f615fc853448d80661ccc398873516022b141e785f30bde17a41e685d30ba21254246894d15e203ac02a80530122023c03b8a8b13462a4c50b831b06c6429c07d90c6854b2b143998731054a0a9c54580551299433e39987310bde17a41ec84d1218d433639a87370c62090431486032191432e12090c98e661cc439a8b010bde17a41e483c305be137c563868f15e9431e26f8af4a18b2cac0678b50a1872154860c83b0ed5428e153849501b52ef639a87310d6d27ee399873107920eec4fd4ae786360c745458057134527ee18489fb159d285642a867693f71ccc39890a313f62bda3ccc83b0f3127ee08a8bbc93832b9c50a89fb02ca2702573d0c114c6058457347a587ca11aa3a8c7510f4943060b1815f14ed42fe1a18fc6970702bc5c150bd8966135a85dc075001d42e6036800e87e7182c1f9507d80d641f285bc1dd0b0a03e485647b790a61eda853c1dd214d411e078904695ff0ec40a587e30f0321ac3c04afd8fc60ec2562c3c907860b6439b8731158a1ccc398873715fe1cd43468afca0b31cdc82c50b583ba053406f90b38f0221ac3b347d590e20bd43a887d48fa722443e9483990720652858c83b0f0942be037800ea15b0d9c0cb50ab843a18c2854c5d90ed31e0443588348e9b1d343b4479d91221e72853c14d0f26065a852c4ad1f8a0b021fdc3fb07c1428e39a87330e622c043518af6a1430d54129509f87920f0c16a509d88360fc284dc3e3213341bc0f85097847218aa84ac289042d424e3a8876ca1230f7c83781ee8f271e4c442877e90a31d34428508f802209e2846c06704f1422e39b87350c511ffe43688530ffd4226008800e909f1ff4435884ea10b4214208508783d20b7a842c3d909bd420e3a887baa1030904100507f83ea0b7a04bc097001d41f6078800ea0f701a4007507980e6003a83bc5ef0bd2137a33cc2a7092a19e283ac867110722144415071a0e20f8a839c3dd20e31fdc3a481f2a0df1eb43fac82f0fe91e1e3a88786a0db013c007506b9fee219a834c3c307763f841aa506780d60622832c4b1103b000440e88490e7d1d4e09e8001009a1ce44398752a0c70b4c0f950618a8212ba82fc7310b8617da0bcc39102f2074a82ec2b103ea09124e6d05d06ba0d644e6505d93920d944fc505b87621b1c3a587e2a093127c82450598e6219aa82bc499001e0f4c20f505583c60682829c5d90e2a40c4418505187ae1402827c1e306da0e341e8504d872a21a2825d03f0ad141261f2841ea08f019400741858a4613620c1c1850012060a822c3d3093216dc82190410bee10b429183f4a087161c2c483f497232e445c783d08fc31f841d850418932121281fc4c109861a1c2b6503d87a60fca819d033076140ee032809a9f871d4441e486984260c123bccfc30ef11d2e3a58868907317643c9888510651ef644287bc8e9f1d3c41c85d8a06f0d9481b50398bba121281bc5810c76097c22487c1102720ec40950358f7e214c44450338fbe40c6448888ea05f10b42b4502d90ee1de2815c21b048940a678485431e05409e257816d204b206c3c4c8630f11408e033800ea043180c1f94b45968a2d0c1e8501f87ca135280ecde320371a0c2ff501983ea405e1b882d6a02b18042ff415583ca05520e6c1e10399404e5c98b9507a1404638e866aa01f10d4213500d8c0617fa805c6070bfd40261e9800ea00f12bc802c42920071fb440d500190c61d8a7ffc3d508653ff630285fe8faf22443eb4ffb8e361afa7fcc7290e313fde44287929feb1cbc33b8ff38762214442987e48e8305b43c58741101610aa7f8c81b10f3218c43c4fef80ce09a404d48239122208a40fc4af0e8b207c34c874510bd210643988408ef721243bd4fed8be617a400780151fd700442354fbf8d0a3efa7f4cfaf0f113f060318fc08e8700043a287429fc3081c39a87330e623f8434186ed0dde3efc35b86b90a620cd427082e11fd23f1c3088c3e9fd3184460d4fe790ee1d82622c61118893f962a18fe39f6210aa39ec73d00013f86308860f18893f7e1eb8fdd8d0e17fa404c015001d1fb643188088f5f1fb443987c68e931d243d74fdb8e6e1ccc7e44fd987aa006422a83f49faf3e9440b4fcb8e6e1ccc7e54f9d80023e740f9476f90e61dba7eac18d02d53f4e346868b1fa30b0c7e284ae9f9f20bc40f4fcd909220727e5c26b0cb13f2622986569f8f12c41628fc5903e20bc3e74fc390ee1f227e0c019001d3efe39a873107920eec35b86b909f60c127dec18d020d3eee014803116e53ee617682c49f6f1f1c3d3c8730f4d3ed616682c28eaf21cc3ab47cd90921f327d9c4291f6300044048faf90c61cf27d6c063018d3eae7d383de901b20bc4064fa9887a10a27d3c8051f4b21cc3f64fa380c603840634fa183e23e7e0008f9d8f4e21cc39c4f9b84b211047ccc18d01093e5e031800e9f2b1cdc398828b0cd5) (ReplayFast.packedGroup 6 0xf2613882508787296456c80af126d0eee39f8000854b0a2410d412d82621acc099405380da032a025c7370e6a1cc42f985e1079a0f247ca86690cd611b413d8291090a0f5403a85e915d63efc1dd80f100962dac601812d005617e4314862b00a6094438c88770ec241b41228b2304d22d2405dc0cf0175014e39a8f950e621cdc33582910be619a42f084850bd22bac7df83d500ea012c09685f90c52101c6048bf716d6300c0158af7182a0eec078846d0e6617bc19a82470cb2303437c805310ee1fe420284e10d7a0b8416287d10fba218443f86d90a6212ac21886991fda2bcc163841f07d20812029c7370e66196460686f90e6a18ac31483d50be617bc3e488751f6a0b0c36c8be1058e14c4120820508620fa420f404b9f2a2bac39887370cd60a442f986690bc212142f48fbf077601d41ea83cd0786014c128804b0c0a1804301827915ea013e0089046809717cc39887370cd217843358291090a01d402982511f2a17a45758fbf0c222dcc7dd83bb07aa1cd4314862b080e087439388770eaa0a94027824104d22cac862804a809f0f341e483c3048a09e40279046854b1cd47ca87310e6e19ac14885f30cd217842428aeb1f7e18ac10e86110e66195c1528fdb086a2b3a393c7310e6e19ac1488fbb0e331cec00040539f2a1cc439b866b052217cc33485e1090a17a45758fbf04f6184461f8c1b07aa2bdc6248b0f1f760eec078869b00ea1cd439987270bde0cd41238afb0bf218a43158659043a310437c805316021f243e888770fba1ec4423887f04221b6417182e70a6214e42188719086a3fb444786430c7a107c44882a108aa1f7c5a8825b07612c0616182cf17392bee1ea87350e6217fc35c86b70c0a180417084e115e63f1c298843095ef1ccc39885650d061bb21ddc7350e6217bc2f083c907760c1428086bc8bd317cc39887370cd217843358291090a01d41ea8f950e6a1ccc2f483c307762bac7df8afb17ee2f14604812d0d060d5460a856b15ed04b67df8c0917ee1cd439885ef0bd20f241e183bb0bfe1ae435b86050c02180c182812d17c20b5c6068af517f613540078af3059a132c0088aaf088a2d2257dc7350e6617a42f08fe120d215ac3088c4918362f4461f8af7868615145718fd315c907b616681ec95eb1cdc39a85f30bde0f341e48245083e18c2579c3cd07922bcc7f6824495d73e545758c4518212bce39b87350be617bc318862b0c02180c7f6841e95d7183c3068c0295cf1584219487b909221ea567cc3f173a2fa46148c1b0596133c84d4ac781ea159a562c2470cb12a4e2a3842a951706fc0654921942e245c05a8920942f02bc0588a288ec7069c01380bd00023ebc3b14a1583b603ec18c814c93f7010414f80792169268e1bb81a4894f0acc07542b9894e0ae4076494d86f61c3233bc72f0ced23c6399832b0d9906960f181a490070d9c381479d8f3a1df2094c0150c064272044c129064602223ddc60707e11e1630383f48edb176c2ef84668ed314742de84990bed1a3e0ed835b02c6064a25cc1db06c601e40cb43eb859a0b4c6fc43cf80023fa40b34095863a14642ec876902910226290815880a71ccc39885ef00a617a426f8af50e6a2c041e483c30111014e02983cf00da02521e7c7330e621cd458083cf0be617bc2f483cd07920f0c00a80190036069407782df02b6285c4a68ac7134603e458c868f00822bd41f58aea812b1ccc39888f1001e1ccc398873516020f3c2f783c907861db420d815b134602542f785e909b212e425a80f3177a27ea3b6c60321151dae1448252891b0b3456342a58c123f2a0d0c31b0451025657a80898d1e0682029c7330e620f3c2f985ef0bd20f341e483c300a603b44a6808902b606944d18a17012a03e40d0c2d9158d025659e8b19019e2d82045c45500d20272044c7330e62022450b80770be60f341e7805301da253439a8b01158a17bc1e4815b1346022c04a83d903422bac246803f15160a945ce86111f2a2e52246c0530e621ccc2f983cd079e03b44a68089142e02542f78ac50e6a2c0403b83c902b6268c1ec81a115d6180c045873716320a9431541a18a32125415381df0082037c208876d0fd6200a04ac7310e660f3c1e485ef02b6268c2f985e9083e137c5758af5008203ec58c408b8032005c86440898e661cc4478808b034229fc0448095001d0686399873111e20f3c2f083bb03aa074c8238095803202540498ba51525022e3998731091a2bac2f983cd079e014c076894d000a1ccc39888f1079e17bc2f485e107920f0c0ad81a11346411c07a8171008213642808afb16622bd42558af681131cc439985f3079a0f3c02980ed129a2b1439b85e100d202240458485152619745788af30c722e0a246c0530bde17cc20f8019091a1cc439983cd079e03b44a688f10bd217841e483c30776056c58c81a1134600fc8238a8b03aa2e2c82c8a7f021a21a4567448d8e661cc447883cf0bde17a41e483c302b606844d18065001e03d40c282d915ea03f456342a58e661cc41e483c3142e03ec07c8af5158e0f9416f81f50149014e39987310e6a2c048668ae7219a0a9420d848d0e621ccc029894d03be00cc3c2883b0ed6037c61888570fd61eec50a90cb151530c656287270ced285610e80770e6e1cd439987310be617a41e683c30452)) (q (ReplayFast.packedGroup 6 0x437e10e90dea24f03e48535119a23219d2892c21d04aa07ba891c27100ce093a890c6090bfd430e33c90c30ff1447e428879690ef10d42648876a23b1504258511b80e20d4c129511990a2224a88bc22d042d4456034845b085d444e2768ad883bf077c418882d0e9a1e0406e83ad0299412e2f285dd0a4e148482551118b0e15b2887c07504a610bc060910aa21b006c1f8510b8736074a02bc057065a056a884c6870ac603d42625107804632e2882c023005a31e2881c22f21960864101831f072a0c22880c7ed084d43fe04290fd8ebe203a87dc8830fc143e621e83e3085243de2648531098943d61708218a1e708bc10c50f1831a02143ac873ca1df0eec3c58168a1db0dc415483d0a0db1bd4377858b20d92d5e5ab8b5507a12f5e5eb8bd507a1404614a9010a1d7132c34c50e985da0b02873c4ff02654396220843d19f1438e0cc82d8a1c3149c0ac50df858e080a86ec2410405436e6be840d18c143661908202a1af008c3a35033a0661c5a86ac7ed0851434e29884aea1a3128425350cf89a2427a866c4ef1789432e1178216a1930c1c09850c7886a0fd2815d02b0429311620d8c44a18b14c4851d0a3085142b63fa83e2a14720147d283e29fc300947f0509f887a0f8a3d7c7af0585427616280a58f9a0eea050c0a500060282845c6f50dda0dbc38750778aea0f8a836c3750e1d41a619286cca0cf0bbc162505d80220864044805e861f0b8450a430b861e0ed418550598a621314264904d981a0f8a824c0270e8d411e12186cca08718343078f2ca07f009c3a1502180320fc280cc687098d403611b8216a01340142584fef981a0f7a7f6c23705ee08627f4c02107753f8600f8d609fb710ac80184ae850b1f341624233850a08cc10b4fcb8302078c0cd85f69f87133c2564afb8a862bea7e0d00308553efe00a805c9f770bbc60a4fb7903a12b27d7c75f0fed3e567d5842698ef0c743b04c49844607ba622c0150e6931060128c76987f1e8c1d84c318f461f62614c3d32019306e21e8b2b1f4e109a60ac2cd058130465958c0d9f4a0002604caf30ddd300e298842897f7038402e4bf785c22fa610e821897c3007c3a34bd182421dec1dd4bc585de2b9a5dec01f0e852e963a187cf05812e763a3880f084d2e5637b8642971706fc0614b8386420c225b9c8510ced0d461a5835096d70b3c1604b618c1621d25a8c4a101d90d461a883d096931b742ff422b8456085a59ec697166320cc3e34b2b887a0f7a591c0cf01052c6627584ef1c6d2c3e21e84cd07c52c0610e81ee95f710ac801885295ef00843a14af59f9e1eb2579c3790e1d2bae1658a1495cf133c16790a495b313344394acf803e033c39e875901052a2e1668a15858227ee7db81f293471fc44a6c8350c8524de00c900891230b1c12a8204911f1d3c44a48858c160fd243bc60b00360fd243ac01b040921ce256886b9fae0f8a434c69105851de616087790241218e220842690bb0b1442cc7d1101d214e2a184b0909319d44288830879b01cc1e64843892627ea04ac1dd012920fe190904c907b0f5c81f45d38a26174a41dc07315cd20be2898a1490071cac401480183b642b23f5c32110d11b1e39686c6832b076c0ca419383b6064a0cbc1db032d1c5639487148e2f1ca438b47138e521c4a06bc1df01ad03660ef80d881bf077c06f40db83be036a339c72f0ce505360ee814c829307740a4414783ba051a0a5c1dd02951c0e39587028ceb1cbc33a47db8fd61f6a3e1c7eb0f851e6e3f5879a8fbb20ec40047a390761e8a3a3c7dd0e8d1f463ee87d08f1f1f743c747778fba1dda3afc7dd0ebd1e36417878c8eeb20bc3ba475d905e1d72309c8530c25204642988108f7f214c3df482590d620923fec86b0ff920ae442882a905322444144837909221723c5c8490f151dce4248772906b218c421475990c61d622d9c8770b651d5643b8754906721cc42c4613907e184a2ecc83d0bb120c641b85d8905b20d42ec47e7906617623f2c8310bb116ce41685b287631f9c1d847398fca0ec2000c73900011d1e3a3800083b30f4c7e041b783b206da0dcc1d9037106ee0ec81ba836b07640da40dd83be03720dec1d90379024e04989a28e671ccc4a644a783ce129a045c01901150fce00d83f28f770f4c3dd478587a61e123fcc1df21451a3e2bd868e8cf31cbc33c47e987a6410a3f1c523209105e60f081788fbf0c9c82e47c5802e3fba39ac3d320411cc6193901881df079c07740e983ce03a2073c1e701cd03b60f380ec87e30f4c1f840eb83ce03aa0cfc1e3033d068e0f181a2885f0f5421741d583c207520e8c1e103a10fbe1e983ee87eb0f4c1fa44c387ae130a260c3d7098112fe1eb84be898b0f5c26244c787ae131a0adc1e502b5055e0f2815682b307940ac443187aa10c2387c7330e1d1b3639a86cc839f07840e741d383c2074a392c7310e491c36399870c8e171ccc38547098e661c22383c7330e0d0f2603383c88573079c15c412987a604a2044c1e501111ed603a8ffe8f63089c1d887e30ed721ac3da4761876217647e187e88e7f1f7c1d8473b87621fac3f4473780c6038404f472781e206fc83346bd81c2030a359c06b151517ce37c84d105a62af22f7c56d0bd301c40bf45e191221f12219c45504f10fa6036876a879b0f54219817b0195) (q (ReplayFast.packedGroup 6 0xb841098245168e07e41088b3b13b21ecc07e915aa4e307940f1895503c226bc002813113ca043459f526d83c607844d781e71206000c9364923800a000c1e381e703c2078c1e581e50036005400c8b3b1626248c48189af12aa04f401f8b3f138a04c4122821324db030c93989d29247005400c8b13124608749364923802a00645898b3b0036001400183c703ce07841e083cb03ca49c409e80f9167e04c416a892314662a04122821301862a54939c0ad167149c600c801b24e149be3aa8718a4db006400d926d24de49c659d83b907960f1c1e08b4503ca0b545a582cb12f149be59d83c703ce0f0407c803f05aa248a936cb3b078e0f040f2896f01f20b54540526b88b601a432e86e3086149a6193831f043100f63ba87f50e86041401e83e0a4cf005c13a8204a4cb15142585263805649862388b9ca4bf017c02c851d094a0f4292ec00b056a0aac06350b3854e125433b4507863a14640a590b301b9141628385dd0a09496e1eb851d09fd41061ea9040a4b310dc21d882ca4af171c0ea52558052007c64e52538a8a12ba7ebc4ad1fae0f82928c481085d0bf617e821aa49f13b4256524d89a20f84082924b8eee1fda924c59920a9491e11680130c0a432c1019131248b08641ca831f0095490e3058202a483019c91fc26904a148f61cf85c703a5455e21391570c8148ee24e80eea32f092413f8247232d48e6128825304ce098414382dc849308bc3028003040209248655215845e0c9410c5197845e093c12890f3232e0a1c18f9214a46709a49195237864a0b7291ac605203548ce1278251231e47fa8cfc595233d48c626591c8a45f09a4135846aa45b16e43748724a4570e741c9913ca4530e541c6913ca44f1c3c378520d8036182c03a9203040a080412883692419467e8cf870d244b0dbc12852238b8648861cc8724a43f01d4442c88508d148762da83d10a3a146c1f947698ed216f41f9851b07a1221600d860b110a10c488685230b6e161c24c83d0a43739040788e86a43310fc1ef521784d6182432f52098b82442a8ffc01704d244d48ff9209040948561b482dca4271be434c4fdb8a823f6a908c27b049d482e128824f040208149018369241548261b49208a41f0d4c0c3520da27e093c905c38f24130aac16e41a58b2e06923f7c7ef07c1481e3bb8106a40b164c0d25203840a0c9c10052018ebe211a8ffc269002e44d41938204a3fb1e3c40751fb802608b41b851f98b1e0f421b8c20106e2080a234c075085d119623485e708c947de13387c5002e0dcc102443388a610ca8fac40d07bd479e2a091e6a3e716dc2de84c6a3e301b414491dfa3be0fa28f7c25306d6093a8f6c27f056e085a8f5c28b049d47a611c8216a3cf10ac80184b0a3cb0a2c88d51e384de47861a48250a3b7085c8ed8252a3bf085c8edc24f071a0c848ec42f784a64764127412f872e04bc2e081d482f30a2c8ee91db072205e40ea824f0436085c17b91d8a3b70a2c8ee91bb04a60e5c8ed51dd8b8a171c33751db80e2074a8ecc2b106d60b728ebc4d107c14756117862ea3a712bc3bb8820a3a32eb458d91cf83ce0794009822d00b147360f381e1239547268e483e2a3970a2406151c99fae12ba8e3c6111831471614881e703c2030a8e1cc190c222fd28e0c6590cb60dd48dfc5950e1546f60128031193d46ee145821aa37317040e751b78a3646d62de83d0a3671c6c35b51b182760b8409a51af8abe10c20bdc3910b7605ec0e851ad80c603840088737013a454e1bb905481d303bc07482ad22a546ae83486a9202946a63579068a34f03cc27d86850985469607c850f0291468e3de825ca343114c217519f86f21954386452d8a5a0cc40ad519d8a5a05628cdc61f0bfd46663c9814881a31e8c3a780d10375465e30281fea32b105c31751938bf618aa8c8c28b2245408622f9020a31f019c127838f04a1463633d866ca31716242c784c4a313028c04e82b301d9461e33d865aa1db08dc17c8218a09f395c2658e508097012c8764fcb80963f2a1a8c04b06a11da60258768a08b012c82245f78096413a1e8c04b0bed0b7602583d085b70b741de82da84cb099412751858096093c10b821b04ca0c841e85147981a0f8231fc63f0c7a095421a9146a307456453a4a9d82c227e254dca9b153a1b4454c518187c645fe3fa885ea2fb3f3c42f517b95ea12ba8bcc7d10585426684c83e0a2ef11540945175843a080a8b9c255049d45c626c83f4a0a716c41c59052a2df0e2c38b516d899621ca4acc9b7021a25628b5c2e109c22b9a8b4d0310e2d459e5018a6702be2b4a8b2c0f50ac60602511c9a71446058c50f4ac3859a2b0a8b1c4cf15794586070805aa2bf0d4c1284a8d951a2ae23a9c0210ea5457617582c0a2b71fd41f0515995ca057c5094a8d8c6e2a328abc84110094556033809e8e6f004439b515380da093a8a8c543095d453e3a5882ca29b132c1f0514b8f9a0b028a4c7a703e5451e03a825108620cd429886d8a17f151485f5145906a19028a1c0730ac210c28a0ca59148a04544af4a638da2298a89fc07504a144f603a8252a27701a422a842ea273016430f805aa26f1c043b0513584d2005c10051338d361c52898c013226120e60ed836300fe20e2898c22d040144be16981f0a25b20847e1512b84e2118a894c3530791) (ReplayFast.packedGroup 6 0x12bc7f886d883770e041a28c31037527ee148911a93cb001404e49d9866a0b0a4e9c28b0cd92716008805a932b13bc56c49938c1e2ffa4c8c6110c1a303a4c7c4cd2391263616689878df2207a4c0c1e103ca03c4181813092df13b41758ae692c317d42f58c290bfe1804235495583ce078406249418c22301a489c913187924fe0f381e105221204064493b96f615845b24933880e016a491c6f909a20b4c34c49138ac22f32481c223212123de1e383c107960ee45ab856116811fbe5e6840d16391e7e4fd82c28f23103401b42258522030a0fcc2cb058506e658d8223175906ce5e181418c222f3208ccc05165a31245f5404d979a18345ed40378be2079c0f185eb03ca248c026890311ee00dc07d84df127500de0f381e1009a244c0f288f703c6240c01b8011002e248c0028003078e0f041e583b9162e2c245cc8b91023206cc85e814112762e242bf851302621e443cf81f903722e342d8817f0fde25020fcc1e703c2244c0f288f703c6240c0eb83b902be24cc3f789410b6206f400f81f912de0c64112835f029224f63c08afc8f3f1e7c3d08ff70f02065c1d481488fdf1ad4916479187460e948cc81968367079c0f0891303c6240c0c0893f02c22e320a0c3c7006e0f041dc83cb002e2e440088b17000601344918b990f22088c809822503ce078448981e511ee042c0a0800502322c240f1890303ae42f449d857f12de0d7c0cb8799076206cc8e58b5e8f23079c0f0891303ca23dc08587908233079c0f0891303ca23dc099893d021e2e22026c0370022013458b8119007e00d41e083c7002e0f2c1dc8b91124607e45cc479187820f1c1e583b9172207e60f381e300023fbc3d384350fde07ba08cc037124601340088b17000a07840f181e512aa258408c816113221e442bf81f88f232e640f081e5131a0f8485e87f702661d1c0108b8883f300dc0268923173204640ae81e503c225840f1895502c2057c4c381f91322005c1e383c10bd6079426582df174225e42af86910e16264a0fcc1e5132207844b081e312aa178c2f5856d0d9e1ba43718995132616c41c5880122d21e4208cc1e3009a248c002800303c22e340c081f903ca07844b08b99131a0f8485e8fa50266263c5c48119000107e60f081e3000a000c01b804d171a06040fc8563002e0f1c1e085eb03ca0b7c38589790d22264a0fcc04d03ca248c5cc85f10bd62e8426b84cb1319013601b8923009a005c0f281e312aa17c42f581f901fe137c4c641f9878e0f040f281f892df00043d381e703c63fbc0f984350fdf095405041f985aa25e2026c0370022005c4918005000601340fc8b27006a04f45d987ef0596305a3f7c1e503c204c41708ba5182d07e60018005006e005c008804d0fde07e407c896f03c200dc00b83c7078227140548980938b00fc151831901ae1d9c3b5820b044d260616a8a3283f3000c0028037002e00443f7803f03f201324b9cb210c1e2cd20fcc3c703c60f040fc8b2492df079c0f1874700023fbc3fb87a7086a0f8405080fd04aa07ca3f7c04d078e07840f183cb03ca49fc4b989af138a09143f78213026227940868b1b006a00023f7c1e303c226bc02683c703ce0f0406189d3015a2db40fcc2d505962762026c3c703ce07840f183cb03ca2c7c09e803f175a04c402689af138a091410980c303f2274a026c1e503c22c7c09e8bad026200fc1e381e7079603e40268a811466091410980c3152a07e60568b66809b0f1c1e082d4806f248c1e381e703c2078c1e083cb07722d3401b804d122626bc1428a1b167603e493f8a3303f22d12026cb3b000a00dc026810b167e078c0f3896f12062d2c0f281e102620b843f782c50f9e1fd44918b4d01f60f824b7c00503ca078401b804d02162cfc098800303ce02a401a8b391626030c4b780608fdf00140f281e1006e01340858b3f0262079c0f187ef120649b414289c512df084c93b404d806e248c5a683c703ce078c1e083cb07722cec02687ef120649cc1428b1300262fa4000404d967600dc4918b4d03ce078c4c08903009a03ec5a5896f22b61f3a4c0c98124ed2fa64b98b44930300dc1428b3b12462d341e381e707820f2c1dc81e513022c4c8e78061168a49fc936821324e1260659d803724e60134052896f169525ce7d287a707c203f40f8496f81f20afa142c1e703ca087401f8061162500de4918b4d000a079c0f081e303ca23dc4aa896124ee013493c8b4b130225cc109806112de2c4c01b87ef17d20c0c59f8bd109c22d3c2768b550d0a130c26482850fe60f825f4cb5b0c1a2d3a3f7c005000607840f1833502be05fc5a0404da4ee00140f081e505c204c459f87ef17d201323f7c1e103ca045c0888960809b00140f281e105c204c459f927d24ee248c5a6927b045a07e45898b3b027a01344bc875501fe1fba93dc00503ca07841708131167e248c5a683c707820f2c1dc8b45167649fc4b0927b0236263c85e898d01fe3e8293fc0fb01f2426293ec1e103ca286c086896ea4f3000c0f381e124f142f62f885eb217949ee0f281e112c2001400181e3030226440b08b40950713ec183493183ce07945418981007e24c293bd277168d49e613d80ad01862ce293bc611169d49d607d84aca4e700cc4918b4d078e079c0f183cb03ca240c4aa8035007e2714936827b24e2)))) (q (q (ReplayFast.packedGroup 6 0x1c5a186c1e101b2057c0f3891712ce03540eb81e3078217ac2f0830d074a0c4c18e8a4b14e6188c53884950b4e27042d6869b0d5e29bc2d48715112a1d3c387914e8b5b17c483445a78be21ab4834430d81b2057c2f081e112ce078c2d683a706fe0df41c18a2914962704109866314e209f440a914f061a169c5324815878e0ee418345a783c222d4358919a861b079c0f089170cce29a4186878310a242ca186c1e703c2245c2498041078e075c1dc87130296424c08485a7061a1ad453745ad81b2057c2f081e703c2245c06a81d703c60f042f5881505360a9c5148a710c4a19943318a6514d2270491384930b5a1c3438b914f111d205606c815f0bc2079c0f0891706b6259c0eb8afd07621e04860871314ca20543138a72902b03640af81e112ce079c48b81d70bc20d6c57e8781076243043898a650c4a29c439d888d078217ac38780d902be03540f081e3229e29d4401868d0c6e28f43988a228e27010424986fd829a187e0c680de8bc30784397872d14e2188c53945358c3e17fc34384d489e700fc151893d029903660f180d904fa284a23ac69d0e2909f62f583c10e1d03660f081e313720e040f3890b12ce1bdc1ae80d914220c7428c84f30de209f414d82a713aa198c507427d8dee1bc418e872b03c6079c48581e11372075c39d873f102a215c2f092a11fea283c3308663141227542d780af08ea184413e44f383c6078406a85e3077231542798725138207840f189b90b621cac0f3890b03ae14d450782a7092a1bfc3b0453583c2078c4dc85b10e56079c48581d70e2e225444b873b05361bfc4ea874f0cca122450444f38e56078c0f3890b01aa07840eb869b0d8e219443890310e760a6c15389d5141e198c38989c081b31bdc4b380d90de2035462a81e303ce242c0f084f3141e18d431b9167139614d459b8041007e27f431389c68a6b079c2fa85eb03ca14d4313841b1fd6016229ac1e707820f2c0f2806100b6090484744f383c6079c48581e50c4618844e381df80c200fc59b40d98be20f1c36681e103c626e44b380d503ca1ab435589e7026e043438d8bbe81ab178c0f081e30772079436780d90e4a077c35686ab026e0354279834312ce14d40af8a0d13ce046c5d8453583c2079409b8a4b14de04545d844f383c2079409b85eb07821b3c3868a5b15ca2b7c564811b0df22eea06ac6cf0bc60ee4392869b0bd60f0438681e103ae079429a85450a7e273c4a98a9d0e5603540b0929f22822964287882d104a13ca06ac72b03c2079409b81e703ae078c4d6890113c627c40868313070a143c2798bbb104e208c37e87870e7e1f9406a814a939f07840f192a683bf03642f583c10d9e1c340f081e303be273c953c16502c61b544df49cf8d9e178c1dc87250d36079c0f192a3139e4a7c0b08901092a12244fa866113d9273e4e78952a54b079c0f08911054e2972951c1e103c6297c0b089f6953b07840f18a9ca53f079c0f08911092a122452e866114a9254e0f081e303ca254c0b0895e939f14fc29a81d715350cee3fc818d02910bce0f381d703c607944f98a131422242c4ad8a0f06760d04395831d054e125439d88570df219d20efc6cf0bc60ee406c87250d3617ac1e0870d03c2078c0ef834306760d0494f82f30fa728440af8a7285e7259c34d81e703ae078c396831d0a321b1c432886d10e21f4c428873b25462a6c952815f0b5e16ac0d5890b14122834179829b0cce1ad44e752a583ce078448b90b3053629c43318a28a547079c0f092a102be245c859848914e2198453452a183ce078c48590b30912283c3308a08a53f17ac1e086cf0e1a07840f1914f0df6284a8a7c15f0b0a29d24b3c1e103c607944b3815f12b52a6e396831d0a32453c36341df83ce07840eb81e303ca296c49c8ae513e6262c571872b0b0a0c7428c86c710da21bc42890b315c2198456d85af09121d3a06cc5eb07821b3c38681e703c2075c0f181e513821ca494d929914b624e457289f3131616c42c2929f054e0a8c14d8ae1150a2a6c31186250cca2b8c5688adb0a32010424980af1062077c3a6818d01b14a7e0f189f30bd60f04367870d15ca16141b381e114b616c41c581e51316079c49c872903ae4a7c39d88971ff24a84570869d15c6188456884930a2e1d82950c1d70e76215c0f390b312714a7e0f08a5b0b6207944c581e712721ca40eb8319063a2a14571862315c21254313867715a2215428b874ea53b03743a6873885eb1f4c17a4c3f821a0c4c61f81bca53707840f186d70da6460a94cc1e103c61b4454eca9d14c14a5e0f381e307820f2c13c80670032027294acbd3168211045ec52938d0e157c3da92918cce1bd2947c4eb1f854a3611c821900be18bc191919ca51703fc1f15289855209e2943c6111ab54a1630882391ab54a0e2c69152a503132c2678dd8a4fb16d428045a78a1a169c2ec527b81320692077c2b301dd49e62298430a4ef0a4412952738a42149c25f52718d061bd2936c431092e3ffa8dbc01507dd46661dd87730f9a041c0b182c2a2b7203c2154ff18b8e1c9241dc01321710a361ea883a85030a3414082dc82df00140b780a29f2f0b2c618c1f3058609545f4c33504a12c4e24b868723161a1c80c91b709892c262698734952b133425743f387a60fca540c7730f5528ce0088f969437) (ReplayFast.packedGroup 6 0x3542f883c703ae1d3c41687b90ffa06844d7804108220f6419d89bd0c461b340308b370e361bc219dc1e103c617c42f5868b09be26d20d0c1e103c609f44df81e711fa07944a783c70782188431289bd134a1a3401f82a30342421c4d5430d83c207940f1894f0a2e14644d786211379084e0ef81e101b205940b181e304fa26fc1ae872b03ce23f40f2894f01aa075c2e68489092626cc4d786610cca18844e089a9137a0e0c14d831d2065077e06c80d503ce07840eb81e3078217ac4a981df135a2444109830d25460c7419d85cd092a122452e8a550cc2199438789c1144e2a741c4829b06ce40ca19dc0d912a60c349518519063a084c0f081e303be26b42bd81e7122203540eb85131382168c3a785d9112a424c3c3833b0e2e0e9c38986fd14a200fc3128a188a27084c06c8953061a4a8c28c81e103c6077c4d6857b03ae20042ec878721260c740f389110a26295433b866304fa289c54e829b01621a2c38980db14ae1e94528467783c2077c10980d912a60c34951851903c626b42bd81d710021d3c42a8a5d254a19da37ec78721261bf2400c1df03c203642d08a550a27198419dc1df254a078452e80d912a60c3495181e3135a15ec0f3891101aa09f48598a9d10aa2134860888310061a2c34686350c6e295c5188a531002288a186c21303c2077c06c81e313e20c3419d859f0b46296435589c0842707840ef83c10bd61cac109430d83c2077c06c89530a26145c52b8a510f4a188495281e114ba27c40f389110c4e286401f80df21820c323d2c1e103ce24440f189ad0bea17ac03b807b0f4a294a4f8c1e103ce2444449c495092629743108a50867703640f081e303be26b42bd81e71222254c0eb874f0fce176444587b91fee424c3c3833b14ba188c3108a1914a20a8c18c8712867703640f081e303be26b42bd81e71222254c06a83c10bea17ac33882a70e1e2a7440186350c6e294c511833b14ae20045188315216e1c4c03b87a514a120060f081e712220f1c1e0880100ee037c01f82df03ea2862400c3c10bea17ac1e5827908d618140fa83e50c590cee0f081e71222078c4d683c1079603ec3488801146201dc13c81e903ea286401f83190451084e3878a6083bf079c0f180d902c224040ef89f5092a0a9c0f0833b1382084c2d280d50ed71c5c5b988928d8b0f042f5922683bf07840f1833b13821ca410981e701b2058448085a512a603540f2827d0e2e2a743788895112e15e462a86c52546188c31081df13851b160f381e31202075c18e85190e9e1c04244873b13da0a6c33289d08677084c0f381e301b2058448085a501aa17c41e381e103ae0cec4fa86630cc209f44e889ed01921dac54e829b015a12245bf8b870e561c6c5c286cd25461b0c36291368677078c06c816112a603542f883c703c2079419d92a30b4e1aac4f18137021a2efc38d86cc8677079c0f1816112021254153872f0b4a254c0eb851906761dae0f183c10bd615e438789f886771d3c186c8550ced084e0f381e301b20584480895301aa07841d3838b035a06a41c38385138227444f186630b4e27d495184950a0e00d401f874313861ecc109821118261c6c40a40d983c2078c06c8a5b06762b84186838b070e27043318a98861b078c06c89f303c2296c19d8ae104fa45641b3858503ca262c1868ae30a320c743b581e7127203540eb89f1138216c438b8895112e1d3c39d84890536284656d8665153127c60f3893903c2296c0eb86630cc22a6456d829b0b5e12243b047f98b6245ba19dc1e501b2262c1868ae30ed6078c4f981e71272078452d81d7078217ac50881b1854e146418e83670ff206c40d781ab07624304858833a8ff30d9c2c28495054e146418e87610bb206b40d490930ff2063404a430d8ed603640f2898b03c627cc0f3893903c2296c06a85f1078e075c1e085eb061a0c641898a851592188c2d38ae11382125438786cd0c4e456434d8ad10b0a145c829476b81b2078452d81e3078217ac3958a10861b036456f8a13061a07944c581e313e6079c49c81e114b603540eb83c10bd60f2c1d887e115fa430449e88830ed62b444f88a85007e1c3c8ac86210b0a200c1148ae103d2125431b80df151e01dc13c49f181b22b7c509830d13e12b7e0f08a5b03c60e2c1c289c10b4e2b22509c1e301b227cc0f08a5b078217ac1b38a118e1e45624f8c1e51316078c4f981e71272075c1d8893d0c4e2b4249ed0b12182145c389430d83ce24e415182a7150a188c57040d981aa079c0f081d703c6259c06c815f06b6245c18685cb0baa143c28b851914de299453987b70d562704438888f0e760a8c1538a1d0c4a29c2447c1e10632189c50e48718be20f1c44b88258e2a1a6c36646ab8be20f1c35586cc8f6f07840f1837d0706292c2f0c5a713810c360f080d902be079c48b835b12ce03541e381d703c60f041868a1d007e0a8c18c85e113822094538872f092a187c1be8a4b0b4e29cc3db90b501be03e43b38a3d0ed6421c0d047b786320a8c01f81e103c60f041e5807700f20634511814d04f21e0c0f487b70341187e18c82a3007e0ec427990c10c3d20960f381e1122e075c330866314d203245148489142e0dfc583929c8bc3259c18c81e703c2057c48b82a3007e0d6c0eb8729070613cc39d83b1031a225c86080df0b9a)) (q (ReplayFast.packedGroup 6 0x2d040688079140627ac05886cf0daa1c3450240b1816203640f081e30306035410981a103ce09540508b4101a201e450185a513d62f6412d83c10bd62f740dd9227015e093433389fe81a307840f1818301aa03640f38213034224d44a180d103ce0f042f586cf0daa1c344a340d183c2078c0c180d501a20f042f5833e807703440f081e3030603545ec821317a6068405881e709e62f043e28b4100762f7437986f70c8621143ae880d084e020c23681e703c202bc5b2806d018900ee0f081e30306035406c821303422f4c1e383c107960ee401d83d711ba15045eb403b83c2078c0c180d50426068406880d909e62f0401d85eb07821b3c38681fb15222a1c0fb85fe83f707840f1818301aa0cea01dc0d503c2078c0c1821303ce1f145a080d901a206841e085eb03ca1a3c01d81fb1312266431b833f97ba1c3c37941fb8b5600fc0098b1c807708740f381e303ca241447c891f010603e43ac89250e7a07ec01d833e8d1f03540f081e303062e3231bc3c10bd6079436786d50e1a266a2d5c21d03ce079401f833e89e7036406881e103c6060c06a8bd9042606840588b0d03ce075c1e085eb03ca07a438786f317ba1be43218ad7140a251c4cd8a91108a211c1c0835b252e1fd43a48bc907be418c0f78517063213ca246c28b042d0cfe02c8b1c81b3078c2fa85eb0426119c230801903ce019c04d825503c2060c06a8bd90f8a2f0406881a107821c3c3798bdd0df2190c423874920c62e32068c1e103c6060c06a821303422f4c5ec83c703ce0f042fa85eb07960ee406886830d0a1c345ee8bc717ae1be42a08aed08ce1f145e082d7158503460f081e3030603541098bd3034202c42f883c7078217d42f583cb07722f6c19f86cf244e1a1c36e86cd17ae036423385ab01a21234576857b140903465ec86ff01a116ae2d285ab201103465ec8701178e0ee41e083c707962f5c2f881e703c617ac31b80d116821f140508bc105ae4a5c1668bc909aa132c5574637878e079c1e089450d1a0b6449240d181a22b540dd80af084e02a47d840d1961a0f1c0eb83c10d861a34068860f154a2f0c16b828b0492094a068c38101a112360d08b0d03ce075c0f185f50bd612345a0846715ae2814577894707020d6c36180d181a21f641a2448d978e0f1c0f381e307821f140338bc105ae094c93b82cd0cce2d9455980af125d0cfe0f081e3030603545ed821303422f642f885e3078e079c1e085f50bd60ee43868bdd0e4a1b3437c833f15e2119c3e28bc1178e0b5c246433f83c2078c0c180d517b21be419f86d70d3a2ba219fc1e103c6060c06a8bd90df21a7457c430d84aa0942109d13d03c2078c0c180d503670a2c0d941a197a62f640f381e3086a4a5421e80a10f8a4a5c5e440b184fa02c206cc06704a60a2c19f40c9863a146482d40b18342036410980c9016207840f1818301aa2f642f883c70e362f6c37985f90d0e1b341ad867103ce07840f2862b0c5218dc1868a7312d2290448c857b01f242cc88f81928c6f0f1c1e082d7045e0cfe3078bc2861b079c0f081e5061a29d448d896b148642cc07c88550f321a3a186c5f103c217ac31a868d0d1628d480f8a3881b3084c06480b10ce207840f1818301aa2f642f883c70e3609f453086f30c6e17e450f86cd14be1a3406c8a3084271b1406441df83be1b543698a7683bf298c52d40c983c2078c0c180d517ba2f6437c81e103c6060c06a8bdd0bd60f0438680b1034229d453086d706b629fc06481df067e2f1a0efc1e103ce084c48d40c983ca07844b58313063a293c2d38a7c816303540f081e30306079c1e085eb01621c345ee80c90e2629d4530891b0dae29fc3318661061a077c516471383c202c406a81e303062f7419dc6f917b1032652e8a710daa29ea058c6c5016207841e085eb01921c4c186c1e10cc209f453640c98e3607842f883c707821b3419d866114d61a3416c8a36816303540f081e303060c34362846d03ce07843b5866301922d9413e891b016228b20efc0c903bd1dae2f583c103c21c4e3878a7a8cef018c4aa430d8dee1bc423680d503c2078c0c185f1078e079c38d8bdb178e1b341868b650192198c14b8bc3102a0bb4526430d878e07841e0830d0676198c515868d05b2289219dc3c703c20f0453c868d05b228fa186c3c703ce07841e080b112321a3416c890e834303540f081e30306079c4d689b911fa06844dd827d137e1b545ee86f10cc6198418641a183c607840d0827d137d0c364d480c91366077e0588b64834319c40f081e3137226b40c180d517b217c41e386f70daa18dc5ee89a70de21c6c37985f90d9a26f434689ab01b31cc431540d583ce07840f180d501b2077c0b2816311fa06844dd82a7092a0c3419d89c107061daa19dc30d03c603640ef816503ce07840b188fd034226ec24a872f03ae0f042f58513216621543a785790675144e0f181e103ca253c2878519136e1aac4de430d83c603640ef816302ca07841e085eb061a0d7419dc70f137d0c360ef80d902ca058c0f081e30b4627042d089b30cce26a41bf81e5129e167c4db86ab137a0c740f388fd034226ec109c495054e075c7fa41a181b2077c0b1816503c2078c0d085a30b42270433089b2834303640ef816502c60c3410981e103c609f44df85790e56079c47e81e5129e) (q (ReplayFast.packedGroup 6 0x27cc0f089b9070207944ad81e7121606cc01d863303ae175c2e8848f092a12248b38849141219343248801139a0524381888d0e760c6418e89c70323188c3dc4149836607840f186d301b719844e040d7836600ec31981e703c205244b3815f122e097c1428191074a0d041bf87b70f72146406d8801229e200c4438889111a1e043a6833b029a1bf40a5818d09121d8c06b433b836605240af81e103ce245c4b3825f050a06441d2803b0c660d0406d914f1002200c445893d14ca2224428803f143a189433c884881b706cc0a4896702be097c14281910f6e1ee428c81e103c60e0c4e0837f1452079c48b835b007618cc0eb86631092125419d8a230caa299c03d85830892215486088130e9e036c22384730cce29a2224c1e703c219e448b433b892a01e412e87bd109a19d2142c1e703c206cc0a4815f122e00ec0f1872f0e56212453a86490c96299c050807b1609097e0f381e1036605240af891705360a9c51488490cc6079c0f081b30292057c48b82a7109200ec0f1829f14461934533807b0c96200437881df07922d720c8c1e1036605240af835b12ce075c0f183c10bd606442e5850f0a32145c53787b914ca1aac44789c10e7621c4367870b253506460f081b30292057c4b3803b0c66078c0c88313063a0c5452587b9147a169c4e081b11002453c94d88031116097c2d48a6f0d5e16b212fc1e703c206cc0a4815f122e075c3a78495067621220d8c5f1078217ac47892710e1506460f381e1036605240af891706b6259c01d863303ae078c39c873b0fc20ec43df881110a222347fb893d0322187c0d8825f0ec2453c2c191670c920cfc424425f836605240af81e103ce245c1ad803b0c66172433a884904be200438181df0cc2198c50b8a6884bf079c0f081b30292057c48b835b12ce00ec31981e30c9619245118a6700f2097c25c927f089106c60eb814906b61f840c8873910a21d340f381e10366057c48b803b0c66078c06d807900f6288c8b3864d042621220c8c1e703c206cc0a4815f122e0d6c01d863303c6123c24a9167109219345118079234505260f2898b11ae00ec2f8814906260c743d291ab0f71052601d83c10bd606c4572870b03ca262c46b85f1029203ec56e84df09b2181c7ee414983ce24e43cb8a8f053e06440f2898b0366075c0a485d50b9e146425c87b90f322b7c1d84149878217ac0d88ae50e16079c49c8797151e01e414f81e51316235c0d985f103c2078c4218ad1029217442c1857f216a459c56e803f07ca14d4542414983ce24e40f2898b0f2e2a3c4218ad100f20a7c0c881e114b606cc0eb84b9214e1e543cc803f0f022a140a4862703521ee439683b0836306c43dc868b15ba1a3455481e513160c7414281e712721e5c5478079053e06440d9803b0c6617c41e383c10bd60b7c26f81e907ca097c568893d0f8106c60f389390f2e2a3c14f81b115c21cac0c881e5131606cc0eb8adf0c4618845428ad1063224f41d8428583ce24e43cb8a8f053e06c4570807903ca262c0f18ad3014220543dc86230c420a14542481583ce24e42478797151e01e414f85f1078e0f042f5868d0d162aa456e82df09be07a41ec90368f2f079c49c83c707822374400879705460a9c5428ae10c461ee4346907f15511e5e46e880103ce24e40f08a5b007606c4570864d15a6123c03d87970e9a036c05680af14211e5e0f389390076237440081b115c21934569807b03ca262c1e383c10f2e42dc16c8aa883631614395819103ce24e40f2898b03c2296c0d9803b0c66075c0f181b1092a1ee456f867910aa215c42890c10e7620541898a850f4a189c2d38ad11382145c2d8883091bb06440f3893903ca262c01d864b0caa2b84569807b0b0623743cb8197120a03e45544905878e0f0416c48dd83ce24e424a82a7007618cc398c8510ce906460d981e7127207944c5803b07560d8c0c8835f06ce2a3c5548ae50c962b8446e803f0e622a1246ec1e71272125401d863301be430442a8674912b078c0f3890b13e606cc01d829f054e272c325884983c2078c507815f14e1205601f831901be064439d47b983661ee45714801836607840f191828fdf0e0c38a47db8be20f1c1e085eb01f603e416c84d9154d1f667de876f00011f4e0af89e08f7307840f187d28f4b06cc0f081e3159229140b089e2836706cc36187a48e8b0b343a284ac8f4b07840f1818300991e1e0f081e5000a04ca3b5c06908611c4e300867b0c511c3633386c48c9f193c5a446ff8cce1bc2362c6010cf6405427986dd0cad1b0e38d927085af1f6c44641b383c2078c0c181b305ae2f0a0d9c03b0bc60ee40d98725051613ca16bc1b303c2078c0c1860f17b506ce0f081e3030606cc16b469d88e23f8a347c1e703c229a44a480ad153d0b5e0f081e303062f7401d825300160934135806d16ca44f45e983c707820f2c1dc82d70a822f5c31bc68520290b5e0f081e303062f041e381e707822f1c16b82cd147a24b40568a968b571c94279c67b0cd50cfe15384951fe6084a19dc67b0075096e2408ffe84270a9c33a41fb854e125442441bb8a3231da0d0c06908b610c206cc131175503561ea85fe81a3079c0f2824100b102c601a8742806f2f242f885f50fde107c01b403b807603640f081e30306035410981a103ce0f042f582550142) (ReplayFast.packedGroup 6 0x22bc31983c10bd621344418803153a1c2c327870c81af02bc0d9803b0c66079c0f081d703c6079406b81610af6058c488895f14be051c313862314a2224c52e92a50a2e1cbc33c8855127a1d3c18985a30bc21e920a3c0af0366035c0b081e102c628640d980af01ae058c0f281e102c2257c0f38911007e0a8c52f88af007618cc2f883c703c61b34449814701be01dc03c807b1446294c32a8961153a1a9435486a70d06077c8a08137177d051e0f081e7122217c444981e512be00fc15185eb0ece43043c087fd10aa20bc33a8a5714ba188452885172109035e05781b3007618cc0f381e30322035c0a489531202051c0a68495092627d431089e8829b079c0f18901138600fc151814d01b9051e0f381e31202270c01f82a3063207844d683c70c66075c1e081a7035a19ec4fa872f0cf20cfc42a88572162420c0a3822903d20b4416f89d6829b079c0f18901138600fc15181e1135a16942f881d70bd607943b390c121261ff442a867513ea188403089e91606145c20885d907b215d426f89ee829302bc0a4869b036600ec0f081e302ca06ac4d2814d0cf626ea0a6c1e103ca078c0d980af02ca253c0f388fd007e0a8c18c803b0c66075c39784950cf2212c42a88572062430484180dd01be08a4113802907761cf43b98759029a144c4e086d70fdd053685883190e9e05342bb85751f7a07ac04240d7836602bc0c8803b0c66035c31381bb03ce07840eb81e312a624044d689f513d2169439782a7092a19e428b804110aa43043ee874f01ba10442bb8575015241320ddc0af036600ec31981e703c2075c0f181e502ca23f44a789bb135e1cbc15384950cf2145c020885510a243043ee80dd081e104401587470fee06ac418857720ed06ae05781b303c2078c2d1859f13821aac4db419183c2078c9518165137905262f883c70d99035e0f180d70c4627da06bc0af036607840f181650c4626f2057c1b303ce078c06b89f3121602bc15182a7138e21240c880d7015e06cc0f189f303ce242c153884903560a8c4e3829b13aa0eb40f089b903ca256c1dc85190292052c084810d0fd6279a0a4c0d7015e225440081e303ce242c14f89cb007606cc4f982a7109219345018581091e0eac1d781e1137218cc0eb877f0f02220c41687030b5e052450441b1834e06bc854814a8357078c0f3890b0546271c0f2895b008218944fe40af83c2078c06b89b903ca256c0f3890b13e606cc1e383c1037606ac0d380ad015e27545048667050a0ea41ac8357139627840d887b90a3207d40a5803f20fe271a0fac1e301ae06ac0f089b903ce242c05689d5015e282433389f3036627040fa81af070245a43be428583c2078c0d980d7037606ac4dc81e7121602b44ea80af1412199c4e0872903ea06bc0d389f3070207944ad85f1078e075c179833b0f720a1439f903110490cee28c831d15fd0bce0fa81e301ae07844dc81e7121606ac0d981af037627cc1c081e512b622ac0eb803f0082271c4fe86270f721cb418e873f2062097c38b833b138107d60dd83c10bd607d20d5c1bb078217ac0d581f58d9e1c2a0d5c1e301ae27cc0f2895b03ce242c0d58033007e00d44e387430f5a0bcc1ac8357139607bc4f087df03ea0fa45b342f383ca078c06b895b0376079c48581ab007e271c02089fd0c4e1ee418e872d13e607844dc83811156075c1d887a304be0bcc19dc6dd23350bce0f180d713e607844dc838103ca256c0d983c703ae0ee44e092710b6206f461f810905e5097e1e085eb0e1506ae2f883c703560d040f181e701ae242c12f81e1137207944ad83c70772141c084810d05e70c244f341ab83c6079c06b890b04be03743b29031218227cc0f089b9070207944ad81b30d360bcc3dc8507021a043c0d589e7141a1c5435a89c085e706ec0f180d713e607844dc8381115600ec0eb828505e60ec41ac83571396278432881b10d4a17fa179c1e301ae27cc45581b3007607843978729162221244e086dd0c8a17fa142c1e503c6035c4ad8313062a279c4f085a7036106ee12f81e301ae27cc0d981e113720e040f3890b100206ec2e485810afa459c505828505e62704378833b074a03743b2835b206244ca1d2c1e503c6256c0f3890b008200d44fe8fef07ca30d21adc1e301ae27cc400835d0e5607844dc838103ca256c2f883c703ae43041d8831d06831b343dc433b81ae078c0f089b903ce242c0578a09015a27540d982f3138206ec142825f13e600ec31986650ff2446442442f383c6078406b89b903ce242c19d8a0905e602b433389d485e7035c0f18801037615f450581e1036616048b385c913e60d74395825f13720e040f2895b03ce242c0eb82f28677078c06b8801037615f450581e1036616048b385c913e60d74395825f13720e040f2895b03ce242c0eb80af05e730fc4f385a70f720c7439c874d01ba00cc02087e313f90a1637d88008377078c06b89f310020d74395825f03c226e41c081e512b6079c48581b303ae0a1436989c10292282405785af187e06ec4f385a70f71052636785e3077207840f181b31002035c4f986d313821c94455803b02920bcc3529014850b078c06b89f306ba1cac0f089b9070207944ad81b3007618cc2f883c703ae1c0c440888d20621cec189831d13ce1ee42d389c10b62209212fc1e301ae))))) (q (q (q (ReplayFast.packedGroup 6 0x93a224c81d095d104626584ed095a180440d88171aee20d443c87a71f4a20cc37c83e107c61a4c31f84070c721b0433890ab03dd0cee0ee833a8193077406443ef8b0620e21f2c0651f950ec60ee8a9a875f4a4c89e43ad87a648721d5c38f23fd0e9e1e98768874b476c10d414d892e05320b7c00902dd0e8e18a91a487170a1c10b40e981de03a21c4c603232908ae13f822a870700448b040958a3202521c0c02b24a90dfe20b8b0886b747c4152434180da47320bcc1e102f10cfe03691ca862718148ea42f38d063fea16fc68323650b46145866e854f161440140d78c12035a151c37724f50a6e0369276850b1824933425f873e3fc2114c39f24ad089e8e792468427147c8d441fb8c0e40820fac07122bd077e198919c83af0e4c91640578a56015a0ddc60b2219024e2c980928367166439941b1865a05620d6c075086106ae1f18435088a33143b5909f1ac506a633d862a83230b340f8414d8bce17b424c84d907dd05262b885db0add051e181821a81bf162c38540dd86520b6206dc36f0dc21c2a06bc01704ea0802057c49d01da42240754095863a1b1a01dc1e103c600ec31981b3015e02540b1816501ba270406d80d70b9217342d089b301be26fc1ae8703111221440f181e703c223f433082131375037e0f081e3036603744e080af012a05940b1803b01b6035c29e81e711fa229412f86dd0c9e17fc4d886511446028403e913f16a5036e1e085eb0d9e1c2c4e740d783c2078c0d980dd1382035c057809502c607940b2894f0a32079c47e872d007618cc0eb80df07460dfc4d4814701b626fc381888b0e9e125433189ba81b700ec06b872d036602bc04a816302ca07840f281e3129e146406f83a301ba27040a3814d0f860e9c0f388fd0c66075c06d883110a206444d881a90292288a0d4c07d04b9064606d863303c2078c0c8414783c2078c45283c10bd615e42bb89bf1362193c38540df83c2078c0d980d7015e02540b181e502ca253c28c81e711fa1cb401d863301be215c0a38a2306b20a7c0a685d10af215dc4df89b10323192433a89ba829b223431981e103ae078c2ec870301b626fa0a3c1e303ce078447e81d7028e17642478495136219344dd414783c2078c0a640df81ae06cc057809502c607840f281e302ca253c18e81e711fa1cb401d81d7028e288c06f814d8af215dc4df86551361037e0d981e303c202bc04a816503ae035c396816303ce23f40f2894f063a051c5118519007618cc06f89bf0293192c0fd89ba828f0d6414f873a81bf035c0d980af012a058c0f081e503c605944a7831d0a32079c47e872d007618cc0eb835d0e061cec44582a7053e1d3c4dd8a23091e19344d840dd81ae06cc057809502c607840f281e302ca253c18e851903ce23f4396803b0c66075c36b85a3070603744df857906ba1c0c445888d0e9e1cec2478495053e26c44dd864d1445037604a8383015e168c36b80d70366058c0f081e503c605944a7831d03ce23f4396803b03ae03742bb89b10c9219544dd8a23054e0d6481940dd807606cc057809502c6059406d83830b461b5c06b81e103ca078c4a785190e5a075c3f2903108e9036e0f181e703c223f42478495136219244dd409583ce078c05781b3012a05844808953078217ac06f85790aee15d42998a9d13de1c2c06d803f028e270a06dc03b036602bc04a816103c6079c48080db13ea125415380d712a60c7428c863301ba069c0a587310f05051e0f189eb114e079c4808041006a27a47f7919b07ca1a1c61640dd83ce078c4808495054e037486088550cf1037e0f381e3015e06cc04a81611202036c4fa85a501ae254c28c872d007618cc0eb81fa81b7079c0f180af036602540b089010b4a035c4a9831d0a321cb401d81e103ae064406d89c3028e17643a79093111605344e4829f01be27ac3248149153a2734368876113820e1c33189d0829b078c1e383c10c962a74346907f13ad037e0f381e312020a7c03e80df008218944f44149832218cc0f1864d0c9227343818a9c828f02bc0d9809502c2078c0f3890101ae254c18e872d00760784247848913d627b432689c90cc20a7c4e0838b0292051a06dc03b036602bc0b0819103ce078c48085a501ae254c18e85190e5a07840eb814d091e12244f589ed0c922a740d486d101b506a60b081e303ce24040eb89530b4a06440a6848f13d6192454e864d139a00fc1518633028e1c0c0d488870f02052a0c8c1e30af215dc54e864913d5053601f82a30362176484980dc828f079c0f189010c66075c2e8848f13d6193432489cd153a1cec4468702812b07840f38911036600ec0f18147254a0a7c14d8a23144e1934529848f0cc602520a3c0af03c2078c4d6857b03ce244406b81b312a60c74396803b0c66075c0a389c10292025424784950912294c52e8a550c9a19243328a23153a289c1b18703071243ea04ac1b3015e07840f189c10292168c4d6857b01ae254c28c872d007618cc2f885e3078e075c1e085eb077207943a7888b10062a7438592710dea1a1c3ed809502120c24281914082930f042f586cf0e164a620a3c0af03c2078c4d6857b03ce244406b81b312a61464396803b0c66075c0a3867b03f629720a3c1b3015e00ec0f085cd0c66051c33a867b14b9051e0f085a114aa14fc0f189ad0af6) (ReplayFast.packedGroup 6 0x1e563f88401220106ae2fc8d25059e06ac6b1909f0fee1fcc3e8883705821a6434b82e10df21b0438b8d6a8357349416785f90a2635ac37c869910be21843fa87d103560b0c2b083431a951df612a8335227d1da60aa813d12f91d9e3a487d10d3d1d9614583a48c37427c21e87f70c36426a3b0c6650cb91cee16682d31a511cce166869e8c3b0c0c10c861d0d75186e3e885088a6b1c6c29a413f8822186c09f86011b461ccc6cf909f0fee1d2469880670e751d3e37c82c10e9b2cc434c473380d2365c3008da30c1a36941ec8d3109b60b4c39d87ad0f561fd441b873312461bf46d3473ba0c609548f547339b2e0f8c1f08435080e0fe4206876b156a319c93e80110472148402f47178e361ae238ac54308511ad63d687cf0d3f14240f846318fe63f34927459d886a1dac29884af103e205c31d914886330b34256874503bf205c3d38fa503e618ec1f141918fea3f3c35a413f8822186c1ec84db027e18040ef8d2f1a5a34cc306909f1a6a1fdc3f987491f9a493c69183031a52086410e819083bf180416981df063236546cc8d7f087a1cc484d87c70a13087487a82c086330b4c30686d10e921f44897821d04320b84181831883bf0b4c30081df1b2a36646a1843d161e1cc456c87f70f8e1ddc0828d7f022a0b020efc2d30da21d2483182550a121b443bb8107031604143068ad9095a10d42c1881701423e9441983e10d2e0fdc24583b11562167424e8484827f104430d8601027e077c696860d1a6a1786145814683bf01a410382d303be17847d2873107c20fe46cc45e18f8e205c2578531086210d41f1909b0fe6087441b82190d2e0b84181869f06330b046c341df85a62b642568435102e1dac3b787a71f4a20cc2f08531020e0414897906307c243ac34b8b8116fa36140228319053a0d8c7e98ae706fa1ec209fc069027e34b469184ed095a205c7d283e307c210d4203840d085e077c62d413f87b2136c09f41df802208e410b805f0cca077c318413f8c0217e4169813f09c21c5438b85091a8635fc39887c705820b8408a86bb03be25f2398cfa50bc20f8a397c81710421e9c394c7d11f2d1c5e6cc84ed1a8d1c5638a8d4309de366a38ac60d09da3522284c6d108061d1a09fc2d30c02108456c84ad156a10d440b85050ed61dbc7d288330bc21a6c93e8107020a0f8434b8d991a8e14242c1813f08121b1c223881110d91c3611c805e8c37186c6b046fd8bf20c0c38d82190c3a1ae230dcd6507b2136c30d46ab89120f8a30dc6ab0c36349236ec71b0a1d186e3068d690da21f4430d8d5c8daf1be450d461b8bf20b3c55a82c107f20b84555861b0d751b4641087f70d6b12b41fc83e08d5f0a2c8f446ab89c212b440b8fa507c2101c2068c5d250a4172353c40d07c11a9636086968cf3161c2c784308ceb1d1c41088528ca31a7c34b463f89a22d7a208c63f08221942330c2cd21d119466b8864f8c1e366a31fc4110c7d192e0798d228c9301a423b844f085d19162688d348c7f1844312463984aa4842312c60d1af117562af91af16263ffa208c6010821169e03382f30b0248dc16f44118b4e10446b085cb0ba9187e2a18fb28bab36542ea861f1b310afe12a8be9057d187e84f87f70fa210f430f8d7e8bab17546bb4623805a188605284dc8c3f0b3484d820905811376166915c89b713742f284da8bc30b4c3d3883320c618ec87545a78c02104494386110b4d175e2fc87cd106e175a2ecc6f90c85169e6bb8d730b4e17562fc909f0fee1fcc3e888370baa35ec38d8d6d059a175e34c86970dee1b0437786b9066a0b8415f45d59246349a2e8c8370f55173e2a085cda13e10f42d2d0d50fe110462d284110bf217342898d968b9b35840578d7f059a168c2e5c4d11a59168e6ce85a31b3117260528fb48b4b18442d245af866a09ec12945ad89c20b8436086ba8b53134469245a5882217e46ad8d750a2616942d3c4d11a4d144e38d85128b4b35b416680af1af635dc2d1c6f90d32217c42d88610fea20d443c874907c618fc31c81f2882310442d3871b1afe3584265850f0aa2168c19a85310b49169e20880691afe02bc6b084cb0b4d02be034847308b60f2488a9123034209c4057838f02fa0d54332836f0cb9169e2d38531086210d41f18d9d1b321fcc16686f9106e43aa2d3cd9d131a3662287c1a10a1d104630884108b4b0b347e8456f8792445489182710cca49aa29ac0690b0217e428785310aa212bc2d18821066a0d3c3e882c505ba0b8436586b88a1f01a42fc850f086105ce2068223213102be22d83c9224606841388535015e0e3c0b98354882301a423985f91ab635b426582cd0ade0b3426585fb0a7e35342088d3d009e317c20683e10fee1fcc3e88fcd106e3ed425786d50d31168e2fc913f079230222d0c25515d5160613691e08afb11641e845758ad600ea2b8c2cd0a7d15be6bd871b0ade0bcc35c84e10d8212b48be86968adf0b345b482e124522a2c16082550f9e47847e782dd095a0bec2768d3c8a7f0d0c2a28fd08a7b1344698451380d2144a29ac3bf06d60db4057c0690bf610bc05780a08a27157c8d781a10a1f11648454507885e3ffc21a85312391140e41a87f089731d1c4109252891314c424444958996123e01784ed1f6d122621a843088eb041c831818b04aa028a239c2630506)) (q (ReplayFast.packedGroup 6 0x164203821d21211ea638882d0897f0a2c12944bd8f5219020b8c17100ee24b213bc4ed20c905c603b8411024a17e40b88455097e09dc25e8513136d09de03b8411024a05c422a8d5f18c61cec0128d2b1afa12a4267827701e226ac6a844bf80ee1044092817108aa357c39d845b1b1e116421a80050012364c37c84bf106212f412a80f504a2463c41c8355077e222a25fc077082204940b8845508b6363c6c986f908b21c1c69582db0952237439d84db22c505c600280090ed610bc25f849d01da46241df8171114d26a61818218914b002461844bf800a002425f809f013a0ddc452499b80124942496c4110c06362225ac23921e904960048125096a038425f817704b5210e16984cf13351f0e167810482ef00242168177018912fe00280090ed605c404e44b5824a03d403b88dd096a34b46cb891b082211546c444b5824a03d4078860304ef01dc25e841111ba35f46958d41099e13b49278ae71f9e0bac13b8d6e824b01dc09284b51ac22dc469684111b12115425f891b1b2d049600485f901c224b409280f7135207943e18fff08fe49cc2be47c3885a247a25ac603096912fe89d84550ed616dc0028842896b26b403b84bd01e612d42088d2a897b01dc2088d8c896b26b44d7873b05b601dc07b84111afa35040178d5116de17e43008d8f096a13244da87c3097e12f44dbc60d1b211f0e6c78b6f0aae157c216857d1b261f0c20e86f9155a0fdc55949b580121dac8d785311b260d0c42b82c3096f1f4443f44b59aa2350400289b508b212dc4db84b509be20942918527039e017c3fc89bb843a1faa4dbd199156d12de6c7855f096d26d66c780090ed646bc25bc4b71b261f0c4d9c6f9157926be03b80051aca2d9c2088d5f08aa1dac2ab88438a9612dc42183d1083246da4d6c077095203dc0928411135a180c69549ad80ee12a407b81250822237430184a901ee049439d8d7d16de3544267853f1b2626ac0188d6f0f473fb43d149ab8e8e466441084ae824b0024070892d135207940928151018a11fc2be49a9800a44e2496c0e1000a00243b5892d235916962a1843d0b4a2c3a4d2caf5225d266e0828a81225d266612a8910931b10348eb498b9bba38e464889491dd1262601784ed0ce925fe20684cb0c61252620684cd0c6318c41f0490f805e1d1a1f3c90f0bb6177c2ee91ad12920f9c300846092930384002894892ef1034926496b899625a62a1844892cf150c4afc4cf0891256e20287470ff5251600489450b8a07441c880c104a5254e2768afa92930e0c0d8c1b100b9251600480e10449250e16984d1020a24f692583e28a5714ac02c493989a2413248fc009123d24d68a287f0925f1844791492d8b1a0272492c6111e79247e070890f0b760312487c009121d246e267876b0a6212bc40b876f0f4e11d6002800905a611d248cd06b01292446148824e921f03847d180c507360742482c2710e6d240624085078012141a478c6031b19237603b84110c06357a457c4cf091d229682a80991149229e82a808f114b16343b5452b82aa0564295805c912b146c26b48938bb61794280488f8136027c2cb9054911b00b47d8488b81362d44051488983c6079c04d46198f9e3ed210ac393042a18643354887805e1d0a440c237042921c62a190068fbf15044c347a380d21e8c14387de90af1be436c483183e61f6e32187a9906a1ea23dbc5f90e2d19167e284ac88230b6c208454d8c22366a284c6111ac11046208854d027d09de39d87ad0f9e142413b45a9814a0b0a2d1c40d1fdd153e3a38fef101e0fdc213454d8f6e16a432288310e7614f426485f910e2131431f85a30bce462c2a7854d0b1a019c2fd90ed001e215c008918f0fb5168e41884c90bf214f443884c30e76131431f888100ce43b442b8251049e463c1a385a2910316d431f856d00ce43b43ef8857231d21c6322863f10db43b4426485784aa09b41318a1505ba0b84428c2870435213600487b9051611cc10d825310970e3416e457d889e15f2424c2390431210e034844f085e127404e9153013d20c62688d288f6f18fc3db44bd80d212f427b843108b220c2322c6450c1a172a29ec4cb0a791f4e42187d31356058c51e47d382ca1f4a421c9d715520584518483986da4152371c6e31071197632e80a306de492241cc36f0e1520c6034882f9ffe49b48da482d85820454082480390060b72412c5db0bba137a40ac5e70bda137a409c71b0dd9200e17c8235043120063fb83e08ffb2a8c517810f12ed1fe63de8a3b021a25fa3f7c2d31a591ef608d811512b906ae26181ab098d1e660ab897c8c370e6c0ea42778e7607c20d5c58709bd04fe3008277082204fc0d5873b0f7a1e643f7861b1b2a18346d047ef9afe18346c3458180ce16023f5c1f10fc3452c3d547df8b0208cc16e47db8fb60efc13f90a08fb703b416e826d01411ef603387bc8f87162c38347c18316028a3dfc48505a11ef611990ed23760bfc39d87b905ba2ddc5bf861b16d91ee614591ee8b4709fc16e4277882204fc30085a284e709dc13982dc8b4706ac2d187970f6f01a43d2c28b0f4744f41278217043608dc91491d88b471cec87680690bf20a2c28982170436168c10e823905fe426417b840d16291e666cc860d1b511e5e5c2860d16e106ae6b0860d1ad218046b381ab1ab9) (q (ReplayFast.packedGroup 6 0x27bc3088a1e94eb0b3450d80af001229dc37e89b50c02218468f8cd7124627bc69086e9199918e60178a7514da18e43018df70c0200047a787a7149d29f62e281d094f709647ce4a778c06344253ac02f0c7229b43a189fd8f5a29dc53a89fd14f318046ff49fd80023e9439e8759000a111412c8fef23ea020c0f7840713fa31ba53bc7ad14e603d46e28a4f0c023a7a539ca1b0e861eb45394a7589a22982539cdfd149e18047b34a718c22295e698886d1bdd18e653680af143629c40178cd305a618e43088a5694e3338c07a8d0a94db221c37e4a6b886a46ba534cd5510da3a3a513c02b0062289a533c02b0062297a50dc60314a6286c60b86110f4a3c42529c4cb14a52996265924e94c7351c4368e4a94c30b4c3ec4a5f9c8221b469f4a5d888a413252dc86d1b5d295e67b886d199129562668a538da229465258746949f09648314a4d8ede1f1a525c40307fa3f5a522c2cf031a277a0cfc19f06da0ddc1284325a4520c941824a138012284a1e6c29b052212041e64a439cea21b46a54a419baa21b46924a3f888a3fba51ec2cf1f7928ee0188d6710da3b5250dc611143618143018a3b17ca1e947664a3b943618440578a3b145e11145184a3b8c02181476a8bef0f4928c63028603250228c44394a35801241343a384351042434c2184a3188064132517c60516861e9467541f7849e07dc10b4a2d85820cd417082510432095410e81ec945703c46e14a29899e493a513ce4310da350250fccc310da336a50dca1f1435289617091ba943f184430182cd0dfa3f3c4f78191143e34ac4368de8943f133c25684031355064626581909437180c3008a1a8d571334394872f0fee1aac54a4a1b8c22286c50f8a1d17921e947444a23899a1ca43684a1f8c2200240788a23086214c40be8a2503d202bc0048a1f04a609441e09288944b00243978a949447184405785f9001a258450e8a1f80121cbc267924f0f4a390a50ec4cd13e61b4250dc611143603c45c687a51b85286e50e8b991746286c5c44a1d8c2228643d28de8943713b418c4a198996064437e4a17899a1b42509c28b0f72093c10b82b104f102be30180ae942318047a74a0f82da1e343e749f58a46149c1c149eb805e16a248fc009123e3ffa150c2a11fe9270e2068c86914f18446ea465d859a00ac0b8c7430d6902be30280af0cba03d407988a71db63a5c7288df705a600bc0b88639801218e40d3846d0e7a3e747ff878904aa14c4128833502d9229e0b8865d015e27d430889eb13f237a232ec605015e27d40b8865d0c2200ac6f389c31d951976308865d02e300240b888a7122119764fa80f50cba17e40158a0f09a20b3c13e8ed50e8e18344308ed70d32144c37c8ed893eb03cc07a85f9109a0a2c4fa83b9078e086c2898308941f09f46ea492f93de1eb2453c171114e120414880911f5914d622d9115034209c41e4912302de16dc33289af24d615aa057c0af0a6a30b4426892e941710d485640af8c0a02bc29a8bed109a27de3088ed28cbb0014004845b222a09c41e491230cca197237ec2cd114902be05786fc924b10d423a46fd83d21bf40158535124a37f44e1c4d113de41341dd87ad086a1dcc23a492583d209f437e45f38d92270a13ec2cd13ed02be29a8009138e09f488a8481015d09f626d827d189e2134492427d83d20b6c13e884d0c22282a13ecc53174209f42f94a0b9e2e37bc7a089f310c2248a504c5651ffd18e60048638940b0b2c0f84a03806200946504977806225da31ccf9d0c721d8a4ffc2cb1f3927f610e80cd00b927e616589f793de22963d687cf114927d6004884d05161ee41dc90a0938f15947ff85f90aca271a4f9c2cb136926f601580311add26be002800908b21dac2c680a28e531d24394486d801226f237ec00902e21ba40048171114e120414884591ffe032c2dd856a8dd3120414d82911ffe1ba433745358c0a180c4d7886d13e6183430880f10a6a222c267891b05a6116c7558f4f1e4a3df429f86fd1efd14d625484db05b618cc004847313d6246c16984cf13ea27dc7938f1117f214d24fbc84d0dfa30ca4fac6330012467c55e86f91e5230d442649f38c0618445cc884d1bd121b6301860509520024436817101ee12047ff817d053521b643689af176621344ebc6111c8521b64eb886c93e30b2c35a49ef80561d0a4f6c2d31f39275e26789d7249d27ae5f2884d1d9915be3e787ad1f2d02be2b780ae909b2134145900c9337266c7ff49e989da00bc83247a580121e924f3c4a901ed21b63068611135e180c6f48b9910da382a4f1c0e100b12786070809a935f18144d749d7904227360158746935f27343b58531135e00ac3a38821099612ba4eacdb101e237124e8c4cb2099273e266904c939b27344d743dd9b5a03c46e041218c2213b426584ad1f9a20643f9902d07ba101c20680051baa31ac11c82190e1a0b8409d8120939b10d401589cd07f23fba4e6c43522d9272e121805e93930be410d49ad935a39da4e3d11b06a64a424e1c4f905bd27060788dba937f04ec08249bd868226de14491df054926be4d78170936b1d243e888a4935f1204283c4cb0a0d26b60788e3293370a6c148817b0195168e01285a292ef00bc724492d89a2375a46ec13d12ed229e4cd81709117180c3008eec8633132c18c483980b6) (ReplayFast.packedGroup 6 0x37f40798db083bb18cc2bd8095182e18440ee8f108e0313b48b6457b8af600bc496457b8c66184404a80af183a077478a44e7869e094a271c5f9211510e616785a882430d3c1824095812a048421c8605111511be71c80f11cf910e63018633012a0484308860517ca077476640958c0610e404a8a6d024211bc07986011ef511be3008e62887310e404a8a6d024202bc004872f0c02180c7bc8e63099e03c425785431d5510e63bf8095812a29b409086fd0c0610e40798a1b0e8510e60908a270e85102e6d780f31bdd02563018094857f11c42154195945636ba04ac195057e025426782cd024202bc004872f095e150c79080312331025615f80090ade1cbc3ae877501290afe0ca81210c2211ba0cac20708161d743ba880d1f9e02540ca84cf22a20afa0cac121015e381c2a180d390a60ffc2154095859a29b409080090f2a133c394928f095a12bc082810710c2138c273857b0d321a5c38086f90762025418e886510ce21bc4148ff7216215240ca814b0872096406980828f2b371c0788db28eff048430186011c1111be3018de888170b3400487ad0f9e28b47da436788e21d8a15fc121015e3c8443682bf13de362a0eec84d1425076e0ed81dd0201048630089190f2a04841b384d1081611bc3028f0501e638ea237c2cf005e1d1c443800110c21f3c3b786990d2e0b041618107020a0bbc1a1809520ea0a9a205c6051e0a03d4740436791ba1e5409084d105961bf44f987750fea20344308107020a26341f083e30d321a5c0ed858506ce102c21f872b063a221c0a5877f0f02220c7fb9259054e06542378a9291bb1e5409080af11ba134416789f30dfa1fdc3ba898d07c20414203813b0c0202bc0028cc10e1a184479b49198c0224643ca8121143a18144a2496f9496259a4a2c93d1c7603c47408967005628ea49ec4cd091d0b5e16b834492331e5409080af143a237630086051dfd2006266800913e61cbc400856f0fee21849478a95095a10243ba83e30d2e167c2bb83b102091e5609087950c02387407986051b7629b46f047958242132c3ca8495123224f44b48191005600c47e786fd11b924f63008dce923318044e048dd8c0a29023cac0af0c023862325cdcb01e236da2a7c543200a0646265915082430644090843d0a9e13443ca909e83231814090843d24c624b4018802f1482192c37e819114ad04863028120896b11141f3c93d1f790486090815d0c660f64057800907ce119425a82cf05b6067c46e8cf1088a06344ed48dd859e134431980af0dfa1dd43088fbd142633f225ac3e70c66284c46e43e7824202bc25a88dd11e20b6c26884b500ee057405789f30dfa1fdc4f781910c2204fc4c68f35193e03cc1f348f18c223b4246ec0af0c2237b225ac077015e21b420889ef0dfa2fac42642bf85961eb415f8bf714090f9e05783e682431814090416f801209a40b7923e824302bc09084b511ba39f421e854f005600c452148dd815e03d407888dd087a28c46ef8977127123766788efd1bba38e42229112896b048425a82cd11ba286447884d1213e26d43fb48f191e203cc5368daa91e329b447848dd859a02bc37e87750fea064446e44b587b218cc057846501ea03c416684db05b612d421e8aaf099625dc49644b587b2136c1668633015e119425a84d1155e111450c8d1c896b02bc50c8e16824302bc4fe81211cfa370426882cf213e1fdc3f987d1106e0b0434c86970c1a0b8437c86c11d061edc742412193fa01dc1ec80af01ea03c409084d1059e12d484f87f70fe61ddc41b8105020e1a6434b860d0b0a0d9c48c8194896b3bf44c58e3909da25bc57384b51da104860578ddd07ba377c21e802f024123760028ebb01e638ac6e588dd09a232141f081050c22101c09d870d1d190f9e4a283e6857f00243d687cf057e07ca400c4cd0e5220024fec9fd00ee02bc52d802b006200bc20886fd10da1fd47468e23213e03cc2658e8e93fb03d40788a5b12ee132c525492d8e8e09f63fb880f087a109c1fb83de815f1814057827d125a180c76d492d925a02bc4fe80f304fa00bc30286031c6924b630289fd0e861f3c05780f304fa180c6ec8e35059e0b0417082eb23763b32453c335053502be30288a713fa03cc13e80af19da38cc01786011dc624b452e48a78c0a27f4079827d114e00ac0188025005e34ec7188c75145f08e484a4a1f859e0b0a453c60113fa287c000876f01ea09f44538e811bc2134451e48a7943e1d1c3fb827d088a0f8c2688b8f0f4a229a50fc9fd0e861f3c079827d015e336466782cf05820bac5174a1b805600c45344977805e25da4fec60504fa286c5f687a513ed18e67d7808484fb18e413e80f314c6299c50f827d01e618e45318db10e861eb44fe8a4f1ca2181c72c4a6384fa03cc50f863914b600ac018864b14c6180c5134a63806200ac16684d114e618045314a7384b211141fe907294b71d0c37e464b81e6296c325427d943609f45388a1f04fa29ca53ace5701e23a72538c02b00623c5c4368d8294d33c8c4368d8c91e336e40788dcc84fb0b3450f8a1b0dfa1dd413e8a6913de3ef43a184d1006223c443686031e4529a631c8a1b0e8600ac018897701e229a24bbc02b1a8a21b44bb427d943609f45384a1f8c72286c0578a1f1a1603cc66e4a1f8c7202bc53a80f30dfa)))) (q (q (ReplayFast.packedGroup 6 0x3c40798eb285eb38a407a8e6683fb18047344125827e02541ec81251ca630640798f57099a180430284db05b63d6476e851305a61cc47aa84b5102e141c4c588671a122a542568f5d0f5a217c48d859d0a62138483186990d2e113c22c89430a1e0954360813b20be067e54686170a5d049604a844701e604940cf882d059e134409f8009114a1cbc3ba8a950322041c0b1818e824b03cc09281fd099a0b2c00488a50e5e1dd454a810702c63ed439887c683fb0b2c04a84d112021bf417a84b50fee21843ba860f1a2a0f8c4918f8b086a3e3438d84750bae1eaa092c60501e617342668095059e14fc25a81fd17ce33bc77d87a3099a0b3c04a84b519de3b3c4d58095004600a40928c8e83fb025430285a4833f025422380f314760f9c21084cd02ba04fc00483d90a6a182426d82cf0f82345c0cf818d13be063c0fe8be88a6b025422380f314760f9c266815d00120f6477b853505b6136c677819f14890f9e26680950f0618247c182cf07ce1f0468b4783812a3bdc77982cf07ce1e0c6774a3b9dea18247c445cd812a3bd426882cf096a1f0468a45a59dea169477945138a861732223c15d027e02542fc80f70c0218147348e370596134422384b51cca337c48082f510c2183c4918e6b0a2639b2515c25503e9204621a81ac8f07001400483c904e21e0a3e0c005001209a491f8783866a0b0c3e787750fea041c3e083e2888f0b3c268843d1456427c85187f702c6481a0c7c4d1059e0b0c3e787c70eea1fd401e88331f7a041408383e107c61a5c0c7851709160c740a5844710221e0a432c2530d430cd416242f5859e134409f89010dfa1fdc430877507c61a5c34c81050a320c7431d906315d61eac35087cd0d8e3ed4432833d05e921b63e8820f16d504fe302813f012a00246ed8edd14763b3c4368d61004e1d0c3e782cf05860cd425f4a3b812a04fc6ed8edd05d600b451ac0a516d528c61758ba4945b0bac84e4a2b89a20b3c3d7909e944f180477b4a1980f6277a0fbc00903ed1ffe36387ff081d283e16984d107cd259e09e8a191fd1110e21a80050012283a1f3c43f07cd04fe221813f012a37e4513813f12cd289e268809514c241343a180011a1210d43d6876f08e9286e08480f6941f027c05180cd031602e421181688887110c09f80951d3203d47ab47338e921f4439945cb89a23ef209fc13f0b96286c3008a0e924b180475a482d8c023e223f7c13d020904fe50d8443027e172e0168a5a827f240443087f7012a172c4368d97027e03d46a945cb812a0024796892509a2248c84f83e31e6629ac416413f82ba0b340f4809505b624942e584b5027e1fba50dc02714b528663b98104942710d41ef47c1886a1f02507c0951e5e21b46cc4925812a37ac4368d2c91bb10d450844438c02110a35aca0f0589110e3028443012a3bdc7ac80950886384426589251b322374002800905961e9421a843f1a2e284c01680211e5e32ec35a80e10eea02740c58106924b110c04a84cb004e38447ac87470e860eec16788210f9e1dcc49282c094271d0c3e78443012a38447ac82cb13e2266c1604a118aca10c2401c27f1005240616689b491bb23744808095088624b2480c4cb0886180404a89011b3123762218095125a132c46e499b85d63cba496c6011f0520b604a8d9510da3caa221c99b105a110c08484a9012a03dc508843d161e1fc43f988351f9a2a542988541125a3d72508c0951ea9200e143880293fb11140c6863907c51fbe3f78d5293b74804042499b905a0424221899a8fdf35843f784b51995271e016904c926b24d41f145af8b5e1d8a4e0c3790ddd266e25480f7012a00244e38f5d1316181476e498b899a219c42f892292ef038404e496f804e3fba416c4431059259e04a8027005a35fc4368f12905b02546fc4443888610f44168945899a0b3c3d2492d8bf20d4c0fa86f304aa2e52416c6051059046e08d82c490df1e2c0b6482d88860254265909f1bb61fd437e47a595b20f8c3fb87770fa220b23a7c1a7204d110e302886f0e9e02542218ef28ed31da4647474f80121aac254810901ee0b3c265809517ce00243d289c71d9e3bec175874e8eff12a4084877e924b041408a84ac88870b2c254810901ee05742668095001215bc39787750fea12b4083810507c61394274811508860fbe5758c3b07dd24662408d6091170024355486f90de222a46ec0271469222e04a8dda90df132c04a86fd1c1a219e00487f51f9e12261f18489095d1dfe0ae80f682f70024240899a80a705ec02941dd8546060a04ac605012902be2a18fa8812b02bc0ee80950c023b8a057c1dd10ce02bc04a86011cb203cc7b340af83ba219c04a80af10de222c303877e90df180443780951cb203c474f8095015e3d84266896e90cf07744338601111702543018f4e90cf219c01781dd10de025430084d11ece03d474f8a61077600048268d0d0ee61e9c492486f812a29e2433c1dd012a180c24a8a10909b133c2574829887a153a0eec60303b91e5623889cd22b515ee1c881d083bb025405781dd0af61dfe7a5877f1ca203cc7a68df712ce100c2008afa8eff39440788e968af71dfc21e87950a9e02542bd84d1209a00ac0188a5f01e629c23cac0950f2a29d407a80f31c491e562658a4b12591dfe05780951caa03cc5298f5e8af7) (q (ReplayFast.packedGroup 6 0x4141f086970b06122c1d84645805a0bac322464b9be62a3c6f143dd8b4a1b5c4ea864b07ba2c0c2e681948daf1b5c0848a510c222c12528c9d50c96002452891bb05160be417f821705ee432c5c74a5193aa192c52886d7024a00140048b031baa37c43808475088a33424eaca5113aa37fa583c60d1c0127562d286d713aa00243808435087a18446fd8de7035a26bc145817d04a52c1655a8a79801226bc8dd828b04a6085c1a68b8294a31b5c0928a51160e18445828a78960f29440928b0314f2049400685ff23760a2c532c6b109e5294632585a513aa1b5c09284cb14ca1c0440b84350f4e3e941f084070cf618b4892865a8c971694528864a960b183400489af05161ee41298ba7069a4612399ca650e662082528ca510dad2c0e30886d695ff04240928afd9c26183c5478dea8daf169457c8df90dae376c2d28aff1bd62be409280050bae132c638802115f92bfe2d28aff15f337240788db48c97113c32546d795fe37ac26587330dae2be257fc02d09962bf63a386fd15f3208425785411c1929fe6238a7e95e31b0435c4aed8c1a3db253ac4cd059626aa36bc4cb0e6628722d2c15d135e1b5c2d2815d024a00245768ed9182637d454684cd1e8a1cbc9198d04943b1fdc410800909111b5e36b85a514ea1b5c2d28aed143a37d2576c6110dad29d63088f1c94a329941668a748daf1694092815d0dae3bec5468f91188e002470a84cd0e5e48cc68d46d78b4a38542d28f5d059626d441087f7032220447c345a595da1b5c2d2854514a22bbe3088de68daf1b5c576c15d135d29462668a9514a220824fec9fd1dad2b8e240886a8daf0d0c2d2854502ba15c426592530a7e206c1678879024a215c3088df1151a375214bc297231916962d28ae30dae37e2574c60f1eb51b5e2a283430dae38424cdc99b1cd12b963078e12935f00248dd87b9051626bc1294a73851247bc5394ae38996049492988171f4a20cc5714add9df22c6417790be94e70fa415289af871a0d522d2cae5135e133456e84cd0a8a2a5440b8fa507c6049400484a9213e11147aa8c391a2629cc91985a4935f13342a28a95102e3e941f1843502ba0024254886b035a16dc2b585eb099a151454a88171f4a0f8c0928009135e48cc56e844514c6342256eca631eb126be2668545152a205c7d283e315d2111456e89af04aa2bb45318edc95db151454a88170f4e0fac0f94ae99eb229cc77b4ae5824a151454a881710663e942668ae387c20f8c570c407086a19ec31486570d821bdc3494a8d801229c41358a8c95bf19ec32b4add9a1229cc6774adb979a3ad45388e7a95af2ebc5388e3095ab3cbc5ff8a711d9d2b466218ad11f1d2b4e2a285431f0d2b465388ef8959315147c34ac38c1e18447094ab79bd62ad63068df295673adc4b48f84955b0a6c6b84aab899a00a437ec747209a208421a86fd095d2aa613782b5868e0942076c2b501d92a8633d862c8b4300248dd828b05c21684127464585962e92095c15d01ee13341ec82cf16d6136c16d87cf15421dd47e7812b020e2a540b08a3882cb13bc26586451f75048e27782ef077641943bd87cd024605948334aa785de13bc8524aa59c6203c473a4a3b947636fa551d0251fa921ae266842f1ffe10d4298886a953f0d1c16e4a9d9c3e2e9c538486b90d62a5254dc6e10cbd2a6621f8d00952f3a340788e4695233a4c0788e4c951f00148814a8d87720f041aa8250950f0b2c3b34a31805a28c23ccc109006604f43cc4a858b16195a540ca2505891886013862094ff04940028534945b00b45164a799baa2e4c5384a77859a29d40c84571899615c2325c64b0a82132c16684af14eb26d44104a738596133429f4a71800a0024135920a94d7008c4b44575877217ac1e083550ae929a65df80050a6a38fa533c5431e75298e167853e94bf47041024a57800a38ec5dd8534897b12f40f7498785a6261a408c4cd095e20441f1477d8e921f440f9877d0585291617582ef1e7d278e00289e28fc31f845024a43814a3eea520c027034e229645283ba947b1c941684a3b81e2374a30bc02d05d6185a437c027034e21bc1dd49fd981e48cc68149259d4203c472d491b8aca13bc218843515b124066e880f11b7922963bd8122912f3a0c0788e3c902314c4408489194ba3382433ca5d19b51cbe09280050e5d1f0627790648f4713bc32290668f070d5401d45d7a39e175a3a8ce3f01e23a120decff9037a1d4444b47319cba03c4751472f896a22444fe46fd8a6206b236bc4cb0dad0846163917504211aae2a384288c2f0d0c84e45d7a3f6445c11691310432080c154839524d20b722e6c22f09190dc61b882d88b3b1a142ff4535a19608bc1019245040114be268850f859e484a283c16d022e0b1223ad23304d2222222cc44507c5111e092813f801a406a092c095024a04fc3008e10827f025409f812503fa37e43028ddb088e3834227c4cb059a219c4524447824a0254223813f03fa03c44148dc8888f025409f81251b6907f66da80f31c1d049604a8125088e07f4078892483fb025409f81fd088f0254092844701e23a64302844f1cf5111e04a813f1ca618142238e36889f0b2c04a813f024a0bd400488a50d561fd45878eb0888f0b2c04a813f024a0bd400488a50d561fd45878e6487cf00a452e42f585ea) (ReplayFast.packedGroup 6 0x5bc0928f13027e2ba232fc4811afd16963068f1a8b430bf417b453b90421fdc408444f82562bba1fdc0291a8504ae00281250952057407b812b0a66113c1fd45398c1e406c7c2444f94aa113a299c535045e3fb41e082d904050fee22784cd001204ac0f4812507f614cc397860f0b4914ce0f4860f15a90fee0b7812b03d2113c266812500120fec397822d188648cc68c43fb801a406c568412b82560fec299844f099a05bc092800d0c1a1b4480d89cd1dae2fcc1ad8d6887f7113c2668009059614e432f89b5020e041441087f707f649d2095c5330a7604ac22782cb136a208454a85430b423caa32fc7730eea1eac3e78f968a77113c445812b8a663b3c22784a923760b8409545338c2214ca29cca75089d14ce22784cd001214cc2a1851312d22a540148023102e20843d38fa50fa20f8c7cb8435087e3bdc6b08c8f120a33ba299c539089e13340898c3b186e3bcc16589b510421fdc54a84ad07c60f8429d8533091614343f288230c1e13d229cc44f001221ac4458aab1231113e29c860d089e05bc092800d2036386c0928a771bc620a454e444f8a721834227853902de197c092800d000a406c3088df3174e14d2352cfff0dca19a232fc125001a407211bc34105120fa484a824f069e08dc8ec464b8dee192a2e6c8210fee132c24445398a72376c32f85cd1bd5197e1168ae48c97095432f4539889e29dc7064113822624f429c81130b6708b45834539822624f408986110c1a08b408481250c961ccc6f94113822637e43698f55099a08b47ad84ef095a205c7d28b0f1eb220cc0928ad915c20f82089c113045a1a9426683d90a721bec8668125000a16ca398d0cd1df11bee25481090a0a3cc418584ef05de136c5654539845a14e43524113845a1a9416581130f9e0b044f882ef05d63cc2089c4cd0596044a352c22d0d4a2bfc6ed46d38da608b43bf8df902de002474c891b1eb51b5e13581f48da71b4c36b816f0012042425480f70aca10c421a89448daf05bc08481251bb6003480d8afc8da71b4c0b78125001a406c35246d382de042400484a9099a0b2c07b88dd0f491a960b28e128ce7090c19945b3988614d477c45a59d9e2ffc9198cfa89d3183c7c2422d888e05be2d2816f045a0f7409284e90ea2001430884e514d203c45ee8534868b1f5c1a244e98b4a05bc11683dd1476133439886110da22a1c272ce4f01e23a521eeceb901e239b2116c22d02de3d7449e8e02845b08b449e822d0c2205bc09280051bea0f746f28ba90a690f760b7822d0c221ccc6fa422d82de08b477d8a7f1e6605bc70a860f05d613a2116c16f1c2a133416586451e6627c4089c7751f9e041425681130e8505be0b7822d07ba169452a84759d3203c4729446f88021d1a1fbc60d1c990e2e73d80f11c6d08b61c5822d08ea05bc1ee84cd0b4a049400284e501e20fdc2e7846f17a614d42c1c6111d1913960b783dd099a1694092800507ee173c2378bb70a6a184454b43f78c220fda23ac3dd05962004116438b845a0e2c1ee816f001213342d28125000a285c3088a4b0fa20fdc27280f1135e2a9423a889089cb002427291bb05160b8443244e5824a00140048aa508ea219a1fbc3f701e226bc5528a8d1d210fde00685ff07ee46ec1458a5714ca29e21fbcad71c950e2e44583dc845b05bc1ee85a5071608b41fb438b899a04942a085cf152a0e2c4f9882087ef39940788eb0845b13342d28125001221ac445838b09020fdc2048a5d07ce007c1f789af051603c410b8e37045a31e2204cd4301e2354a1fbc00500120fdc0788bcd1cf648cc67243f79c6e11d466f43ef9c8a03c4745438b87162b6c0788e37176a29c21c5ce6901e23ad2149c2ff0526086a0b7c16f127a0f720b7c38b02de0f7476e8c19024a00141f785351e250fbe01684cd0012271c3a3843510422a54298854108623d521c5c3dd099a123c1f7816f02120f747898a79024a0b4c60c84a9021203dc266800921da0fdc3a187ad10be44bc8318697043a0954360838b0c5609448f68a9e87ef009c0108d7f145e32aa1f7c16f07ba18440168ae903d2133409284a907b2136c16d82d307de13941fb898b0df23d542a0881e87ef3d64169867b1572102420383f70c521b243cc440987c242643f9821d106e1a940d443f78922103c427867287df13347db43b19dae4374652416f87ba05bc27684cd249e208430688171f4a0f842038ad912920424092800507de27cc1d883f7151e4a3464a43f7824a002476b8c0f13fa29c42228f4287631a6c266924f102e3e941f0840910421f44419876f103213b416784e90d321a5c16181050daa1b4c37d83b1021a0fdc2d943ef8c2205be1ee84a9021203dc1f785830dae05bc0848a7882df05bc4ca8f308daf0b2c4da84cd1042287454a84ad0a8213bc7c2458387de0f7429cc4cd024a002430786451df2310c56892331a3211144e343ef87ba16942c183ef0b061a6c254810901ee13341ec84db059e251427482e102de0864117853882df10d40928ecf15aa05bc2228cfa8a73042416d90ed04721da21f7c4cd05961e9436b876713e220843fb8a1d0eea2a5425683e1020e04142a0853909ca122c08a83ee8daf0b2c26689b51042287454a85411e55160e175869b09d313341678ae7128a2dac27487cf0f8e1dd43fa8833020e))) (q (ReplayFast.packedGroup 6 0x4da492c5250d99246e2908527098524663029080920b146c2c883d0839f0e5c09a81ce920323747588ac91f0123764588f8d0a8e3aca458c5430a823ae2415c3d520f115263f3882b0a91225e3048200912322c400745e78c1608020d1c377011a222c2f381a29117023425345998b321c3a439c2170609219e156824e90cb0d3412947718eb21dc2427c0290e85212e2c984d883bf18140ef4365863e212a08dc11b20c90a9e26791d31f790976267912f20c63ef40838699053a0d9412e9035054d20be2678a6285fb0a5417e47fd8ff21ff2411d12f0ba21a5a40cc5870b720f4224ac28f092920468f6866a9007200c7428e7f0a8239f2401d0290a8e151477e48018036490a3f2cf371e42111467e47d78fae3d0474785471e691f5e3eb85450a823a323ebca671d291da633c87688f671ec479184cf1bd11ec626884cb1bdd1e96159808d04f11e8e0618a7d018d1e662cc870a836706cc2cc83c903451dfe300867b0cb6195c1bc85910e151df6301901a8ed3146c4174767887e10a23a7d03d07e2146c8fc46958ba21a52399c71f0d711cc622a83f08177400405d472f805a048a208c077082108de03682368dfb0f547ee428980da0a2237dc6050df51ba63048a70835318040d4447380ce11ca35ac073142119d60398a088ca301c4554462380222fea2b8c60f1df114ee3078d1887d3183c75b42a5854a42541f48289071a2e0a29ac3d52175125614182dc888f002c2ff43ef8522448c67d42939bb6004c63841038ee6040a144c2890682272414943a580ea1ba21c5c47112a50cf63068f00861b183476b422d8946147420f4211866a0c347ce4121892a04820b2c6050a6904ae144834100da0e92091c4cb0df904860958121042213bc1778a41024608b401086751b2a059484a822f1de508b626581650f460cd41f48c65044e3582091c4ef05de2904091807507aa044c010800f099605943d1833d066a0fa46324211824204ac116815d09960844559422d804e00846cd8a2f19790846265812b024208b41c58ef90422366a1adc06724650c967cf8c488257132c090815d02560d6c27782ef0f46290419a832515590d6e798802d156504ae09581210952042428284cb061605741ec807506b613bc17787a310e62b2c19a84350cf206b426a85590a4e443c4c28a490216048a1adc1210ca23cc2192c02d024504ae1ad84cb15a60c94095435b824212a4344831b06b6181406a435b82122b7477d433d80261cc46ed431b899608b2095c53b1f0d0486090812b004225aa095c31b0256048419e88291976132c11c8969212a0fba19ec683202a43b400591e3067a2ca4265829306b625a219ec0070472085c40181e503ce016219bc60120350c6e090831b099620a40c88969102e00b40108fa51d9e3cbc64e83e3048210fc06b8cfa8637150c2658191059a25a440b8fd1146200843d38833067a0cdc5fe8c0103e207cc34b831b053a1ec2108c22f212904ae09082110ae2150c265819112d2206c41080210f121f4409584468ae3150c2658325832225a440d8821005a1e243e8812b1e650846090832504210d6e013802116e2319440191e8864b150c2658571059a25a47e88027066a0fa46ce4211899615c44b4802d1e65077e1208013040505be0368250824305bc1928683021230e41088605125a3bcc265831903be1384298812106b61ad2090c6830e360b7c17986f50d960482108c16f064a30e43118ef304223cac80d86fb800e14d2108c2eb005a406c0058007145a1d0c19a87b30f9e094c160827b0421188e0b7832518721a0c80d800b0c4643b414986b59b2a009c82483bb104221843e685ad89960b3434b84ad0b5a0b02149d09505120a4c17b462382de0c943118f2a864b122430286b509960c9235ac4890c0a132c1168ecf0ca300b437e448987aa406a1f7c0271b31077e16684af03be207a192c075045a2f9c4db838b1ac108b603a82cd0efa20843fb848882df08b47c384cb064a05bc7994325945a0cd414d838b1b3908b61f786050d6a180430285f906861514084822d0df6194493282eb09c20b143e588790db61c4435f83250d6d0fbe1f7853a8dcb069c45a453b899614fc1678e0c87df0fbc116822f212a132c29f853b059e34b21f7c3d5068615141f785ff0dca1bec26592528df7042440d882110f21f44162885713351b9633d80da8a0f141c3a340db80ea09ac128865b0cb2115c06d43ef868628b4328416f82de0fba35ac5711de508b60ae822d099615c429d8d608ca315c476745a1834e0bac35a453b868615143a74533858612de25b86d888eb0f54857416f82ba14ec03a822d07161d243e88f971ad62e1c1d290ed02dd111e77d8227197d0fbe0ae822d1a6e0e2e01386fc845b01b4539416fa32e48e2095c3430a0d044e095811302de08b41c5812b0226049400286110c1a240454884cd0da22a1c29988968717044c095822d088e0e2c09284750b420fba23ac0050a6a2a3c0788bcc888f04ac0898af905961334116844f0c1e0fbc543882110c21944256416f88ea05bc223860d12491b4e00285338a662a3a2d9d01b15211686092812b022605bc006860f2036113e73580f11d6d04ae2278a55025616cc227c1130256113c0048e5318320a2c7f685a1042d113e2278a550da5113e22786d38256) (q (ReplayFast.packedGroup 6 0x2d7c1658b668da700940158b14848b250c47f86d312822604122857492ab088c7d049438da623fc4a1800d01e202544a8d01b0ae9250e47f89430da607840f28131060618445c946a1a0ca1d0c29887cf0d4200ea122c1e103ca09141818131012a406a369c8ff0be2178c0f081e509fe25543c3813705c2254400480f1012a1b4c4b5811312d925be298803a92db25ac2f585f109b2178c4b682c516d60cd45cc803b205e0fd24b6c7cf0f8e3f3c3d3828b042e093c10e8255219625b24b5c60d18a11b4e2f888ff03ca07842f184ff026e254400482e103ce03143698b7b17422dac4f787ce8da723fc4aa81e503c217c42f184ff026e25440788575012a00241708245022625bc369842f1ffe17fc29886eb12d620843e882c1129e025c89f496f91fe07940f085f10bc613fc09b89510bd603c4170856900760cd416287cf1f9e25ac3068bdb0a8631324b6c1ed171e4a3c5f9496b896212bc27584cf174d25562f885e3078e07841dc81e509fe0c1c09b49518be2178c0f081e521cd253e5cc82cb17c923fe5cd88ff187a03c44a1c1e103ca04c48b5813291ff2f3461e82cf07820f1c16c85eb0be21364267816183c2078c4ef8a3902c2057c7e844d583ce078c067818d11fd010661685f1078e079c0f183c10bd6079426a8ba105b22dac16784d10f9e277c494897d0fea0f8c1f0807b080e01045aa89c5165d15d62f185749277001400185e303c2078c2f5803b02fe15a2498c43f127124be60e82cf173d24863068ba6923b2cb409e8b9e9207183461148f5866a00ec298906491e71a1c80a483983ce078c00489e48d1f079c0f089210d1d194e00385fe807b00f43d644338bc607840f185eb030205fc1a98566879f0f1c1e5902a848b17c42f181e103ca00341eb813102660c0c27f40fd878e0f041e583b913a9025e1e083cb0865010e12a84350bea17ac1ec922f012e044c06c804301e62cbc2d18c3c8087095406c83d90be20f1c2fa83cb0772010c122830501fa2c7c5d68be317be0bac20f8be7081a24c207ec3cb078e09140f383c105aa0f3c58d8baf03722ec45c4890301fa0b2c020891c879f0f1c1e083cb07720f3c58b9013120610345cd43cf831e2c9459082cb005a3e720c7c13d128503f60f181e5044631244a8896d0f5a1fd4945404383ce078419f8255031e010c58d8b631762007c4ff8b888087079c0f0833f04aa078c0f283cf164a2bdc01087ad0e8e3fbc7ce904d172e07bc3fb928b01fa010c47943cf82260f642f883c7078217d40f283cf01ea2e8416a8b2f187a04f4165841f081a25e21e7c3cf162a00844ff8b5e879f009c02289ff1719011601381e703c207940d3896f0e863e743d682cb03de2c5c022804311e9063e08983c703c2078c1e081e5163e2fb45d68b6701ea2e3c16a8bc1027a2f840d3895d0fee4a2c4a740d9822600140f381e103ca016c41c840717da03cc5d680d9067e25bc5b340d992d62f7a04bc9f100ea0f541ec85f50bd648bc12a84350bc607840f183c107960ee40f2809701b2063c01d8181048e0f3c0988535002209e4329864d0cd617fc37389b6879f0cd40f381e1001e004406183cf051a241c5b4802d16c5241e0148027175d0f3e1e383c107960ee45ef8b6717822eb45c78b450052069c0c683ce8d4b2d7c192d06309a20c920c7c9f100ea0f540c7800e864b41bc1f1428d83ce07947f78001080e1e9c5808060831f025c4f8842d07b217d42f5922f07820f2c00882790ca6193406a818f048e19b20c7c0750bc607840f185eb077205fc35286690ad61a1439240d987b217d42f5922f012e27c41ea8075001e03645c781e703c20cfc5b3801107720f041e583c7168a09e4329899b04aa10d40c78531085a0c945e0828d10d62fb2192c1e703c60634042875b0eb21e2c39e8169015202cc483418f971e2f8c1e0863300ea07840f183b90076060419a835517823f7c5f68121031d03661ec85f50bd648bc1e083cb012e27c41ea8075001e004413c864d0ca6078412a843503c60364216803b03020cd412382170436087417081ef0f5a1eac3ae87cd058a2d2c5cb8f99178d036603a8fff03ce078419f825503ca0c9449784a9051a24ec5c68bc705963e74575802705c20362497c07503c2078c497817f048e47a2497cb8d10d62f52192c0751ffe0f542f885e3078e17ac0ae83250ad6406c3669096864b01d47ff83d50bfe0f1c0f083b903ca1a1425d813306122122125c0230649025e12a83d90bea17ac91789f1049610b404b83c1079609e4329864d00ea079c0f08955163e031458a89fd0c5a0874594892f03dd27f61ec85f10bea107a4aac3d9086a17c42fa8a0912aa27f43d681ef043a107c316495580ea2552504c3c707820f2c1dc8b45159e24fc5b349fd8eba1fd43a183df003e00e40418b38812f27c403a83d5012d27ce0f381e103ca3fbc00087a7189207bc5b48baf008601140d388f493e30f644cac5f50bd62652125c03b04960f5404b89f090271a0c40949f187b217d42f5922f07b2007429a49d596f62b3c5ab49c982ba03d449d88f7159e2cba4dbc6b10e4926be0f381e500b5266e1ec85f50bd610844cad12b08c1262e2988335007525ae3088be69073079c0f288388fab1f5436349538b1e1362317c6030c5d252621f90a2928b1dbc3f7493d8a4e) (ReplayFast.packedGroup 6 0x5160f381e30bea17ac3e28463242d00d61e08035078e0b6201fc2551f3900f60f081e3036900d60eb8035176605141128b63007e00f459f8445177606e4304816104d608120b0c1d70be217ac0098b8909be2c6c06781608373075c5d681d7007a2cfc01f8145006a17c40f185eb1712137c1698a1902c100f601a803f037210d40eb81451766079c0f1806901422e2421c890304aa2eb458d82d3007a418a0dcc43503ae2ecc0f381e3176e10fc21e8b3f177609c4050403f83ae08945b18145006a2ecc2f881e10bea17ac01f8b8909be05840dc83e308c2118c3fb8285175a0b4c51c80a90e8d00fe0a281d7006a2ecc2f885eb03ca2e2426f816103720f8c02187f70e920a7c59f8069111210e40088bad16360b4c897803f12f90a7e0eb8b89028a17c42f5803509be05841128b6303c2033c3a389070152250c8e841b983c607945578a0101f2265a0dbc06f24a105160eb8035176613445c44143813a02c60218888806b075c28c81d7171206dc0eb8bb1014e1e0405884c903ae00d45dc8b891616178c0f381e103c617d40f28143176a051459f808b08722edc2428bad08e23e7451b897b124e27740008ba506c60a7c1c2883306761a5a0a2c1d703c2078c00087430ede1f3c7de82c317560cd407a85e88287075c5c48781006a2ee40f081e302862cfc26a8bab0e8603d43e782c3066a17a20a1c1d7171200cc3c080b1099200d45dc81e700022e943a1876f0f4e20cc3e787c30586050c0a2833506fa00ec2598439175a44bc34b81b9007e1f54351892a8873078c0f387c48163075c01a8bb9171202c45d88225059e2d8c3c08439188a2c6c3ce81d703ce078c0458561167e13545d5479d83ae2ed45b185e303c617d40f28bb7090a11c44bd80fb13b91e060eb802b176902c60eb80b10a3308945b141b7859e2ec2058c1d7171202c40db443983ae00ec19a8439176102c60eb81e703c6022c0588b3e836b158403981808163075c5c48161019e06d201ac1d7171217c42f584a9099e13640588161006a06d20dbc1d7176a029c2f181e30bea07945db848508e2267450380f9156100d626781d703ce078c00f80cf167e022c00c80351756000481d87a704aa418c3e28bac82c3079c0f181e51252242407c88fa8163075c0588bb0829720840128746806b057425481d70bc6079c2f581e5176e15a42a18969129600d44cf40b183ae17ac2f884a909b22e2426781e703c207941678a39125225f40b0814b175a02c4411803f036b311458d414b83ae2e2426785eb0be212a426c81e5059e25f40b081e71252078451c880107e6189c55d80b18a320c7416784cf016220843e8874716d60b0c01a837d02961e740da40b18a320c7425684af0b3e14c40db803b0f420cd43c082c3029602c43e7494385a628e2490c1d717922dbc4378bb2912f09ac44b47bf86a6159401d45758bc617ac1ea83d70ad112ee937804683af075c3df83d5183212ec07880f3012a15d4306901b1845242e0898c1e9207079c0f1801101391efe0eb81e703c630743df8b4b00ce08945b68c19005611c4481809d086a2e72481cb4b002200645928341182d1efe0eb8c1d0bc6079c0f081e30bd612ec07880f3172e2f1c60f8569031a150c01d890b13720cd42f780a9044a2db225dc1e503c2075c3df8bf502620c0c25d422583ce078403682248f7f075c8e34791802a106c4d7478796ba15045aa46d3979a2e6c0c68b4e8bdf0eec3c58fd48977240c60c43418be217d420f8790848b10d47f741d78f0e1b4c8e7824503ca0784079813309f60f5c2f181e30bd6266c0eb803b09760d042f791cf07820f2c29a913f00220ebe80a82788683178c2fa83af090a09261e083cb0516274c7ef8253049a191c84641d7849209140f281e101e604cc27d899b16e204c417086d30bc60f042fa83b9066a24840ae8355058a1a1c3e787750682157c0eb87be8683092412287870da6473c5f380f3098a13241a0801117362d3c1658fbc86830d043c3c249048a03cc0f081e50da604c4170878692432f3405384a90bc617d41dc89811226158c2428a3c8f0f079c0f08787067e2dc23c3cb29003e02960528b6b17351b4e12280f3078e07841dc81e5128604ca124c24912d61abc12280f312da25e4124896b03c20794098878709f612ec00191cd07ae1b4c170801712411b4e7fe801c849325e412280f307ae092400785e30bd601c429a856c849309241a0c24501e60f1c0f381e1077207940988059026608e45414249848a03cc1eb83c703c20ee40f289b7138a469c0988307001e0d04122868707ae0f1c4e291a7077207840f280f302620c1c80a82e107820f2c12482790516093419a86d2938b09144bc896d01e607840f290bd026526de12280f307ae408a4bcc96d048a03cc1e083b9007625e41aa8687098a17c42f584de9337091407983c703ce07841dc81e5067e43224bcc1e103c6091407989788da71b4c84e47e185961f824b6c24501e607840f2896d133612cc099499b80760f0412280f30c060f5c1dc89811fba0d524c0c1e103c625e24b6c24501e607840f183c1077225b401d84c50d0e0d544bcc071030125b612280f303c2079409984bb18511eee22987ba92d7091407983c703c20ee40f2878712872a0c09849218da61d0c3e782c112420b2c3068bf291ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7840f1807103ea0d4c8b2825502fe24ec5678113165e034407e407d83c2078c5b2807106a645940bf811316f501063c080410e7a1e241128141087e01f40b3893916bd059e21f803503ce07840f181e5034e01e44d88619159e06341358ba3162e28fc0098932828300d45cf8b77031a01fe0d381671316050203ec7470fee01f431f83e280fb00d40f081e3034e01e44d88acf031a2c5c1468b8e80f3079c0f081e300fa26c403c891480fb079c0f081e300fe01f447e40fd97da03f41468b2e823310fc826404587ae4052020c1190f0200d406c81e703c6089402087c516a62ce43a3886f101e1fdc2a18b5507ae1a1c80a85ff024a0922020c1190f020f1c1e083cb077201045a287430f9e3ed45a54041844a04643c081e703c602841388255008a01045bb8b6716fe10f4352404180ce079c0f180a11206095441c8781006a03640eb83c70772069c43780010e3214c43d3902d00760f3c123830905c221cc3418a41023a0874270891d03de131c2a1804117c5011603381e703c60284138890304aa089401a83c703c20f041e583b903ca07dc0d380010f4e0ebc0228beb163e2e4421e813d12c5011601a8367165a2c9421e804486cf075c62489f3087a30120fbc1d716ee2d9c5bf8b15087a27ca08cc78101b2079c0f1833500021e9c11281f702322ce45b480a100ce1f1412a89030d1d046601d80010f4e1d1c3fb880f0bc617ac0ae85690d0e079c0f184bf06ce20e4050806704e2095448183af21f204621d7cb3317de31246054367897e00ec2f185eb02ba15a4343857507820f2c5a9836704f60ebc1264367806a0d9c5a744bf807605742ba81e703c61f145a3860f246a2d6a124d0f916b107de19a803b0e8e1fdc40785e30bd605742b486870aea079c0f182490f8a2d4c14591210bfe2d640fb90f884930cd401d8747101e178c2f5815d0ad214c425f8b53085611b412444bf80ce12fa3c0c225006a009c010802d16d22c545bb91cf16ce1e0c033878116711e0e01a8027005a2da40108b1512062ce48e78b670f03283c5af47638042009c58a472f8a8e3eca347cb6718922c5230cc1e703c2078c51089a700f6243214fcc3d007a2f320bec035005a00bc5ff4141804e069c87740d983c2078c0a0815d00e20a7c06c8335007605fc1c280f5022644f4489828b128103660a080d902fa00f401a8c1d03ce07845168c05067e2ddc013856d8e861f3c19dc92f058505f60be8141053e036419d8531006a079c0f084d50ada2e5c54a88210e8e00b40138bf5067e2db22b6c071086617c42f584d70a3215b22f4c7470b9915b601a81e703c20ee41e0872f07960f1c809833f16be009c83284ed1735146601a81e103ca2a5426688210fa21d1c1628111022e259226ac035183e079c0f08a2d180e0cfc5bd80270e861f3c259c2c303730b3c5d0417d82820a7c06c833b006a178c2f580f502fa044c2b381b9227a28b41458c06867701c40f081e3035a060407a81458226312a085c11316ad03660a0810b08420a7c01a81e703c2036421e814506762d2c51682c5168e1f3c19f8743004e2ce219dc1e703c6028421c827104aa2fbc6108aeb174505160a08071070a0a7c01a81e703c60b840a280a104e20f3c61082eb1815051601a83c703ce07841e085eb07960ee45a58b5905d62d1c19f8b390e16009c0a287430c322d1206cc07108420e140f381e109660cfc28c80d905c213543a187cf05860f3c59c803503c2078c19d810d136203e459d43cf83ce078c05084390162091c1e740d983ce0784259833f006a17a40f381e109660cfc0f18b390142095406c433b83ca079c47c81e112c602b41458974821705040388421070a0a7c0f381e103c6079421f84b306760b84085895712c623e403c8971048e036405689748217079c0f0843f09660cfc01a868f021615b2347c1e703c210fc259833f006a078c48a89b100f203642f4c0270adb01c484e851881b3079c0f0833f00e200d40f18b6d058a1f3c4068af708522c5429891cf01b2060219dc1e703c2050414f843f096601c42108385006a078c19d85e9021a24544d880790ada28822f4c1e703c607944ab88f900f225c42b6c2470435135601a81e103ca135228cc03509be2db4824880e896701c40eb83c707720c14259803517ea223426f433b80e200d40f081e5148e260c085873d0fda0cec26fcc25085207840f185310a82060407a8c1e896700d40f081e5145a304c19d84b30852203c3a384d58222045c4b144b383c2078c2988541030203d4603433b806a07840f282c5148e260c3e7810b0e850a7e0a08071006a305c14f833b17f20e1419a8a2c870b178c0f081e30bd600ec563817e86770a2c01a81e703c20cfc5b78027053e30ac61a81410bc617d42428c2708e20cec61680f5130214c47f1433b8bc617ac25485410ace1a3a14fc1ad0a6205042b0893f053d02ee05d873c853f00d45b78027185a09dc613414187720f041aa85e30bd600ec2b6913d04f611a4236803503ce07840a08bc70ec62db419f91c282830ee41e083550bc617ac01d856d227a09ec14f828b006a09ec234846d127e0cec30b8140867700d45b4876317850a7e01a846908da2f743b1893f170d06e64858c16807b03d401e414383ce078c0a140b1802202c448141b587a6402a0b0c56d0f05) (ReplayFast.packedGroup 6 0x13408a81e103c6010c3a187cf028a01e4298818306a6063c2a08c46831f01340f081e300f214c40c18335022a05862598c1e828b013403884210866001401b85f10bd602548b84043816201340f081e3008601e42988183035a0cd42b68c1c808702c40268071006e00d40f081e30e8e20840a28531030206b400280951896010c1fa41458162058401a8c1f09da05120b0c7471042063c2588160831f00d42768161837200d45d28a3105c246ec6034115809a01c401a81e103c600f407a898102fe14c419a8079005e1d0c3a382250f9e203c08a81610676059e01a804d01ea26042988079005e1a720b0c079057e307208ac035009a03d44c0853100f200bc0f081e300e205fc19a9165007a2db45bb8b87110e1d1c3e7887d05861b6440788ff0dee10a490b844116fd03ee3438c28816300d401780fa814b182c01b4079983202c45cd84e1022a029403c84cf187901e65cd804d006a075c1e381e107820ee40f280f509861a1416c830900f1029603e8b9b07761dcc05287c2822b01f45cd83bb0ee6029426487c2814b02c403e8035183204540524145a0ca307a068c13d097502c6058807d009a00f406840b1806a089405880fb804e2dc2058c04d00e2078405881e322ca03468328c3c816300d42f185f5016212145b880270e8e21fc623804d006a01c41c28c19066a1b6c516871105a22ffa05bc33b183902c6026807f01ea02c401b83d3006a2e6c09e8b29002a42e2058c04d00d600d48e6817d17fe2f441758c1880ff075c2f885e30a02178c2f5856700760cd401a81d7078e07840f183c1077207944d08a6f141a0434566830500fe04f407c80fb157e02c48e782d480ff2e847e38b9680fb00dc3c880b6809b0344026807d127e01fa0a1c01508e901fe03e803703c6079c045807f0c1a050a03fc03703c6079c03e808b01a2058203ec0d1006e051400c807d086a08943cb803501a24124407807f189a310c0b1c471084d01fe01a802702ce1d0c3e7807f2092203c3068c390852058c8338c1882cf0344026414581a201340688145044a18340b0cb5b170a2e9c0c6807e828b08940a1cbcd0da601fc5b840d98a8210a2068c0370c0600dc1e985e3078217ac1dc89510d0a035480d816081632cbc7e88b2480f30b3c3fe40438992493a020c67b0cb100de058803500f2010c0ae804102260a7c017803d174200dc21a8938816301e40218073007a07840f1818102fe0cd405884d5006a07840f18079008601cc0bf8335030214c401e8041006e10d42f885eb09ae14643808b9a816300dc03c842d008601cc01e8041183e21ac5cb404380f200dc0208043086a00d42fa85eb01b211ac03b80690162222421c80d1005e0d0482684d1162d03465cd8b2901a22f9a080c13d1fd21dcc08040d981b2050c621899300f200dc020804300ea47aa06cc03503ce079401787470fee03640a18145080e018411c8990828b010450980368217004c48c40d9821600d401780410e861f3c0a180d9081a2cd458f8fbb1649050e03c860107aa00dc22d8142821701e401b845b0c020f54085814392c21a144a8410b8bea17c420f8041078e1b3406c8313081a25ca06cc035005e0104122803681a3010401b8435031e00d203cc5eb008201e42fa803708c6118421a81e703c60f243e280b7066a24e45c785c9172d02e62a0898e816f00d40f381e1005a008405b833f164102de3b1803480f317d42f5803708c6010403380b08083010401a81e703c200b40138bf9067e2dba020c0410a6200ec19a87430f9e2e6450f8c16808300d405b8b4d00f22dbc0318037017226544448011164e008433b846d185610d402040b980f224fc5b74079817201e4616803d1792029c49083350076157c60b8343186902e601a8027006e10d47d98c2a816f309c2f585f5006e01dc23180b700f230b401e913f066a089449040b7806a00bc2f585f5006e01dc2358255182e09ac5f2807b859a3e7203cc03513d2309a020cfb1084900de01a80d9006e01e435a8bc9016e2dbc03d8b4d00d21dac217853108da010203dc037016e2dbc06c80790d6a01ec5e440b7836e01e203dc07b00fd01e601b80d9006a08945b7802700f203441a980f5007630b45cc853112bd0286410884c80f300dc1128b6f01422d3401a81e103c62f240d38079136201ee0c68b9880f300d401b80d900f208945b78bc9034e009c61580a1169a178c0f381e10bd6110461787191fce01fc03d8899016e02e413d846d0846245c2b4866d0d0e191c2ff407f806a009c1dd878b00fd01e601b80a1169a042c03c414187ae23ca085c03701b200d411281f516de069c5e440a1806e305c06c8035078e079c0f081e303ca20e4050807d002e004411280d11732405c4a78b2716de2f2407ec13d034e257203ec1e703c6019c04e403781b200dc35a8035035a11a411285310abe11b403e8b7b16ca04845b6407d806a01d401380410e8e20841dc83c1078e0f2c5eb8a95171901062d7886e806f010403e80fd1682019c0a18903006d03f603e80d9078e07840f183c107960ee403880d122ca20e408540d183c2078c0389165086501f602080d900fa10fc5e981e103c601c48b28145086501f6112807c80f301e430c407d8082036403e80fd01a22e3207ec03501b2010403e80271271034601a802700ee)) (q (ReplayFast.packedGroup 6 0x13f4045462d8dee3f343e686830e36204c3778531066a21a4257461b85c229022e2c479085d03062e280c10c3510162068025080a10ac270853107c21324260461d859a2e9230cc01b02c90126937804881a7150c4068fcf01a517d61c6839702fd17c68fb888e8bd70f5483d45e787ae17fa2f1c5ed2071013611c804c8bab16ec88543a3880a12ac21541e386d2078a0c9c0f906be0e8c3c98192878b14a436643b785560f141db814483c31a8c34b41278c0a07842ff40eb871a08141018321024d02fe22a81b6810f0b0452687ee809b085c1e9841b002a3114094804d00ba128400780bf010e03aa2e3c43f1f2916fe22f812889ef1a1426284c30a9613dc04545b1888a47d20a6c1a1222a16dc22d80190f76181c0a687850a461fa4045404b863e44f489f9229009516be02f90e107e50f3e2fd83ce8b4f01c41358897079f0944127820524060aac1e7457da40600d41274047819e011a2bac075031d15b6222855184b220c228cd0f70d31024e03891090ac607d41a98093030d137e0398565241d13561668ef4855b17e42b082ad098d01e62fc8078873f3e1427d8e64855b17e42b0807303ce13120e8c39f03a106f638d866a816b16c405a81bc81d70ab407544bf86aa0e3c12744bb8e120de4912439d873a1c921d6c3ad018512ce1768ba4894f0e34093449586de01fa23ac3d707aa16e42b34463801a17142de8132887317ec316862905560cbc03f4433a512446a212c36b08470d3c03f441f883e231434688e6883f1a4434588cc87cb105c39a41d18b8e074201ec4a100790f4600880630e6e0ddc04e43cf86d20e3c03f43cb8f9a3f3443d82c3095e1a4436c40b18516094c8dd838d01610f1e03881d6878719ec33443c1a342181c93c80970f750ee6269808a875f19d488d856506a61bfa1d6c06d038e06fc060825323de0d521d5c60115410e9e294849901150e162df866886cf394c2758e5686cb0bbc1758ca486b7184464743518b8213fa1a0ce051c1e36d46fc81211b910cfe7228e4d09d6392219dc5c102621412184c6111f150bde3088e6a839f073c0e942dda5023bac2688dde857b0b4c1668dfe853f0dac0c3428d8c222402140c3bf078a0b6213bc1bf026509ce04a85fe84b71c4c820918c846b06ec29a4231846208d403f41f98b7a0fc424b81f8849311c48f342458012031a112c6490aa2022a01ac035092907e601a874e83ef00d448241e7806a1da20f2c0351031078e01a836483c300d437d4165806a05920ebc0350ec906ee01a86e8837300d41ad418f806a17520c1c0350af905f601a85a682ef00d41394167806a497a0b0c0350501051601a82f6824f00d48ec411b806a0eb208bc0350755045601a83a6822300d490640ef806a487a05bc035110902c601a9184809700d402540a5806a0d4204bc0352089022e01a83d080ff00d416e407d8996401a03cc4fb0c390136424870d024e0c8c870404380de096a01ec09101dd00ee00d85e70c0a06ec326862c806f03ac2538866806b17d40f181e103ce178c2f88037009a00f400c8065013a10d403e803501ea0f942988747101e10a401e804d00ca079c0f180370032027421a808b0136078401a916500fa03d43a3880f016e1d0c3e7817f066a09a45cf81f917d500d603e804d006e078c0f3803d0116019400c809d086a1d1c4078035016e0d4c01d85310852307201ac043006e078c0f3803d009a019400c809b04d200d404b807905d601fc5c982cb17bd01e603e87430f9e010c01a86a1058a13b419a896f00f101fe026803703c6079c01e808b00ca006404d809d086a078417082bd00fe01e4298821b048e060a04bc04d006e078c0f3803d00ca006404d807d0e861f3c02183c704d2405c01a81e103ca2e9416187bd11e9010e01b81e303ce00f402680650032026c1e38269202e095401a81e103ca2e845f68c1f05962bac7ce81170222257201ec04d00e2010c21a8035016200bc01e809709da23d403fc5e30bea013425491c5090a075c2f88501006a13b40178747101e1d0c3e781e103c60794052835300fe02dc24786a10586256407f8b9f0a822ea205bc1670099029601a81e703c200ec52c83c30a62046c5b64097808610d4058803d006a00bc3a3880f0e861f3c04b8335014a02dc02680f518062602052c035005e1d0c3e78160812f01340f081e3007605fc29880f5044a312c5bd8471084900f601a80b1005e010c21a804d006e079c0f081e3007a029419a803b02fe14c40bb8115227e095404b89c90c22473c60340a5806e010c22980b1086a01343df803d006a00bc3a387fb0e8621143e780370be207840f185eb014a13b408a853103021ed4002809508da136420284072079029601b8c1f189e314c37c8fb50586190c5f682c704aa029443a40b183ce07840a2817d239602c20b3c4df183905163a187cf03c2078c02680790a62060c19a803518320b1451682e123762ffa021c04d02ba00d4021818f00f200bc0dc8145022a23da0a2c04d00862d2c038803503ce07840f18b53028a10cc0bf8167066a2ce419f8a2d168d05160218b53031e01e402680f5028906e601a818f00f200bc021804d00e207840f1818101ea04545aa418f8086013403881e103c614c40c18181035a0d4c07a878716a5010e1128042822b09dc01a40438162) (q (ReplayFast.packedGroup 6 0xf0a0e7c1cf0265079e34284c503ce131a358c5c30d61245e238895a903310d426484290fab400c8304533859a14ca2edc275110913de34284f70aae131223bc477103111fe1a182c281bf181c3ea927901be196a23cc47908fd0de632d865701bf0de406f44d98bb6177426c41ad88d2025c0d64915885e10c423b84568773163c1dc49138036169a41ec08b0a3e149441e490d9c2a37241a18df89217384437c8e1492130b3c1758086920f134c48384c08bd7005c2f54415882a022a483c005012a40f23aec75d1f3119a622886688b8b01bc2e2490584d62d82481d1a709f6132486284c6911b203c446481f899e0b3c40f4901845217022a9c0730aa63ffa358c6b1244123fe3078da48a9718140dc44578aae152a226c457089a022a47ec18d0c7318e41ef47e98ebe2082390c22303e1096e12d80350e3f1b2c12181a884b713cc38f87212082096c03f832f07550f4607083d08f0301bc229878124f20fd43f484d891f710f432148f98a3624f247bd03d12a60fc247ac06f036e010c24085890d66032c0e4856a91073b7c73e8efd024238e23f3cf290a823c8a3a5c0950bf247ca33cc6790a46022a396c72d0c2214ea396cd030c1a33ea132c26500fd1cae10c821d1f411c0e0178ba48da300a40188cca8d8f13ac349c4cf1f6d0ea603980f5031d0d8603a81d6862f1b4421b92590fce1d2c44183610d8e0ea418b87030d310d8634b869306c21c0a368c72b0e5a1a4a1edc3a307b61b42479c0110bd5239e26685432391226639e87470fda22363fb90f8892b0e3c24a488984da019c12848878122434232ac3790caa4a2228ec51d0a010be617c90f2910b18048c342318462085a43dc605144d21d6936843108ae022a439c0250062322a434c09500123f64398913b0cf2148c23fc47f011514ce1a186f90a8e14ca433c01f1355206623e808a9023150c26787650c9a18ec43847c9a25e2bd47e146f18a420e0a311c5991ed6151c7af45998a8615147b243eb803e05c2152c37b0b310a1e17089ba812b180c04a4183899e3f42092c9a5109903f6220861e812b049404a80fd0c0a3b9a07ec0fd0305067e7e0884c8307049404a8f4882b3150c426411d8a823f8a07ec0fd0c02181409280950bf2002472f8f7301e603c41668f711d4a0b6c26d8e05099e20bc7bb89b51042218442684ad0d2e1a64298854309c21b0437b8f6f0dda1bcc3da84310b860cd41f98fb51a1e1f3c3e381830eea1e9c3e181f3027609540cf40fd8c0a049404a8109102203d416d881907d63a94702811d05c20bac78f88490432086c1528cb50de20a1c6c481cd01f9047609280951d4a18047b98e0507d604240028009182a28543f587c90f9e095412c821d205a343c08e8cb510ce188c4f180e1083a05641de888e90cf40fc6c4411d82120084111813d1e3e047415281a71b111ef617587bc90730b845d24811824a204441c82eb05c2049404a886710923c7a433c83905d6049443387bb1935219e0108a5a9073049404a8f7110321804092809514363dcc0928095059a30543e388331072133c575869904aa1be40fa8f769073049404a8e0490470e440614819824a204630280951dcd1b5621a8870897f12fc128454b8a96022a16bc6d505ae1c0a3ffc06304a616040b045af802a16ba3fec3d30ef9012601080488923124428a42a580da0a920bec47302f9046e00a811a8ecb133c3b243cf80160f3a058c7b9016108962ac82248b4f18242d3427781e209da139c00d04e51f563038fc884ff09fc408473180321cc22ebc0130bad129e19084a6855b03d415646e38b161b8a0bcc12b02f1129613f826481db129402a80ec8f8b06ec0074049827a01223dfc0130a691ef61778f268d17002414880ca8b831afc35c88930d16170428f808a8f7700240eb47a38c1a3c9a3d0c00502c91a5622085411f65032639680c8870b16f41c241ed859a1a540f645158a2a1ffa3cec24302cd125e24b866c8f2f1e1c1f58edc8f2711c41d143679eb613b47b4433f867e0d9c79884ed1e7d0d9e27784f11e590bc617682f106cd1e4617b8e4c8e7f39c41768e56868b0d1439f4787859a0b3c6ed47838c1a3a4a3a6c74d05850fce16682590f3d046e20c83f30a4e016a08ac0ef0896114408d81150f690e8e3a387fb101e0e8c36842ff85fe0be403f478188a6181c3dd852307e9131e34284c68ed3151455192528c9719343258765a2f6418a3b1c129188a106c08581df048202443a7c0610e6b0ca487041178c120f2408b91228e2310f403e470d87a6390c1eb8e4914a63912380c43f00f900f6148806d049e00f406346ff80c603843d146fb931a41bc89746f1865a0552375c241083600ea374c0250e85165612886f10b2a2bca36cc0430dd60a6a369c3d70b39024e1eb80710126003a366c25908822c8a351c6a31b72134473046a59c660b3c6d646a3899e132c6d941d3826e04d407881d2868318441a0434b86961bba0e5c00b0906072c14c80ca8d43157437a43878b6e19ba19dc3d7001a0cea05ac387016907fe14081fe8d2337f42658df68d1f147428f87128d17177c2f685008cef18147ef46698896022a326c4cf05a6207a324c43d1f5610a2323c4cf130d141e1a185470856202c407878b0f9a141a31fc09d2506027a27ec107031627640c344f989f2) (ReplayFast.packedGroup 6 0x38bc57b87cf144a30520a2cec91fda30a414582fd044e1234762821d028a019c37c81ef19d109fe181827f028e0be402682d10c1a320c6a9801f08dd0b4611b85190606051c17c80871fda30a414582fd044e12340a280670c1a3ae475a8ce5059a1be4220855084ff04ac17c423784fe0b440a382f90a3208dc02682cd0b0e35641f58c888b0f0b342c3860d1906007c41c91ba8b0f18346a945199d32183475044a18006075a168c1470ffa0c0a14bc4eb20c90a2624a804084fb0094363414785f2021c28c8297028e0a247578ea50bc2389c276812b049235420a3c2970a320be4043858705120b44095828b028e1e641dd87471f9a09f476384a11c590b4628c8587052e0be4043828b028e0b448dd444789da09221d1c02b02390b4630084f30cf646348f486ad0c5211b42038447074600bc6394289852e09fe17c868305121c6c14582d104fe06f424d84850b7a16dc17986ed0d860dbc17f45879cf6161c17c4447804a10341d142338c0202c411984468e970d24118465da3d24634641846d003e3f8a2e3c255159d146617c82970a323aa40438eb30b8e3b0c21e828b025647a46aa87db190d171e0438eb30512355423891910516339c8f489c30b8d129634190150016478c25290ed00fe0bfc4284519810e1d2c32e8eaf05f20a5c0ab8e271cf23a9474b87bb005e1ac47558685051604ac8f48d51190211c45de82cd0df23f8c42f85188cbb0a5c17c87bb05f2021c35881570d0a1d8c3db87eb005e2264095865c8fd738b421e88990b461e645178c728fb747d47d381628f6f3ad47148899004e00846a98a2f19051d8e35887631d011d2e14b83d705f2406c11b874a82e30b340b84799805e00ac69c474b8e360a2c168866b0e9619f4242465d9d6a3a7c32e8d568edb025480d47639cf610f435785a318f5194e0339088861f0b34143c48d050e46ea14bc297061e3ab214bc30305f2021c3298eb7052e3b1421e812b1ab2058c4028fa523ea1abc6444297810e3adc17c919105160a5c67491e90b8e1034644429788da0a5c49046538c1a161e74c91bb091a0b8410e87e11b9111be74c8a431c5107be22081ee86e310d4442430f8c1a3a92119c67b04660a2c16f9011201a0934137807e86070c0c7414227844e46ea17cc0870b0e0c3c17c8e8b1d2a0dc42678dc286e341847ed846f10410be61b8858705f2212474743718b0e0dc430ace891d1629546e143718b0e39d47448087061e3a5417c8e8f0d623a4437c8e87059a0dc42d6d09f22fe1a62187c2f90b0e0c3c3fe8e88861f161c17c86831cea021c187811309963a1c12d8e91213e1fdc3f987d11f9a16b212dc6830c024054329825a861f161c73a82f9010e3a3c1eb81411d223a1c21e82cd20363a2c9318d4d0e3601b4148866b049e185412a830f0f6d1cd601189548e57311440c812882a3106c0a846fb859a132c7e846e7903a4182370c271110907be12c87db03dd1ac61eb86368b5b20dc2d645878b0e184474c82cd0d53178c318c20b041e1faa2f1cfa104122e9212dc00b23c61c6c33d83c309e60a4414782830bc610e412d90568c3b090c02c40458d0601122c3c6111cf5160e0158916894313b488e42398c0e117c11c44198756411c38943b9a31a488c279437189a2370a189c43d02c50c0e3068e7a85f30be475b86111d250be6307860d1d150b7e33d86010dce1b8456284f2847309c454d83c8844f0a2c10cc4f30d6246320b9c5c30909056e09892090269021e043815b0c3224ea043c15b1276021c75387991d62089c1178c85135225fc715415b8f3205cc1e98e7d1276021c3018eb102b63af480d8ec10df23a6c14581471c5613b43a284cf1b95056e73e81730f32180c1e985ff1d360b340ad82e10d521fac10e81a88427251440b41739cfa24ec753879902e63af41098e2b0606056a109ceb1010e13b418c8e9a82e724ec0b9821d1d6208e464286fb1b9505ce49d8087135238ac2658eb10c62101c1d5415ba37624ea0a8c01500be054447b4087810e056c113893a82b7021c49d8619190a3a9c75d87991276055c7158e9b010e24f43f741578d0a0f5c03c85fe80c3077c6228735048204a420d86eb0ec61db41dc84a100c1021e0438ebb0f321a141398eb0810f021c75881571d4e01342c141579d76084c3cc84c70d0a130c2c383d9104a2054888883d05bd021e75d87990d0a3ac41398799190a3a6c75d86851cfa084c75884c30992372c16581731d4e134c16d86111d1a056c7158157010e0b843fc81d10d7d056e7f6830302b505ce20686a702e642643fb8e8d043a1ddc4d4841882b703cc1eb8219026a056c02b904b120d08b6137824c84271e6449d861d045e089c30282f921e6084c116801b06e22002116c22f0c5608b4189461d9cfa1e6474d8ebb09f638ac758802f0e5618723ccc7991d611cae395893b127b0b8487948498d0a30a2395ce7d05c23a6c49d82cd1d62212464280250e5524ee2c18eb08fdf372c16784d1010d1e663068ebe88331fbc7154415883210520d8c1b100b5149e293852300b51b7e1b686df0f311076364841d0c5124ce17682eb1cdd04be097892f84521ada495c2cb0b5107160e280c49253184472549278c221e5a3f3c7e71e4124866ac84711d7d19e624c8678923b18447aa49198a82151c74e45b98b72)))) (q (q (ReplayFast.packedGroup 6 0x7d489482551b3210f42c3448b999610fc0fa82550b0d051e26a8439044a01ec0a28d8b0d9e024c6cf8b7916ea051c69742219f0205047c1421f8c221e1a0a3c2cb099a122c3d687cf140a07cc110821f028d139e3088f8089171fd47e783e307c212b424584ae828f0b0416182e7028d122e2cf85770a1a122c2a4403f807e07d226ac439044a01ec0a2802900e2084221dc6111afd10e6112807b028a10e4308843a89670f4c2e242a58de60a940c3443b83ea0d4c57482c98d061c6c4e082c88873184421c431788760c5a21cc22504b62ba21f5c3d310110e7e2038438839f16041644197844a3d5203dc07b032e06ae04a8fde832f184403d82250356073c0cb839f004602540028d97035e36221cfc1971b2e31941688d88839f01ec11281ab00521d1c410800904223d5c0ac8df8832f044c6cb81130012065a0d5c095001a14e203dc611035601ec0e78d2c80f706ac632807b01f606ac6c4839f035601ec1eb8d2d141e194c665439f835608946ca41ab8c2206ac03d822509aa0e7c014868707ae405461487870e6a32d444c8cba873f00a43a187ad1c1a0fac65b41cf85a61cd20d5c1cf09ce01ec308802907761f3434381ab1852050426e8e5f113239a20d5c68707ae0574329839f09f6469c61481aa873f00a439e87590c1e384c68c81411f363e3a0e7c4e700f608943088687039e188473241cf80520eec3b983d70212383432982cb1a263ef426484c309660e7a0d5c1ab104a246c0e744e78c22135603d80fb00f608947aa80290d0e05047a488991eb111be01a84e700fd0b4609486d118890b2638d86830d861bbc2c5870e80f7184403d42b984c601fa11cc60d1ec503f62a1879480f701ec07e8d9680f703f403d8067032f00a41088f5681fb065c07e807b044a36546cc8067105208e20cbc0fd00f608940cb4239926e36220cbc60104e236542a181971b12006422f85bf22aa0ae432d41979afe0f2419a86fa81fb01ec07e82250052065c1e980190c0614e40d7c96909920fd421a861e832f00a43a3880f032e019c1088f49015e3d620cbc02900ce08447aa40fd80f6089407e416d847206d207ec60100521d0c07e83d30032117c34e86130f0903f601483bb1f9a1e2c3a187cf00ee03f42a183c9066a21bc0b5816d035e0b4483282c31f7225a428582c90afe13d4413879b0596065a168c1911e9103f630080290e861a747aa800b042101ee07e8d9701fa135468a8f8904b200a403d8f5681fb135411280fd1b2a332c6cc84410e2a20143ab8f9b1a5903f626a846f044a00a43a187cf07a6081c30182d101fa406c39640fd81fa406c7ac86611f1d0b466898f8305a23d5226ac46f0d5a135436388fe89ab1ab423780290c0e3d5c3a187cf09aa13747d087351cce08740a88cb88d5b1ab423786070c9f0f4c80d864e8da3132436a46ad88de089435646c78d0606d2356c60707a61ab401483bb1f9a213c3e7860707a6406c4b484c9188a05646fc8661059a1cd465e46ad909e1a763e7901b1f0a19847aa446f88de3dc42378d8908de089401483bb1f9a3dbc0ac8e048cbb0b4c1534613899225a2237c22508de00a43688d951b2e34b421f88e688df0894000876f08de184c32e8d15141e3e0232ec543099a344c7de82cb1ea9184e70685431c1d11be1dd8fcd08de184c16585e28c2738340c88e0e88df11bc01486d11b2a365c696843f131d11be7aa8d091eae37e421f89ce844b08943098575044b11bc11286558c223bd2314c6111ead184e04a86fc89bf03c404cc6b509be02640fa40978032025c39840bf817e0be22f9c06f15c5171607888088b6f01d410845879a5a133416590708aa31ad488d81f50caa0eba01ec481007a06da237c3a508dd14ee77381211c6d11be308853b044a183c301846e8a77089477380750a7511be1ea846e8a7708946b08519805217a2237d01b1df1111e1ea891f14650fae111912e84231d0c3e782cd04223ed21a2c68704e615d2112c61104490c0e22a85c510d10ba600a853485bf008c6324257886a06da112c25705be0e941ea82f905d20c0c7a4901b059a1b7451882250be6397a17cc01908aa44ec3b58603012e0fc2174c069022617343a3802305d10b7e1ea825705be1a0c6149015074a0be418d82cd1ee63624687802914f50be67a482f91eb10b7e12b82df074a0d141f582cd0a76096453d8a8b00520bb46cd43eb9a1235fc014879714f50be61f5831b09960f9c6bf42df87aa405436c8075088e0b7c128825504960be454582cd05da3e740148d9a85f33d2417c8caa888f048c014831b1afd0fae18d8d0886b3008c65a43458c1e3e3a181c60f1ee90be600a83c085d300a44798c6485cb00a482642d1859a29ea12bc23704ae0e946cb42578052095c244827f8c1e3e2a12bc095105a3d5c166895514f632e44798d14846f1bf404a857483df09540b8c06d1221051e1ac8344828b051434d8237028e0be4043804d03de0b4413f812b05160c0c12b879902e1089e1138c2884af081c5e78bcb190623747148d53059a008432e8ba51f3a3e843098eb505ca0ba414e82570e710c0e7428e7f1c4239ec2238d4a85a3051c17c804d046e021c13f812b18fe3a8c74c8d4f004a246434e427f828e21240a241ef85f217840a2c14705f2013428c8237010e0c0c13f8c89028a) (ReplayFast.packedGroup 6 0x512059c471152502c62a38fd4803b0f1c36c80b31dba007477d8e7b068646ec05882e11de60b142c985470f9611b443c82868433086410d42878f521b6a059c2871afe0d8400e83c70a763d547ae8e991bf20634246821d0a8e37e43cb912f1f421eb43c6880d016605a229dc6d91a11129e1e98780850f129c1438d2c894f1abc253451390c643f436644b7828a0d0c54044a7894e2ef43e787ad0f0e1a7a253c28718e110e67c681131eed105e70781131c0901a60588069051647ac8dd848d094e44f217ec4b71f6902c603a91eb0f7202c413c82b10919097680d8f5a846313243c2422d8a62401a10bc7870e9907ee00c806503f6117c21c841710961e12099c43f1ee502662f48ee6808f114c35a401d8f76007402380991eae35fc76e8f4902661abc65541338aea3d54343801f026634243a3888d23223d62099c68702823d64446875f0d9902667a480991eaa04cc2a188290e023d648c88d0881333d246bf80991d3201d42e687770e8e007c65588f30f2e37e42e58d08808f007402380fb1ead05e63038fde808f0074116804d1956011c099d1e51d31011e6bf801f1eaa0f4c2a1871920ca1d54270817905161ff47ad87c11ca604cc10b8781027608740238d08845b00746bf83d300ea2024655801f01323a64000876f177a217c3d686cf07a63b743c08d090f2e37e453d825c833b214c25684cb1e95025e04a80092276115404b8430803b1eec187865d003a3bcc7738ddb0516446c73d819d1dea0f5c3438fdf045a323c3298231237633bc12682e1031a10fc12a80850eb61f345b5422d9fc2226443d419d8516446c73d8ddb1dce14ec266851312d23bdc7f0822d191d00762ba80991dea39ec29d853500ea0bf43dc819d0039197632e80fb1de9197632e8ef31ac20f4c6ed828b22361e5c73d84cf0a86219c1538c8f0ca633ba32ec3d300ea20246478fe105161d0c89e87970e6915562a1865c85fb0a2c118913c850f0b2c143419d88e60bf2052c555014a0672382c5310b7d0d2e382834a8fd70ffc7f2406f8ab201ba39cc095000a0b0c7e887cf0992203439c47e181e205123edc4450b451ede3068f688ba3162404e437381360dcc447452b81c20044295455381c2004402c446b8ba2418a217c55308d610ba263c0f3098d1e9626787c28f3747f47ea40bb803e02ea0b5c58d0acd03fe07f816a8f330f5c07990ae8f2b01c407a856103cd1e0600c90228ed7111447e476984c6093a3b3cf031e1a218c67a42fd9fda0bf22adc8370a1d026604c855088d311a43da855b0cd11d8e3a387618ff6203c3fb840489f7184476644c789f6131a23cc02b004a3172037c06f08f23ffa371c3430a8a3f52287c4cf0a1d0f063088ed886f70014004837b078106860d083c884cb00d4132445b889a24520d0d11508b6448c0d082710dc61d823a5c5310bdd1cfe830854109921ce6863842883c3007c5de8ba51f6e217c0f047358f9e2762393c2cb1bdd1c8601483ba8a7b058429e470f858e241237ec3430ed11bee59e82c285fb0bf403f46ef80c616242c689768ddb3d9c8c88d0a8dbb291439f8e488db3019c0eb4231869e0a2c3a5422d85160bf4118834904591b568728a988da30634080419d833a061a2f8c01300da09a407085f0873b46341ce83c28c970b3c32546ad866a45e234ed23d039a0e5c35f45d18ba2248a2b6c2cd0df215b2348c2cb08fd1986165865b868616a2327c2cb1bd9192e1668dd48c7f06e40338095001d18f63428ffc8c431be447d40b381662a4a309c60b0bfd15e637c84410c790b5e2bc82d6835b06b41f840df88a6037a06dc5f901b50dee303878083670dec0d943cf800e0f3a2e2c3770f4904fe04a813e80f707a403d45bf899e192a2d6c071068605122cfc3c723760514170859386862174549458789a2161a2c5c01f0421161e37c85ac812703d40494577899226fa29ec06d04a514e61a9814488130d4c393427f80d60faa03dc58700f5065e7ab80f31ca501ee29c819713f601ea125c7490e41065e0cb80fb0c22065c204860307a6406c13f41978c22065c03d806d05220a6c127833504aa092c29e8caa832f065c03d806d0aee3d220cbc07b044a05140cb84090b0e3d5c1eb8a331a12283c6fc443b8596384a110c747101e10fc82c8766832f065c112843b00f5065e03d8197081208940a28f8107ae28cc6898e0d059608847c08687041e0b2c57582c104aa1f3c0b787750f1a0cd47de90f71fa908867ce825904411026204858780f615fe036857785220a6c127833504aa14f6166879e887732dc036829122e6092a204c611044a051403d840907a6180c80d8ae888133d547a485430876472421f840914d632aa204c5430812342221dc4a9099a1a42204cdf9099a472421a80630022038451991ad0c7e02742c988e2824b088c09241478b02108c3ff407b8a7a01ec0a3843b0c2210243228d2c8a931844707453d828e13d429cc095001a406c285c61115d113d60148a5a887307ec22f843889ab406c65e41478c22051c30184d50c9d122e80d8d9a8873104c8c4420b841e082c3f04147828e135421c86111b1110e621c822500f6051424584f503ea024c89482551a62368c165850a89eb07d40498255199a34c421f8324891710e4112807b028a184427a848a8a1714f421e907089eb)) (q (ReplayFast.packedGroup 6 0x26601b8099044a3bcc3678029109e1d1c42f8821062e3b9c26584af033e0c3a18bc03701320c4e3fe8570861f1d1c3fb909f104212bc29b84ad229a0f8c286860f17e20c5a04cc03701323bec2a0830f1dce132c4a48cef00fa10d421e86e11ded0c3e04c80371df615041868c8f1bb6028686b80a0861b150439542ff887e274215fd1b90d39026601b8edd057e00dc7798075005200dc04c42bf806e0afc77942c5886a171a15fc0371df6037c77b8ddb04e7156c390415785f61ae208ec157023905ce1a38888806f02ec00e89f70c22007401b8172833f14c42a185390d8500de00e80790ffa00da0b9ca531d9900de00e80bb0c223b4c01b8ecd058a067a01bc19f00ea02ec0b9801d0c223b6417c80df1daa0afc00a8129188a112c01b8272857f007430880bb1da6322c374885f0a1e375214bc5dd08fa11a2139c52712a5067e00e82730c223b64768854108e2067c6ea427b88e23f6a139c0bb003a27da0abc47d0cf618040d483ab0a520e9c2268a8510e904763da85b9073902ee05d86851852047205dc1570175089e1eb86850bfe089c27b85ed08962452113c4d307da245210cc1ad06fe112c3348457042f11f43da40df88a619ec3bf80df00061e1210ac2cf08fd055e00e811d109201e2090c6d300f1047600e811d1d9e055c0908ef9042a1e5473d82251df60d0c342807500520f5c2ff809503ce14c42d08e37234e132410c8ef70df2085a10cc0750d0a0f5c2ff809503ce14c43ca8e7b034233bc2f78dda842b047476e4157823a3bcc0ab811d1dce007476786b11dee1a1401481b587ae17fc04a889882af047405dc01d017504863078ece823b04741a2801d02ae13ea08ec01d09f600741e0811d02ae04840b9868504e600741eb85ff00ea079c29882ad0c223b5473a834310ae27bc43e41738c22007476541578242047400e88f10d0a09cc015861111323b52090c3d70c6e047600e8078817b4634279847d24561c9205dc5711d9d01e6308830c809b0e8c739401d82ae01341b08edf017601e46ae801d051647a464681910c1a3b8c3588ee48177055c0268edb00f2007430688491dc901e60ab804d1dc200740ab804d1aba0d841e38edf028a183477285e1071638ca026c15700f20a2c36c8cc523d201340ab807906c2358c21f801d0b463172026c07902ae357c026815700f2357c05d8d6500f2055c62e801d06c203ec37485931ad502ee0268157003a11e40ab807906c2358c00e83c7028a26242a18d3b052e17846b4407981760f5c05e86850bfe0d8414580790d62047423980670f72094c20282ff042902f61b0828b00f246ec36c83b9023902ee00e815706c201e405d8f091dfa11c42cf40bb817a17841e38361017601e40ab801d028a220c09083a31c7d02f61e3836100f200740158157028a200c3a38297101e3c040598f0e8177055c05d8eeb003a055c05d80791de20e8c1b08ee880f300740ab8173036a02f40a08fdf0d0e09cc03c81450ac60864113407982823f7c343827300561d1c407822700f2086429882bf1c7221bc19a82c905160932113c02b067a22643068f0a817b06d400e815702e605047ef868704e602ec0158ee908e2183477780791c6a086429885630856051440381a71fce1d0405e833504f60b2412642198e361a1c18784c4836b00741a2817382e600740ab80bb06c23bf4775802b0e8e203c1898f050c1a1294783417382e6294c00e4173803a055c05d83610b323ba205dc04d0db202ec11383610176047600e815713de27343e7880f096e33d478185131e1902ee07d86d902ae14ec0b9811d192633cc00e84710056055c39e80bb0fda09ec2898f05043206d208ec01d08e200ac0ab845d023a33d464b80bb036a09ec10c445d8e7a1fb4210811d0ecd05ce00e853b08e210841e9802b02ae1cf43f685e9192633cc05d851304f63c14362918d09e611740b945e98a7600742108599a3ca03f40a2453b803a055c29d83611e06324437485938f9e12de1e384b68aeb11f4334453b803a055c1b0860d0ffa3c021edc47100561d1c1ed92628a2711c443141578d5e055a271c0710965130e1658a7a891b006422f877f0f090e8e23883a2880b0bfc440807e861f204c2c884e282af0f1c0ab4239848e062210dc02b042106760c58100832311c42068c1a82af086c0ab801d061e31841b08d810322436c6be80251fde10f421f8d85232233220c8c30f003a318401283611b0206446c1860d1092361a0c8c54313120a5c69f85e11b0d055e1b0801d061e06440ce89cd101e1fdc0ab8471016608e42028f530f761d82202c471139a1fdc40787fb0f7610140a08f4f0a261b646834239995232cc34387bb21f2498c658843f232231620abc02b139a1fdc6568f4b0f761a9c264823902ae1a1472a84c3034e138451288a4833b0644187801d139a203c0ce80b3109230a43438aec833b212411c4191861e007424689cd10421fdc29d81911e9a3d7c2068b2b24321bb20c8c9cd104200ac0ce84eb09da06442f0904f12d239520c8cf5103223d8a29dccad195e0644654448d87a60c3c00e89cd101e12347af80b31ed6180c80d87b6891b007418789cd101e12342f087fd0b3227a472a80b31cb912364e688210c1a3d8c0ac8e0085c330348a642c580ea27342e6428784aa0cd43cf421b86c2) (q (ReplayFast.packedGroup 6 0x184430783d51a123d6c12e81db1eba3a6492987e91f310a0614087d90052170c25a8d8885033a9475a83e71aa509ce1f3865f10d503fe1a1854509720eec2d4878b01fd08f67cc87711f79086600d823d082a017a08cc0a107aa183c30881191f1634547ab80db246a0b3c7c48f8d0df208647b884d1088a091e8c0854c84333e3406d8f890df203bc0888217086a0954759864324023e6208cc6110c1e0284103860509a61a7c08c80db041e366c7c7853d05bd085e30283d50bfe076c344420f8232181400d821881b718141ea85ff0cf6036a0edc11104ce03bc1c58297047e1b2c1c4866882f71344167835882b301d435a86750aca0d4c88d81518cce165208cc03d00260462099c557042d04661ea879902f502862a580a10c22183c08c84cf1a263d547c282cf02663dbc0a883e30fee1ddc7de82e7010d054621a84451f0609ac44241339eaa0b3c26783d3003648d47c3882f010e169c7c186f904e61d344538d948233076c27380a18a96028409984cd0226076c1ec84db0c22183c1038151050210fc08c83e30052083c3f887f70fe61fb43e88fcd084e2dac23682d71eb6056424e8d7f0d6609ac12342819a121cb416792350c0a096c003828082a313340a882a1087e1c0445882e780e20ce2150cd1b0b9e150468b807d04d60dc20a8cd090b723d72099c0a103b613443088d151eae10fc1f1893110da1fda050c54b086e133c22682cf014204cc13586090036241490182d906ea0102099c6330c220b9c15040a1889a0b3c21b84cf03b602840a884db08ca184468785af0266236c91a415183b60f4c305901b0036184430782070bb61cb42208a3110e239ac29c844f217205440fa848b0b8e1352050c44d059e10dc267861101423ddc3ef8f72814318441ae8f910a820c340508cba86bb006c30583d3059e133c30881db0fbe346c2208a3110e239b475c83dd2172054403882b51b3a15f412a835c889b10dc30881db09fa121c304826b089a3d2227ec6111e92184430783d30c160972243c6111e9218442f0850c886f184430781db1eae0b3c24384371ee209ac274c609089b113448244378c1e184424384371f11121e7b883d30c16406c7c544378c223d5c7b8801b0c160f4c3088d151f1a110451884571cce3acc17a90b902a201c415a8d971972171c2be43598e9a0b0c37b87cf1416485a19cc2cf022613441f192310fee14c43bb87d109f90c762a08fd085cf00a41ac8d8900da0b8e00983ce85af14a40fa8158854325a45d287470b521124173886105ae1a620edc1e90c1e184434e82cf05c6076c1a282df037221ec92090cf066a1eba0edc2e303b60a82171c3d70c7a10aa0edc3d70c16076c2ce842a85430b7c308860f0d3a0b3c1508023041e2dac3e787c70eea1fd441984d123ae1f0c1f18697063a10dc28a42df89a616ba150c605040e1a7c49886d30b5d076e30882070c16006c06e869f0542182c7ef801b0c1e184434e82cf0b52076c27486b10b4e0d0c75b42a187ae441432e82de83b70b3c7ef83d70e8e0eec5d285a9101e211c3b982e705c6076c2ce8405067a110443186f90af20ce4321848705411a7e1eb859d0e591a7630284f681630d0c05840dd8036042c12081df0836099c06e805e8cbb03cc85c463f883609040858129110e3efa31bd0d70b9917a60d5818e894b1be416784d10e990a0680d84a50d061c6c462833505021bec0f18af08bc30c347ae45dd80c62782294cf571eba14a46fc45dba0361012099c441026514366558d09004614322e1c031005236622dcc5410e01104e2f6841311ed0676163819c8b5f183c3088f748b4300c40148d2c8b3f00c40118c7087e300c4882418587e206141fa459987aa003a281c5030c41164e018910686b300c41ac456380c6038414c80c30386223a109c4cf042628a22adc4cf0dcd069690281a507e9153626886988a7b13441f3453b8482042c0ef841b02523114443874e8a73406c75b453782260bd2296cc79190641f463241599eae3d540ac8e988a53150442640578a5a1c4c02b81a88a4f03c4415450d9eba3d5c7ac86951ea9142622980b689f71f5406c44c78abe131a27bc3d70b3a3d6a274c6d31f25134e1eb863c87431b4c735438b80e200d41c540e982c201fc0e380e8856b01c413382b4841b083446a416b874206240bf872302d51276018802d1ca503a603680cb01861274074438b84a60e2c12744b78e161962257c54112910f3e1358897079e1f12256c3ab078a06a2212c4250a79091e12382c8894b1c6c341906d0592081223cc71510ee4542234c029004631a2037c5dd00dd0fb60a883ec88bf117c2ed445d806a19ba22bc6ab10b211fa226c67b238107fe130823b03fd0f2e2a283cb07750fee018802d07f5112e8c685c309e50b7e01482de8857184427444058c1e18447c743ed8482106c2d743c7869a07040c443c18c223e3216fc03105bd0ee6307854c82a3182c120815082f705ec85c43a7840e183c03c8ef886bb0d7465f438b84c20d3403f42c581de0b14088435d959e346a1a2c60b03710cf630786111f2502961de80a4862f0f6436a42d786ba0b5a181c0170c7d025e1818096861f0044377419f82563b4a04cc0a7013104ae095801c817703cc4814037803a00dc2848d5a806f02ec01b8ef50133007404c80371d9d) (ReplayFast.packedGroup 6 0xd0c89f8d4d04aa076c01b82cd1061131e26f86831852122600e8d751ade35c452a8d2688a713f42298d7b098e35b2229c129086a31142648d710c0600746ba8d3d0a7600dc2868d7308a645dc6bb8cc704b218346bc84891af6493c40d88350bb1143600e8d7509fa0c346bd44fd8c060f4c80d84de898f00746ba8015188a0c342648d730a4e45dc6a68d270dfa331a0fbcc5f07da35cc1e9801d1aea180c69384df099e131c6bb81f7059e35b2263c01d1aea0f4c19b86e71af507de00e8d750fbe406c6bd412785de1de200ecd71003a189207dd063006d00761eb8685003a011604a85fe803b1a141eb801d1ade349c0228613006d01160228c5f003a35bc2538cc71ae2009416986b114f635da00ecd71008a317c342801d1af60f5c3588d770bfe1be430280370822331c2d8844504b2268a022c04509a600da022c8491ade00746bd83d70d6235dc3298cc70ada35b200ec4d7008a19dc00e8d7101f626f409387fd1af1049e33b801d09ae13fa07dc677003a135c0228d71005e34f409380fb1ae5049e33b801d09ae01146b8802f1a7a0f5c09380bb087a1432093c4d70cee007426f40fb898e1892022c045003a1a1c093404589ae35c431283d70eda135c34384fd01f635bc0fb8d73113201146bb41f78abe07dc409450d866e35da27fc60d1ae113f626b84df8c4a35c226bc0a100f600da26ac03d006d12e63008424895b48c479643ed804a0fb224ec52309ad120e035848305662e2a245cf39090f1834795432d86520cb410144838d6648ec5c540b78bda177c33480b6852b0a54865426f84a2094c1378034823b01fc915845c817b01d405e871f04ca44f48f78482817b01d405e826504860472132c28f0c0201d4132826f02b244fa1bfc01506fe19a4094448389e60e4c1328243090510561c98414890706a43658414890349e422987048183030426f855088cf3cbc12c8cfa889f3c6412c8cf6889b3c5c7968d751bde00ac4ff422581420892211c9bd04210d3e78b8f2d043635d21a4c349084507de34381f7102a13120fbc687098a406441281f682af1c6c341806d02e20a4414d91ef223606f41a7867f08de09e436581570dfd112e26d84478a0a1ecc19f88e0886f0b6c09580110aa6016401b888b00f61ecc46288a11152192c07c8de6845f049c341822f035248542564419812a1b4c6f943c5988a106c38985250831031e03580c6807708bc01d81a9242a0f12217c61106271b3c189842f074a028403d8037084205c41488271223633bc0a2843f0282153c77a442f814201ec1e98607203615c2189c0a100f600dc367817105223bdc12a8313074a10f43078ef90e3606f4337867108da455a189c0a100f60c4a12dc13f04b5109602091bf1109105622585aa850f0a6c1438170881310246524413899e36ba204ca9104fd0fb600f8d70879b04440778255086a43c21d7c02f005635d483e8e48874b0284773807b1eed014e148829b074a120402188f500a507763298cb682a344f43da807508a60542060c6b50aca19d41a9911b03ea03040ee438b9c96393c720838b017e336a1c5ce490716388c1e68d3d07121d1c430850f1b5d0e2e72483430a8a0e2c43f8856871715141a1878f1faa36ba1c4c02b004e39121c2c58b1ae50dd679b8f3b1bda133c37c874486e3143c394886086bb11fc682435986860bf2195c2cb099a3f444a48335079233ea17fc7bd0e050b9e4f78d7485bf35e400f8ca485b316fc6f542d79e660a863068f46852f1d0c2228259108a190a149c603002a04a4622858f0826119a144c46b1bf10a0e1868caa850302840a242738cf61a3c1c284fe84bb052418781430acd08f61b685dc846b0a644114223827a088c421422781420e9a10cc6d3012a089a0e2c481088d0566141828881970584065414380ca038424181c48233111487840db8f361c52050c6050372181408c8075014207a430880db0286384428482351c0a18dc149414381b612a405086110232050c0ac84170f7d05660a1820901b5050e050861101b6335408c859f028638142658a5c8287028463880ef022210d412a8acf007a34b2037c11104c2099c0778451028601bc07b81590849046630280a101b604643088e0d19aa381421f84cb0e0241344e385310a8615042d08db51b92102470a411981b60464104c4a9036f09040ef841b07da0cac3174159829e086208cc60501b602842cf86111c1a335463890d71042203c08c82ff1c0904661e9801b0c1e384c80d873f1c29036e050854901421b4c56140a181b602840dc80950bd5036e05080db0c22046425480a100ea133c11e825d059e08240ac828107aa0e940db803d008612042c4883b0ad616ec3454159814201d408c8611099e08f412e82cf0c0a03542548159079a1a2415a838b047e1b2c315867d085e199489e833505861f3c3e8884f0b9a3622104c0a100ea046430884cf047a097416784a909b60f54103872d1a1e345c91a85cd0976346c3e8882f0df22dac6728abd04120ad416c8327151109766848f5904e63d2211ec0a10232181426786110c1e12a41ea820701de044421a825504ba0b3c14b823d05423ad429c8eb90a1e1be44a6885a8543028408880ef08a22bcc1d78216852f0f54396923503b6346c4178ce484bb0284088825501de10d408c8605099e))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c0be833f1165016e02e83b5014a01341eb83f3001a0f4c0058011223644a40fa835302fe17140c4819b00b2016c2ae849d107e14741798446814b17f40e6822903aa0d4c350405d809a017405280b5018b0f5c1f983d308950176005823d0ed2051a026c04d00ba0564052c29b08e60d2426f814f018a02920acc29101c2002c1d68fa2821f002c1de823d23dd03162a983830bfa1c6c31386b8814b03841f9800d0aa60e0c062925b026a02941ca8306818b002c0e484630189017602e850b006e002c1dc8ac3109e15ba056c00b23de094c1c8807e814b00340a783210269017602e83b3076a0b5402e918f009a017418084d7006e0f5c00683d5014a05640a28149021e059c1c78391015a04e407284f882cf002c129839b02cd0566006800b03820d340bf410f8766135c138870907a60f5c26d803707aa05140a4859b012202b41cd838f02cd02b61ea84d707ae052400580ac814b135c026805d006e002c04680a50b1a066c14780ad84a60e4408788c9113a22fc45a80ad0e75029618083b3001a002c10683c720a90176026800b014a017416d809f23de01fa04fc2fb029e1b2c339405d81c60efc05284d707a617ec00583d50022017415882b7013e026c2cb91bf0cb2125c230405d80220294071805d04c605620b3c9270fa505661e9800b07aa0aec04f809b0946165c3408460814b135c1e985fb00160f5400880a5077e038c15482ab055e017404f809b0b2e127c25b8460814b029426b803707ae17ec00583d5002201fc0b9826d111205241b6836f06d2026c08788c90a1a22ac476805102b2228c30880f91215043e26b8514814b01342fe86cb05f61ae4331869b009a053c008861d009a053c188803305b60ccc07686110f2e230c4668491119501362fe8011009a0ed41de80a5016a135c365810f02ce0c7c1918321025e0164072816b0d6e064c0bb86632325064e23a85e507ae0f4c1ea814908ea07940ae857303361a8c45488c511c2064c450417789ae003400582532246093c1aa85c5030105ae0268011014a02d40b386cb063e135c1de86110285059e36583d70bfa1aec399889320a2054c3ce410f8c22043a097c5fd025d043e008804d014a1b2c05a84d7077a17f4063831f028624bc00880b5018e0c8c18f86cb077a050c3cb88c7115a043c44f414387ae224c1eb83d3112a1c2c3cb841f119d031e36583d70bfa24041eb85fd0d761ccc44985010a42059c1938797118222b4086889e816b0f5c2fe80b509fa1aec39985010a3a1bc205ac32f0662154a052c60f05ee0f5c1f9830b0a0a01343088f5b1df20bac469816b065210ec460404d87ae0fcc05a830b014a013430782f706120f5c1ea86111eb63e4c7c282eb0a82097446a404d87ae02d405283f30616141401b804d11a605dc063814309e213bc7ab41778c1e05ae1eb82f70612002c2768d9b207e15bc561404d87ae0f54026850b05da24cc17586dd1cd635241248e7282871834729404d87ae0f5417880c712660bac36e8e6b009a3522063c3d706ce396a052c4d7014a031c11e86fe818f029426b80e107ae17f400583d50532072c38e80c30af61bd41878568814b135c070800b014a070c14c80c2814b135c07080a5047a031a052c4d701c2004405285ed093206c2052c4d700f6050c0bb816b001a0f4c00583d5077e0f44052846082d7135c03d8143091201fa0a1c0e1014e0f5c1e983d5002201dc39b85dd0b2e0664295856300fe497415b814308f6022c23089f50c660b7444d90c311c902d61eb83f30bfa002c1a080b502d600dc07080c303860c142e0871b07e60c14070800d00160044146416b816a0d041f9800d0016004403d816b01c2030c0e18305051b0af414f847300fd05ae03d80b506820f5c1f9800d00160f540b583050bea0e641c68397033606241c3856682d701ec05a834107ae17f40058011120205ac146876900fd0af6005820d03361742106c3d70bfa0f54106428d87ae00342fe800b07aa06640bf818106d6028c2c4820d8ace11d42da86be82d70f5c2fe890100f602d41a0800d00160f541a6816a83a3231446d88e911ca18d415e40b58682074426b80b483a30f5c2fe800b01c21bfc061839503a2170205ac341041a17f415f83d507ae052434d800b0572094c8f7835507261ae435f851f0a0216f414688bf116a235447788df05d602d2106c3d507ae05240a28623117e0ae41064341847a135c1a08173006908f6005801102c209b411e825086830d0413680348683002c12884bf06d200dc1ea83d7029205141a08623124e23221a0c3d507ae05241e9851511920b2c1a0451587ae0f54146429f83320a7c2ee42b98016094c8f7824f071a0ae2286c8c9117207ac45e44ff887a3cf226fc4df09fb0c8c190855289bf0e3400885f700fe0dac2ee432986520c9c2a9439580160e541cb80c2898f29546f64489856214aa229d0431e7d0fce2fd85d70255009e013802d042d0d7e1af9126879718241358a5e824f13bc0934217891207de00e845303ed0076244801d1aea085c001801b006e349c1e58d770c0e12021e5cd6d003a35d410b8d27003600dc00184c706e235ea10bc4c71af600746ba84ff1af235c4301845318be02fc06f8025198e35b46bb81ad086a137c1f98037042e0f2c6a644df898e35ec37c8d6d066a) (ReplayFast.packedGroup 6 0xe240278cfb1456020a086c3f1021904be0958de6821f3c4c22b8e8a821b00bc62041079bd60b2c789404d80ba10fc026811719fd04163068f3e820704f40818fe881f306dc650860b00360f4c1a28cff0e861f3c07c8205058e11fc7a0923508a503e612a80f900ba03bc21a80b481f309ac79e8255088243c46f740ed82163282072c171042d038e038824f04a20d1c01a40c9a0363cc2019c0330ca502d6567808c814b1ecc52e408f80560236029821681131834767860d1e5a3ccc06f84671e5e1be478982cd03e620c43d584350f9a450c043c47f1d1501760438f3501120172043cf1501123c84043808d011230a4790408d82ba3c5402d8ed101123c8430183d3095202d47238a971e56023467e8065009e07640fd8f370c1a3ce480d8f3b06e237b2046c05b1da201dc78a80b51c8e022479084e300e2327c1c281710522120a044c05b011a3b4202dcf2b00b633f40448f35014a023a02ec05d1e41016e1a28f2103d202b479a805b1e55023e0478dec814b3cac25480c9014a33f2064c45f01c502966f680771e6a07a42678a531e420f4c3758c9f237a09f42248f39066e03243eb408f814a3c52043c0871e56017479a8ded105e023c79d40e3898e3c82064cded19fa3c547688f2b098e3c8448980a4816b3cac2768ded016a2f1479c40b58d063cec1678a29042620bc40b8821193e021c419850f1e6e01c417180b4811b0234795404f8066013a063c9ef042d02366f68f1509a20b4c04687f70fe61ddc3a487d1106e1834082810703e207cc16182c10d2e0d8c14e837d0191023626883e1080e0f8c21a808d0c0222141d587130cf6095410e86c10cae1bdc0f6408d89a20b4c1f180c705860cd41f083d91e6e1f9430683f91e720c6479a808d039e3cea063c4d10f8e1e9c41981f103e6153434b821d0c761b040d48f36818b13348a3405b9da2134c02d40ad898e3caa052c0ad014a085a05ac7291da102b679b807709520b3c26780ad010e1f6425a91bd05263c82056cf37099e01dc2548a53091e3c8472383d3052641f464f801b0dd23b443d68a4e814b3cdc4f7802b10be1d1c1dd8821059e143c267928f1e761a643168f38813f0eec3b98ba52362041204dc287042d023e1e9860d0efa3ce2044c6050111023678a805d1e42134437c8f2b059e1d342a683350686183443080871e721d24038825109a609540f98ed081133cac30686d31e71017624388491e71016e3068f3880b300cc5194011802200cc007404d89fe3cd2019c5fb0372017402683d70bfa00cc02c814f06460cc40a980c524fa1aea02cc0330a6201341f980a5042e00dc02d83d300160f54008808f00b2017c2038089013e3c82044c0891e563c545118dec80b30234052805d009a0f5c1f985fd064e0c8402c88c1113e1c34062810d120222b2047c04d07ae0fcc052821700ba0f4c2fd83d500223c8c0478407139502360528037009a0f5c1f9808d0e4e3c5a046c3d507e601340528037011a0f4c10b805b0136027e78f83a31e51026e1ea83f3009a029401b808d006614c410b805d00220224203805f0642016438680c507b6031a046c64f1e29022632480891e2637ac1958f2e811300ac3c94033809a0f5c1f980a5042e017402d83d30bf60f54008809b0066053c3f3805900be101c047808d07c21fcc7e68089091641847eb8f3309d63d1a047cf2d1e6a11c47ca8435087a3cf41389186811b12ac2668deb1bea09246f6405980ba0c8402c80e281130174019805985b6027a019c0a500ba01341eb83f3001a0f4c2fe800b00221c3406286cb0066224c44a805912021ccc28085210f662284468810d112101661eb84e100220174026805b014a031436583f3042e00dc1de83d506420c7c044805f080e050c0d485831e6a0dd478a40338022017402680a500660314365803707ae0fcc00683d30bfa17ec00586bb0d6e0c84097831f0646016402f81890302066c046808f093a093c33187b30dbe195c0e840a580ba016c02683d707e60f4c0ac80b50895026e02683d707e60f4c3d984db11c500ce02e83bd076a016c02683d707e6003400583d5028a05243eb83550536094c04d814f1146056c019831f1191026e10b870d039a1b92019c04d00b60f541eb83f30fae052402e83bd076a0d5446b8357006e0f4c1e4800b097e0954188801100ee00cc09d809b115603e42e9844d1bd237d46f685cf1be1026e00583bd097e0ed41aa83d507ae0fcc3eb8149034606cc02c88ed065e1a34475405d88e60f5c1f9804d00ba016c1ea87d702920514005801100ee00cc052826d23de043c1288495006e0db41b488ed013622ac464850d0b0a03b402888d91146145c18a835e814b01fc005803504a60ae40568393116a1174335849b0d7a0fcc00683d5042e12140d385bd02721c3202ec00b02e611cc01a886500fd016e005805b0b0211cc237405b80b6029402d814f00ba00dc0718321063e0f5c1e984db00220164072804d07ae0fcc1e987b3086e231445b81eb1175038e0a783d7001a004409a813106a20cec2f2879c814b17f417d86cb0e2d016e2c0804d0bfa002c02d847308de0c8c19887170189016e2c0800b00b611bc005801101c60edc02c405b809a0f5c1f9870d00ba085c2fe83d5076a029402d8145034e051c27085050d961c6c30d86b8828f)) (q (ReplayFast.packedGroup 6 0xee057803b00d200240eb86111c8d00ee057803b001202440eb8928812305740578095001a00240eb8091014239040ca8413059e1f7c30685b3019d02460ae80af007602540028009018e05c414d829113f609541b5833502ea030c1598279012203841fa84c901be26b43a886a50639037e00481d7021a27b400481d701bd031e00481d7015e00dc06c80c701bf18446d740d98c223902063c00903ae15bc30880c6819f028400281651c9d02be05780a38142028a057ce3700d21eec722807b015e03dc0ae803b1cca36d47338e6907ba150432340af807601a425480f5028a065c71b8e651cd20c4c2998e6c80770254006803b015e406c26b80cf01b204ac1fb40d9819e00ec05784d7001a025480d861907ed033e01d80af09ae028e00280a31c8902be01d81bb006e04ac00480af1c8a390410d8d3c815f00ec0dd861100d203640678d3f005202ba067c03700120fec108403b800a00241e780cf1c6e033c0958e4501b2029c07b803b02ba01a400680051cca399c6da83dd0a820c34092852c81b3025430783a0819f04ac30880cf021a04ac1fb80691c8e025400686d3203639241868e4e819f01a47238095000a0fdc36980cf1c9206bc0ca40cf80d2391c04a800d0da6406c724855b1c9d02be72a8db11cae156c72e40698f7601a4057860f1c8902be3dd860d00d31e44057809500d21b4c1bd4069815e002410c80cf00d2036404a800d203602bc3d0838a81b304ac7184069819e02bc04a800d03d201a480d86d306f60e2a067c0a1019e184471b40cf815e089404a80090c22394c6da8e6d0da6037c73383711cd103063088e2301ea3922057c095001a02bc3dd80c102263914733860f0b3a39aa060ce5f015f183430880af0f76025472486d31c9902be08987bb13ad02b602980368157025400685fe81470594095409f95f6100483240839e2220bc6f4404b83c6012a022c80d1f9e02bc23c8f1e807f09ac304867b008210941e583bd06de000c13740398efe1f8c38983ab065e249200bc4af087e3ccc01c8017100a3e941f184cb007d005e00b8e8b0e2a00fe0a08f2c80731084005843f100a3e941f1921910821d5c4078f2f087e3ccc01c82591d9e18147ef87b0807314440418641092642cc42a87dd081e00e43a3400b80ba10fc0058f2d0e2a00fc745400b80ba10fc00580450bf210a4298842708da1a1c3428f330d563a2c038809f07864634328825f0472109204fc0711e263ccc2fc805d087e01dc1ec8f2f08ca12ec2b686f91d9e07fc04f82550c8621143fa90cf1bd5027e03b8171021635c464e80e7019e251a022c1131e5a1a1c051400b80ba10fc0058045013d028e79980f50d563a2a04fc05d087e02ac04f8f2d0bce3cbc05182590c0a3b3a055c05d087e002c80a40a3887e002c2ff8095085214c4213846d1e5e027c79684c5111a13243af8935010619c433682911ae202ac3a3409f885214c438a80d91d163ccc03883530549002e2148531001617f400683d71e5a1c5406c8e8b1e66005c0fa83531e5e095437981870dee062c4ed8642806701ac78f8f13022e3b3c0d0805d00663ccc2a0832b1bd500ce00b8e8b003301ac78f8019022601dc04f80331939027e1f783ec81270b642a08f3280d705b424640198342017403580191e3d01ae2a1874710422a546f54019895200640a68607035e0172008c06b1d9e3c4c1668067050e08446b88381071203cc008406b87ae0c0a023c03b0c02024c04f8047014608cc03583d52036294c3d140a3846600ec04f80931e22294c023c093008d027e0a080a3013e024c1178f168147027c11780930c02028a04fc0930c0204ac04f80a380d60f541d4901b08a5027e300812b01263f7c78b4093814201ec04986011fbe1952049c09300f602841ad84d700f602841d3867b0d061c6c0de871f06960582049c093007601ec05086111dcd024e01184d700f6028430083a720361a0c33d871b037a0d2c1708299073d021678b81131e2101ae36b806a80e702140408255019e03b2035c03b008e01ac039807113f6108a039ca530c1a050412d8f3e80d7180401d80471d9a294c7ef819e80cb1a4c270809e808f08cc00bc0471d9e050400b4047808e024c796404783d2011c060805c808f00ec78f912919f600fe0568dea8077011c01f803b02563c4c0328047007604ac0bc803f0d8e0b347988f2d04e60f1464e8deb00ae133c55381e11c8a09dc10b4065808e00fc01d812b1d9d011e363807b007615c401fc611007604ac3638179020a00ec09586c70b4a011c01d812b059a019410b802b007d019602382cd007604ac36380650c1a01ac1098df280d70f14652406580d60574032860d081101960128210808f00ec09581790d8e3b2c01b819f04e60f143258dd500ae322c10982771c6100ee0a08073086a00ec050804700ba006c1e98065036e0cdc05180d720fa0cfc086860d0e8e44b46f940d7a4c6085a051cf17075e37bc1678ba50dba2e7483e8471042d01ce00d860707ea06142c88ade80cb028400bc0171e5900ee30383d3203600ea00bcdeb12263c7c03984350d6a01740568cfb00ca005c06b8275050a0c9c87180a2815b10fc0274073809e02b40398130809f133425484ad0a820f8c79987f10eb21fb4027821700d604c619c8f12809f109c49c80ab0702) (q (ReplayFast.packedGroup 6 0x106c622857700bd00d6518801c8063191400ec0350062007401d80f101e6012c75486110a6d012e01a801d009600d400e803b01e618a401a80a10062007401d80f300a23bd403d82cb0c62198421c40518c2200d6018801d0f7600ec07980090816021401a819f05960116143834e806b00ec079801d0f7600c47918f2d01e23a3c2058005001200d4650840d079e3cf4022825504d21dac67f40458f7600ec079801d00120014018808501e23a3c7968035012a0804102920304760b1c0228f4106920942022ca030cb500d60858255048200ec079801d0f7600c47918f2d081603c47478095000a00241e791351e7a33fc222818d21e20ff431c4031807603cc018801d008a067c3dd803501e23a3c2058f2d022203bc04b8255086a33fc04790f0808b1eec01d80f3006a0dec00e80311e7a025c0298cff04b21132018c01d006201540224031807603cc01a801d014202b40288031041607f202ac03b01e6007401a80a1015a0144112861103fa19847c64051807603cc00e8628808b184417a4035803a00ec0798035008a028432a4045806a00743dd803b01e203cc78b8e8f033e03e43dd803b01e6007479681b7140500d600e87bb007603cc01a8f2d008a00ac10b801d0f7600ec079857f1e2d011600e87bb007603cc52d8f16806b007401d80f30c52007401d80f103d2051401a8045009718440fe4045803a00ec079804500f6007401d80f307810116165834308ae24ac21a81290b2500d600e803b01e6139a00ec1130f76025400680450116024400e80831e52406c3d1401d8122007404580450f7600d402e80d30f5a012c07e821702e20954831404b81221eec01a805d012a022c0228005035e00941688c6c806b024400e81e9008a1eec01d80f30012014c10b802b006a08440974035812a0014048801d007603cc02981ad086a01143dd837b042e00ac04b808b006a33dc22790f0806b1eec00e809100760114079805313f2085a00ec0910f7600d402e808b008a007407e8216803b012c04a81b9001200141e7808b01221eec01a805d0a860074089803b05360cd40288de91e4a33e487280da80a305c4130829b066a002414891ef012a06e40028739058e080c0758051047e01fa028c009052247bc14d8095000a0ed411a81c701d2015402880cb03f204da025c0910f7600d402e801d011601146ea803701a60a6c3e7806a806b00ec07980ad00d201143dd80910076022c306806f01de1144088826104ce0014004804b006a047403f825308ee48a41c888f907c9012e0888261022a03c404a8005076a0cb402581d3026e11f48ee85d50f6901be089800d01063c9c91a8f2880d300ec079805280970254002804b21b10076048808b008a1eec01d80f101e602146f38ecb00d2017408880ef012e095421a8cf71f3243c43ad802500563f3464c801d00de3c742a2884c813306e467b406981221eec02280690115024630880448117011430880450f7600ec07880991d261eec048805d007603c4004800502263a240458aa5079e3a4490d8dc3012a003426782cf0fbe406c27240998c1a0112048c7bb007603c40898e8901162a9404a81b919c203bc21a811104aa03cc0298217159e06dc63e408b8f76486c01d80f11b8603cc0f4808b00a60dec04b82171d22338401584c281171f8401d4069807603cc0428095000a06bc01282d11931011608987bb007603c40798009008a3a947458af91d32028473d807b07ba01a41bd83711d6901a601d80f10f760a04745404582261eec01d80f3008a3d2420b8f1f105e0e92022c7bb007603cc022806901423c4c6f5811101de0954134843519f63e641e6875b0f161f343718f3300a603bc2288009016e04440508217110e0e0408d808b0ab20544035c335143d01a601d80f3008a0dec3dd8095000a002405680691e2637ac0298097035a15bc2338cfb086a1d72034c03b01e6011405680690052029c01d80f306f6025400281ad012e10d439e875909ea37e47ac8d0904b23e62034c03b01e6011403480531afd01a601d80f3008a01ac2a2806880d708940298d9c80d300ec079804500d2014c69640698686025416586910a7e1f3c264878d1fb23f540298cca808b1eec022806900d63bcc02e8f551b2a383403d82cb1f0e11fc3e387a703de07ca035c069008a00ec2a1806b01223b746ed8313105e3bea048c095000a01ec0d7802301220a0c7ae40918132001404a81af0a8603c404882cb0e7102660028095035e01ec70a830d0b3d024603d820b121901ae3dd8ecf1e26041c6b888a70e7101a602287bb0132028c04880691bd63cbc035855519f5028e3dd805d1eaa383403d802901fe3e1a048c7bb102237ac034c095000a00a40d740458f7602540028009014201747898deb079e3cbc02287cf00d208141638be9058501a6050825504d233ec2208f9921fa1c5201dc005007601a4050809102ca390a048c11300d2028404880a31c92134c72640a38f4201a2048c60d014601a6048803b1cbe02bc0488069022638dc0fe82cb018204ac72240c180f639b41a186310b5102be04885370076397c048c12b0076275c089812b012a184404840699ca601a409580d880d302843dd8e40807700ec4f380af012a002403481d70123392436983f680d31844057403b815e057401d87bb0181) (ReplayFast.packedGroup 6 0x882006c44504b20c946fa4009805e393a002c00d00621eec0168027095200740848009067e001401082cf15ce084c1b24021801200143dd80311569002609f8008800b007401887bb001a001464e8deb027a0084013802d0952042404a830b067e3cc428282ef024e26143cb832d02a90036013801d006a3114264848f009200d462284c9001200c43dd802d004e007404a800d1d9e0b3455380c8809300d41048026801300d401887bb004e12a4024804b00123b3c0db8c9c80131eec0188055009200d401680270952007404a800509da002402e837b00b604a420d8c45036e114447b8ed50c960b6c383851b0df22b0202dc027095200d401887bb001201741bd804b00aa00b400e8c6d194628a48be850e8013007401384ed00961eec0188055005a447440b88330012016c636850f1945016e02a8035061a009a004c055006a009c186804b009200c43dd800500120f3c645404b80aa012c3dd80311bd61eec0188055006a00b401384a9003a04f426787a50eea1dbc42f88170a1e4184797837b00b9012e0a5804a80ab012401a80310f76009c2548ed900aa06dc65340558f7600c402a801d004e3ccc276814b1f8501563dd80311be90126016801d0012012401782108097007401384ed006a00c43dd8095000a0024927911d0962132402e853107ea0f942ba8ffe809300d401887bb005a009c254801d00123ccc024837b00ba0c3464e8021042101263dd8031004e00b40048f2f06e237aa021c60d007702fc681403580621eec01381131e3e007401384ed005e044c3dd80310d2637a2018c035005b009c08980310c223d240188611005a009c00e8edd0a1637e401d8223195500ee01680051dba025401384a9003a042407b8129083610d447b841d0d9219c433d862f1eb2087412184bd04aa038a018c02d0f76009c254801d010a3b2c78984ed1bce1f2451482d3043a205c0a5876f00763262016c7bb004e12a400e80a1010a3c4c0db8c99029628a46f34027804e00b4025850a805b02540188027014200b436983a6805b009c3088027006203d404a802d0da60fa2016c02700f600b4025833c805b010c013801d005a1982021c02700f60074175802d006203d4486909c804f1eec018802700aa010c30684188087016c00e8031004e015401780f5012a012402f8c8b00863f7c76c4043806e39d400e81090686018402e81c500861d2c6754061868600dc00e85070a8e11b42f78ceb05223e8a02fc05500be01a402e801d005e243c407810900d606ac0dd806f0106085c0458d051a021cbc03090e481170074017873d0f12243c407818d01620074017873d0eb23d142208863010211b406682910489020e05984711e8a218c682406f803a00bc39e8789200203d404a82690be2085c0d3844324c501ae00e890f101e00bc04a80090376328c0dc8c570882144c8788999042d017e02a8069003a00bc04a800500be08dc65383430e8616a43e782c720ce134c1d8405f80d2017c12081df058e00740178095226a134c39683cd05fd017e034800500120f3c00e81df058e00bc02f82370cb63d1202fc10b04aa090400e802f00be134c30681191a05017e04a91348093016c018802700aa03d4024806b00be0b3c00e813d005e02540028fe90e7a16a408089670ef61fb40af84c9023e3f641fa83ff201e0172035c055059e007404a800d00d61b44306859d1a0501ae07a805f8c1a2124749404980b600c4013805501ea0014004805f009201ac0378ce10fb60f3c748406f881a01bc00e8095000a2bdc3a987cf043a080c1638fdf06b901be00e8095000a1b4486f875280930154024806b80aa0254090406981ea02540224049881a00740178095000a002402487531fde087421a8203033a0272024c01d081a0334024405f803a00c40138055005e03d404a80051d9a3a2402f8cf904d208140348201019a0874068406981ea0014004837280bf016c00e82cf0da1016e018802700aa1eec7658de700b6326407a8e87012a06ec78c8099003a00bc04a80050da206343a382c702061fdc10284c90b62095478890c721e1016e02d80dd1e21016e07a8e871bce007401781bb1e320254120810b226a095408c8cf680ab015478987a11db90156004805503ae37aa02ac0550f7606ec767405581ea007404a80550f763b3c7458f1f059e212479882ef05821f3c0dc8fdf041e1e3467d8f330162017202ac2cf0f763b3c79780550d0a03d404a8fdf01aa3ccc02e843d021d015607a8e8b003a025479882ef05821f3c0dc87750b961cb2013c7bb004e3c4c2d2804b80621a1405540458da61e0a013c031012a1b4c55b82cb003a00241438027042100c63dd803100963c5c0508ee0806300c40228e0e8097011402540519dea0284796404b8f7600d479640458c22012c0cf87bb1bde1eec78b82cb00120112025c7bb014204143dd80a11bde3c5c0288f23001a001400483cf1e7a48d402580550fea1eec0508009000a0f3c79e8095037233fc3d8845880ab1eec78b885f0a5d0146028801d059e27aa028c01d00a20bbc3dd8335003a00bc08480f7012a001479f85a7053606e479e81f719fe1cf43f6851303b6016a028c01d005e28d2025c00502ca3d0201ac0a1043e00d2018c03103d204ac3148f16806300c400e81e9025629b4796403b800a)))) (q (q (ReplayFast.packedGroup 6 0x2e00a800b0023004467d400b802a37ac78f84d10002017421f801507c63e9c005404b82821ac420a84f2808b000402e843d007a33ac1358316807b09a41388ed4807700ac012821700da0164007801b1935005600a860d07ae000402e803d007618142698fdf001200fc7a18045042e144c0c88805194a210408582550c410116000805d00b205c465282550a0616c201ec0150002017401e80371d9601e434286b11daa01140ab80090c96161c6ea40458002017443981b4807b0054306800100ba00f403380450d62010c78c843d01ae000402e843d02e209541928de6808b019c78d8043843615fc10b403d802a1834000805d007a3c6c396843f0afe035a01ec015000201743588317007a05c412a83250afe379a01ec31701ad005600a860d1e223c9c35884d31e4a3b342bf82cd042e26f410d8a7b00ce33e201dc6050372134c39640158c1a00544248df2802b212430683d70002017478d8603059e3f7c00480150a96006c01f872d1e86110422b8e93003f01c40074015800201e42bf82170056086c2d6892a800301d41b08015000204cc00f860d008608647a18df300760dfc107803d09aa016c2618f1a80870d84000801f0c1a010c03a85e9001200547928f111e4e134c37c879500be3b34744853106b1010e000801f0c1a0d8403a85e9001200540218f191bce3c6c2698ecb124611ac42f825513de0392021c00100861584298801f0c1a0d8403a85e9001200540228dc31be237cc1a186f909a60bf46ea40458002010c2b0801f0c1a0d8403a85e90012005416780450df23a447a1821509a61f3c76a89ef0135011616784d10002010c2b0801f06c201d42f480090e9a153419a834310c244fc14d80450e92095430280fa8087007c306836100ea00042f48009002a10c402f84351e863c6c6f986f909a20b3c123401f86c201d400085e9001200547978deb003e3c7c02184a51e25010e1b08075000217a40048335227e3c4c1a18e8b0ac2450c151801c803f01d400085e9003e0d8410c8f31017e083c0444001803e0d8478b801f06c2000467f804b08aa03bc0cf80431e59012e034804a80d7136c16d84bb1365012e00f83611bde005479e800119fe01d40dc819f0596012c06a8683001212ec3d984db05b626ca034c01f06c201d4302819f00a60d3a000c01f06c200046f74005800a0772032c00504fd018600283ea80bf00140f34059800a20ea01cc00500b100be002812c804f001485c400f800a003a00ec005030d0006013801f003a0d840288053042e00ac0008757033e005479e8e8f031a0f34791844500e5009e00f8361003a014402982170056067c00a8f3d0c1a3cfc0ed80a51e45007600f8361002a3cf412c8f17059607cc02987ad05ce3cb200ac015003e0d840138f2c802b005400f8361004e3c5c0cf807500a60072013c601000a01d40c780d50d0a02f433d813308b600e41ce868f098210b41bc401586c209ac319801500ea09ac013824f097e0ef41324027800a01d41358251066a142400f8361031e3c5c791817b1bdd007e1b08027003e017a013c02f00c2007c25480751e22019478c8de705a6014c10b802714f6180c67b8fd922761cc426c867880cb00bc030801f00ea181c2408de6805f007c0178f1100bf294c789401f80be18140dc806b003e12a467d806900ca044412a81b7016a3272035c05f086a03bc032806980d2048a00fc00500be294c00f8065800a3c7c03a8599000a01a402f84a90026326c6f487b3059e084c0328e4280d30014254805f0a6a004c1c0808c80bf017c030c4a90159017e254807500a6085c02f80270421017e2548053042e01d418d8f1f1bd227bc2b7404383d204ac03a8043043202fc67f404383d204ac021404b83d204ac2294027800a0ba41c0401580e209441a381f5002a12e4797401583ea01c41288347002a009c0b8804b1e7a094419a82170056172401b8a5302223c92025c07104a20d1c0fa84b8804f12e478c40158c1a450c3ca91bf00823d0a006c21702f20f4c023860d066e3cfc07e8e928013003402e80151e6600240138f28802b00547a08df51e522954799400d9e660054006402f800a007e03a83d5005d0036794800500be007c653800d11e6341200fc05f00963d0400f8df48097012c6fa405f9db218347a386050da6294c7a0400d801a0a82025c0250095016e23482de808318040204055808e10ca024c029071100c6053803680131084799860d00123d1a00fc01f0062017200fc01f042e095c2d14031881a00940188c111e8900c63008030803f001400f804900ba3ccc00a84711e52012c3b18f40809710340624049803e16dc78e4035a1fe10a2018c60d0da63d1a016c2552406038a00acf33002a329c0128031006a00b43eb8f4112be37d201ac603006a3d0436982d6806b3ccc254808d002a329c0128075014e0be46828f1d04220b1476c4015800a0054174805c802b001400a83d32172085c799802b025210d493040319e6600b47a080711e3a00c42598c451c9e13242474031800a3ccc03883d3194e00941088ed9005f006c007402d9e66009e42482a08043001425340099e6601740048d050042152c76c402180ba3c7400482cd1a0a0a1c033801d8436085a006cf33001a3d1452986b11e810026002843f14a63d0434280bb0012) (q (ReplayFast.packedGroup 6 0x1c4468484350dc23d62005c00500a5002630286031dcd00160008611000a00246bf800b00120004308860f0bf213da005c00b001200043088c291e91002e005800d0d62000400486111eb10036148829b0002012c202400b801605c412a800100f6002430882891eb9002e00480010c22028476e40098002184430780a1001200dc77c806d05361a14358833518523bdc77387971bb60b0c26887cf0e9a1fd437c909f1df617a47794009801200040508611000a01ec301860100161e5c143400b9b3a36246cc84110ada332a004c0050002184430786d30afe366a002c00d000218443078f5b0d0a001400080290c22183c27b86030c023d240da8f58800b003400086110c1e3d6c00680010016184434286b11852394c0008611014e135c0068f5d000a00a48d384c91eb23d2417284450e86342442f8008801b00040508031005218443cb85e2800b002c00080a709ae0284018861107ae10ac7328f870d0a469c2ff86031eaa13244968f6f07ce1be41668d130d32001412588608017000405384d70c2200340058f870c2e001a005c00d0002029c26b8029014200c430880110bf230a4009800f0a163d74358800b1eb2342437c82968027029c26b8f770c2e3d22008c075000200a405080310c22183c36982111eb500360068001014e135c05080310c220f5c2158f870d0a17fc301892d1ede3d5426e87c71066248c706400d801a003e03a8001005202841088030801b0004308860f1d320ab427b400b8002184430b904910c2001c004c001014200c40d08df912463d62003c91d0001000e30384811ead000600580090002000c115828b2376001c10281e30499001e000828b201a000c1158267000d002e250800080131814001400780fe000c14a8000800704ac000c00b000e00240cf80010006003478b4001800e002c0088f230026001c0058009033e37bc169800f00020174033807100da33fc74782170056498c53d8a61086a08c479e4013800e002c0094011800e002c6f787b1002233fc03380139e2e001c0058009033e010c0074011800e002c004819f05a6000402e8a0f087e3a3c19283e300e209543fb82510d5a3c5a006c57f069d0026003800f0016000402e80091e4601342a58cff002200343f883df07fa1cf2008c0131bde280c498400d800e002c0048f2300020134007805d0fda20d40b1821700da0a440b883cf04aa09a479e864119fe218c338846d0cd900260058007001e0f4c1ec803b00123a3c07c8f1680130f4c00e4007800e005c00680371cea0a6c0b8833500223b34301803700da00447668061001e21cc000805d0a86002401e8ceb0bde3752004c3d30a8601e4069901b10fa215c0044011800201742a1854f0e020112006c007001a00543028615001e294c0dc8c9b00223c94135810a802333e4000805d21ca00446f44015801e009400680070016000402e86150f6625a2006c007001e000402e83d307b2182c00d803b001a00540d78e910c1a1a540198e92802b182c0dc800f07b20f4c01d801b000201740d78ce0801b003c000805d04d613a40b8800c800f006400383d3002e005400ec01b003d0056000805d00ee003c01b806513f60a440b88009090615044f48e30800f001c0078a531bd1001e000801900ee005c007800b099e294c00a84db1d9a007402385a70fce001c01d895e803b003c000805d14a601dc2328f250c1a439479388db007648d434a8008802b003c52984cf002a00dc0b880650522120c4578e30802b0f4c038800f00020174305801b007611242988541002a002200cc017001e000402e8019004233ac0138cf907a600743058d010c1a340c0168033a0360022016c5410df2207c67b402794aa003a010c019099e005c007800100ba0084013826903ea00240b8827b042d009e000805d006e3b340b889fb008a02e40044019802e00646f4802119a100764898047091a33aa00cc00100ba006421a8045110a10f46f840198996003c000805d00fa0f8c2a087f100121fb40b18026802f07a4007800100ba00640a28543002e027a00cc019003a009e4fd8216803b00641a981f5008e01c4007860d0592086c78d4019801e000402e80090a820e8c10b81710afe09543b281e9025d005e20187ea802b0d4c15a81a500390046000805d0a86063430f8715006a201440582550eae1e2c0408fd502d20cd4054816f042d003e0058f2d000201740088cfb002a3c7c007843508823cbc30380171226011c0498ece802f000402e800b1e5a004467d80151e3e003c2208f2f0c0e10d474585431bd60b64153870f1d9d003e0058f2d001e133c6f5400f800201740058f2d001e13ec004400f80163cb4000805d10e23a2c038801119f6005478f81f506a6003c116801c801f0f4c1bb80550036003a00ac4cb002d00460058f2d000201740108f1f00223a2c6f5804f087a00cc797401180ba20a400c8f2e8017005400880151e26002c1eb80590bf21a1c00480490e8e1cf44078759007e3b3c00d802d004e085a01fc7430f9e005410882cd00e2021a016c0150016029c31f8c9d00360024000805d007e3cbc22086ab164600b47454049802a0164342868700123c4c000805d0016016c10b83810092138c745805f0c7e3b3a02fc533078a3cba02dc00b002a0f5c036800f003615fc76740599852) (ReplayFast.packedGroup 3 0x3d72007c001001201d4005800e8033001400bc0091ead00560048f488027028403d8edc8013002410380008013004400080a10f2e002435480008013001400080a10022089c00980091dce0f4c80d8efb00a2005477985411bb600dc3cb84cf114e3f4200ac005000202840564013800a000405080111bb600dc02880130be63bca009c0050022014400080a11bb613341ec8227006e10840098cef00c600e4647802312d20a0426d879705b60ce448488c5087a38dc77b81bf202a015c0174013800a10840088051000202846ed84cd006e10fc25788e71df627ec14040118c220002007c5191afd00362a0870100fa))) (q (ReplayFast.packedGroup 2 0x1400c8001014200dc0568ef31dba376c14d842f066a3bec2a087970305001e00280170012003c0038015001200040508edd00f600347ae400f8002002400a822509963d74002800f03420004112800900ce02847ac879700d5003e00a8019001e0024684400f8012003c003843f1bf2001c00080b90026) (q (ReplayFast.packedGroup 1 0x2843cb800d1bf2003c7aa80750016000c6bf8f59005229ec05f8d08801f003400c80011bf2133c03d8f5d0a821f7c32687651eb21bdc12a8040801b) (ReplayFast.packedGroup 0 0x2200240028001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36503 : (runProg 6 (evenMask 217) (s36503,get4 s36503 0) p36503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h58 h67 h74 h85 h89 h99 h116 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s36503 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3658,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z932 u81 81),Z5158,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u51 Z1784 51),(R Z6415 u99 99),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z7246 u74 74) u89 89),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3873,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u85 Z1177 85),Z5342,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u119 Z2019 119),Z6783,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u116 Z2879 116),Z7406,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4757,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1405,Z5872,Z1405,Z1405⟩,⟨(R Z2237 u99 99),Z6966,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u58 Z3176 58),Z7544,(R u58 Z3176 58),(R u58 Z3176 58)⟩⟩,⟨⟨Z666,Z4992,Z666,Z666⟩,⟨(R u32 Z1575 32),Z6151,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),(R Z7120 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3434,(R Z7769 u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3706,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z991,Z5213,Z991,Z991⟩,⟨Z1871,(R Z6514 u89 89),Z1871,Z1871⟩,⟨(R u116 Z2671 116),Z7293,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z297,Z4096,Z297,Z297⟩,⟨(R u32 Z1216 32),Z5591,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),Z6811,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u51 Z3008 51),(R Z7442 u89 89),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z536 u9 9),Z4821,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1444 96),Z5978,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),Z7021,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u119 Z3255 119),Z7589,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z720 u74 74),Z5042,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1624,(R Z6206 u74 74),Z1624,Z1624⟩,⟨(R u48 Z2403 48),Z7150,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3463⟩⟩,⟨⟨⟨Z159,Z3810,Z159,Z159⟩,⟨(R u116 Z1031 116),Z5244,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1934,(R Z6584 u99 99),Z1934,Z1934⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7321 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z346,Z4424,Z346,Z346⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5641,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2131,Z6858,Z2131,Z2131⟩,⟨Z3052,Z7467,Z3052,Z3052⟩⟩,⟨⟨Z573,Z4867,Z573,Z573⟩,⟨Z1482,Z6042,Z1482,Z1482⟩,⟨Z2312,Z7058,Z2312,Z2312⟩,⟨Z3324,Z7617,Z3324,Z3324⟩⟩,⟨⟨Z762,Z5072,Z762,Z762⟩,⟨(R u96 Z1650 96),Z6294,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),(R Z7188 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3533⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3849,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u85 Z1122 85),Z5266,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1971,(R Z6737 u89 89),Z1971,Z1971⟩,⟨(R u119 Z2821 119),Z7355,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z380,Z4652,Z380,Z380⟩,⟨Z1360,Z5743,Z1360,Z1360⟩,⟨Z2189,Z6933,Z2189,Z2189⟩,⟨Z3138,(R Z7515 u89 89),Z3138,Z3138⟩⟩,⟨⟨Z622,Z4927,Z622,Z622⟩,⟨(R u32 Z1532 32),(R Z6104 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,(R Z7086 u99 99),Z2339,Z2339⟩,⟨Z3384,(R Z7707 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5122,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6352,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z7210 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3665,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u51 Z945 51),Z5167,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1819,Z6424,Z1819,Z1819⟩,⟨(R u113 Z2555 113),(R Z7252 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨(R u85 Z1186 85),Z5401,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2039 48),Z6791,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2942 u89 89) u122 122),Z7413,(R (R Z2942 u89 89) u122 122),(R (R Z2942 u89 89) u122 122)⟩⟩,⟨⟨Z512,Z4761,Z512,Z512⟩,⟨(R Z1409 u89 89),(R Z5887 u74 74),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2242,(R (R Z6983 u89 89) u99 99),Z2242,Z2242⟩,⟨(R Z3206 u122 122),Z7551,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z670,Z5003,Z670,Z670⟩,⟨(R u32 Z1581 32),(R Z6170 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2376 112),(R Z7128 u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3445,(R Z7777 u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1015 u52 52),Z5230,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6536 u99 99),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7298 u99 99),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z305,Z4164,Z305,Z305⟩,⟨(R u96 Z1229 96),Z5603,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,(R Z6829 u89 89),Z2083,Z2083⟩,⟨Z3029,Z7446,Z3029,Z3029⟩⟩,⟨⟨Z548,Z4831,Z548,Z548⟩,⟨(R u96 Z1451 96),(R Z5994 u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7596,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z736,Z5059,Z736,Z736⟩,⟨(R u32 Z1632 32),(R Z6230 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2407 48),Z7165,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3491⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3823,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u85 Z1071 85),Z5252,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1950,(R Z6600 u99 99),Z1950,Z1950⟩,⟨Z2774,Z7325,Z2774,Z2774⟩⟩,⟨⟨(R Z351 u67 67),Z4452,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1312,Z5658,Z1312,Z1312⟩,⟨Z2136,(R Z6890 u89 89),Z2136,Z2136⟩,⟨(R u116 Z3086 116),Z7488,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z588,Z4878,Z588,Z588⟩,⟨(R u85 Z1501 85),Z6052,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2319,Z7066,Z2319,Z2319⟩,⟨Z3328,(R (R Z7688 u89 89) u99 99),Z3328,Z3328⟩⟩,⟨⟨Z768,Z5091,Z768,Z768⟩,⟨(R u96 Z1654 96),Z6310,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),(R (R Z7193 u74 74) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u85 Z1127 85),Z5287,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1975,Z6746,Z1975,Z1975⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7365 u99 99),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z401,Z4668,Z401,Z401⟩,⟨Z1372,Z5750,Z1372,Z1372⟩,⟨Z2202,Z6944,Z2202,Z2202⟩,⟨Z3147,Z7523,Z3147,Z3147⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4934,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z6118,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2343,Z7093,Z2343,Z2343⟩,⟨Z3395,(R Z7716 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z883,Z5138,Z883,Z883⟩,⟨Z1751,(R Z6368 u99 99),Z1751,Z1751⟩,⟨(R u112 Z2479 112),(R Z7217 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z957 u17 17),Z5184,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1844 u52 52),Z6444,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7260 u74 74) u99 99),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5479,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u48 Z2047 48),Z6798,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u58 Z2965 58),Z7418,(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨Z520,Z4773,Z520,Z520⟩,⟨Z1413,Z5951,Z1413,Z1413⟩,⟨(R u48 Z2253 48),Z6994,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3211,(R Z7578 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z679,Z5016,Z679,Z679⟩,⟨(R u96 Z1601 96),(R Z6180 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2386 112),Z7135,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3451,(R Z7790 u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1021,Z5236,Z1021,Z1021⟩,⟨(R Z1922 u117 117),Z6552,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7307,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z310,Z4228,Z310,Z310⟩,⟨(R u96 Z1238 96),Z5625,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6834 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3038,(R Z7453 u99 99),Z3038,Z3038⟩⟩,⟨⟨(R Z559 u67 67),Z4839,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1458 96),Z6004,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,(R Z7046 u74 74),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7603 u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z740,Z5064,Z740,Z740⟩,⟨(R u32 Z1642 32),(R Z6250 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R (R Z7177 u74 74) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3500⟩⟩,⟨⟨⟨Z184,Z3829,Z184,Z184⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5258,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z1955,Z6646,Z1955,Z1955⟩,⟨Z2778,(R Z7343 u89 89),Z2778,Z2778⟩⟩,⟨⟨Z357,Z4488,Z357,Z357⟩,⟨Z1324,Z5712,Z1324,Z1324⟩,⟨(R u58 Z2156 58),(R Z6904 u74 74),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3108,Z7493,Z3108,Z3108⟩⟩,⟨⟨Z600,Z4905,Z600,Z600⟩,⟨Z1508,(R Z6068 u99 99),Z1508,Z1508⟩,⟨Z2329,Z7072,Z2329,Z2329⟩,⟨Z3339,(R Z7695 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z773,Z5104,Z773,Z773⟩,⟨(R u96 Z1658 96),(R Z6316 u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),(R Z7200 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3561⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3864,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 Z1131 85),Z5303,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1990,(R (R Z6755 u74 74) u99 99),Z1990,Z1990⟩,⟨Z2840,Z7381,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z443 65),Z4732,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1380,Z5816,Z1380,Z1380⟩,⟨Z2209,Z6951,Z2209,Z2209⟩,⟨(R Z3155 u117 117),Z7530,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z651,Z4957,Z651,Z651⟩,⟨(R u96 Z1556 96),(R Z6134 u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2347,(R Z7098 u99 99),Z2347,Z2347⟩,⟨Z3415,(R Z7734 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5142,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1761,Z6393,Z1761,Z1761⟩,⟨(R u112 Z2483 112),(R Z7222 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3699,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5197,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1859,(R (R Z6498 u89 89) u99 99),Z1859,Z1859⟩,⟨(R u116 Z2667 116),(R Z7267 u74 74),(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z293,Z3984,Z293,Z293⟩,⟨(R u119 Z1194 119),Z5537,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2061 112),(R Z6807 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u58 (R (R Z2971 u50 50) u57 57) 58),(R (R Z7435 u89 89) u99 99),(R u58 (R (R Z2971 u50 50) u57 57) 58),(R u58 (R (R Z2971 u50 50) u57 57) 58)⟩⟩,⟨⟨Z530,Z4781,Z530,Z530⟩,⟨(R u32 Z1430 32),(R Z5964 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2261 48),(R Z7007 u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3236 u55 55),(R Z7583 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z705,Z5024,Z705,Z705⟩,⟨(R u96 Z1605 96),(R Z6194 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2390 112),(R Z7140 u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3456⟩⟩,⟨⟨⟨Z148,Z3762,Z148,Z148⟩,⟨(R u116 Z1025 116),Z5240,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1927,(R Z6570 u99 99),Z1927,Z1927⟩,⟨Z2750,Z7312,Z2750,Z2750⟩⟩,⟨⟨(R Z322 u5 5),Z4296,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1247 96),Z5634,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2119,(R Z6849 u99 99),Z2119,Z2119⟩,⟨(R Z3047 u115 115),(R Z7460 u99 99),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z564 u67 67),Z4854,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1473,Z6030,Z1473,Z1473⟩,⟨Z2307,Z7053,Z2307,Z2307⟩,⟨Z3317,Z7610,Z3317,Z3317⟩⟩,⟨⟨Z747,Z5068,Z747,Z747⟩,⟨(R u96 Z1646 96),Z6266,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),(R Z7181 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3514⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3842,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1114,Z5262,Z1114,Z1114⟩,⟨Z1959,(R Z6720 u89 89),Z1959,Z1959⟩,⟨(R Z2782 u117 117),(R Z7348 u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z375,Z4572,Z375,Z375⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),Z5726,(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6918,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7500,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4915,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1521 32),Z6082,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,Z7080,Z2335,Z2335⟩,⟨Z3375,(R (R Z7700 u89 89) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5117,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z6330,Z1712,Z1712⟩,⟨(R u48 Z2471 48),(R Z7205 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3595⟩⟩,⟨⟨⟨Z261,Z3869,Z261,Z261⟩,⟨Z1147,Z5307,Z1147,Z1147⟩,⟨Z2007,(R Z6770 u99 99),Z2007,Z2007⟩,⟨(R Z2866 u52 52),Z7401,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z471,Z4742,Z471,Z471⟩,⟨Z1395,Z5866,Z1395,Z1395⟩,⟨Z2225,Z6961,Z2225,Z2225⟩,⟨(R u58 Z3163 58),(R Z7537 u99 99),(R u58 Z3163 58),(R u58 Z3163 58)⟩⟩,⟨⟨Z658,Z4981,Z658,Z658⟩,⟨(R u96 Z1560 96),Z6139,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),Z7105,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3424,Z7743,Z3424,Z3424⟩⟩,⟨⟨Z923,Z5146,Z923,Z923⟩,⟨(R u51 Z1773 51),Z6410,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2508 113),(R (R (R Z7239 u74 74) u89 89) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3660,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z933 u81 81),Z5160,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u51 Z1785 51),(R Z6416 u99 99),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R Z7247 u74 74) u89 89),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3874,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5353,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u119 Z2023 119),(R Z6784 u99 99),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2930 113),Z7409,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4758,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1406,Z5875,Z1406,Z1406⟩,⟨Z2238,Z6969,Z2238,Z2238⟩,⟨Z3182,Z7545,Z3182,Z3182⟩⟩,⟨⟨Z667,Z4993,Z667,Z667⟩,⟨(R u32 Z1576 32),Z6152,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),(R Z7121 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3436,(R Z7771 u99 99),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z992,Z5217,Z992,Z992⟩,⟨Z1873,(R Z6526 u89 89),Z1873,Z1873⟩,⟨(R u116 Z2672 116),Z7294,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z298,Z4104,Z298,Z298⟩,⟨(R u32 Z1218 32),Z5592,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),Z6813,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,(R Z7443 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R Z538 u9 9),Z4828,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1445 96),Z5980,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),(R Z7037 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3256,Z7590,Z3256,Z3256⟩⟩,⟨⟨Z721,Z5056,Z721,Z721⟩,⟨(R u32 Z1627 32),(R Z6214 u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2404 48),Z7153,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3465⟩⟩,⟨⟨⟨Z160,Z3813,Z160,Z160⟩,⟨(R u116 Z1035 116),Z5245,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1936,(R Z6594 u99 99),Z1936,Z1936⟩,⟨(R (R Z2759 u50 50) u53 53),Z7322,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z347 u67 67),Z4432,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5645,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2133,Z6885,Z2133,Z2133⟩,⟨(R u58 Z3055 58),Z7469,(R u58 Z3055 58),(R u58 Z3055 58)⟩⟩,⟨⟨Z579,Z4871,Z579,Z579⟩,⟨Z1485,Z6046,Z1485,Z1485⟩,⟨Z2313,(R Z7059 u99 99),Z2313,Z2313⟩,⟨Z3325,Z7625,Z3325,Z3325⟩⟩,⟨⟨Z764,Z5077,Z764,Z764⟩,⟨(R u96 Z1651 96),Z6298,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),(R Z7189 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u85 Z1124 85),Z5267,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1972,Z6738,Z1972,Z1972⟩,⟨(R u119 Z2822 119),Z7357,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z391,Z4656,Z391,Z391⟩,⟨Z1362,Z5744,Z1362,Z1362⟩,⟨Z2191,(R Z6935 u89 89),Z2191,Z2191⟩,⟨Z3141,(R Z7517 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z628,Z4928,Z628,Z628⟩,⟨(R u32 Z1533 32),Z6106,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,Z7087,Z2340,Z2340⟩,⟨Z3385,(R Z7710 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5127,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6358 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R Z7213 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3666,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u51 Z946 51),Z5173,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1820,Z6430,Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R Z7255 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z282,Z3878,Z282,Z282⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5417,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u48 Z2041 48),Z6793,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u58 Z2958 58),(R Z7414 u99 99),(R u58 Z2958 58),(R u58 Z2958 58)⟩⟩,⟨⟨Z517,Z4763,Z517,Z517⟩,⟨(R Z1410 u89 89),Z5891,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2243 48),(R Z6985 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3207 u122 122),Z7559,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z671,Z5007,Z671,Z671⟩,⟨(R u32 Z1582 32),(R Z6172 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2377 112),Z7129,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3446,(R Z7780 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1016,Z5232,Z1016,Z1016⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6538,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7299,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z307,Z4172,Z307,Z307⟩,⟨(R u96 Z1232 96),Z5610,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2084,(R (R Z6830 u89 89) u99 99),Z2084,Z2084⟩,⟨Z3031,Z7448,Z3031,Z3031⟩⟩,⟨⟨Z550,Z4832,Z550,Z550⟩,⟨(R u96 Z1452 96),(R Z5996 u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),(R Z7043 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7597 u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z737,Z5060,Z737,Z737⟩,⟨(R u32 Z1633 32),Z6234,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2408 48),(R Z7173 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3493⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3826,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u85 Z1076 85),Z5253,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1951,Z6602,Z1951,Z1951⟩,⟨Z2775,Z7327,Z2775,Z2775⟩⟩,⟨⟨(R Z352 u67 67),Z4456,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1315,Z5687,Z1315,Z1315⟩,⟨(R u58 Z2144 58),(R Z6892 u99 99),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u116 Z3087 116),(R Z7490 u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z590,Z4884,Z590,Z590⟩,⟨Z1502,(R Z6058 u89 89),Z1502,Z1502⟩,⟨Z2326,Z7068,Z2326,Z2326⟩,⟨Z3333,(R Z7689 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z770,Z5097,Z770,Z770⟩,⟨(R u96 Z1655 96),(R Z6313 u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R Z7194 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u85 Z1128 85),Z5289,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1976,(R Z6750 u74 74),Z1976,Z1976⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7368 u99 99),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z403,Z4700,Z403,Z403⟩,⟨Z1374,Z5788,Z1374,Z1374⟩,⟨Z2203,Z6946,Z2203,Z2203⟩,⟨Z3150,Z7524,Z3150,Z3150⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4935,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z6120,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2344,Z7094,Z2344,Z2344⟩,⟨Z3397,(R Z7717 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z894,Z5139,Z894,Z894⟩,⟨Z1753,Z6370,Z1753,Z1753⟩,⟨(R u112 Z2480 112),(R (R Z7218 u74 74) u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3677,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,Z5185,Z967,Z967⟩,⟨(R u116 Z1856 116),Z6446,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R Z7263 u74 74) u99 99),(R (R (R u51 Z2600 51) u52 52) u55 55),(R (R (R u51 Z2600 51) u52 52) u55 55)⟩⟩,⟨⟨Z290,Z3884,Z290,Z290⟩,⟨Z1191,Z5508,Z1191,Z1191⟩,⟨(R u48 Z2048 48),Z6799,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u58 (R (R Z2967 u50 50) u57 57) 58),Z7421,(R u58 (R (R Z2967 u50 50) u57 57) 58),(R u58 (R (R Z2967 u50 50) u57 57) 58)⟩⟩,⟨⟨Z521,Z4774,Z521,Z521⟩,⟨(R u32 Z1419 32),Z5954,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),(R Z7001 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3233 u55 55),(R (R Z7579 u89 89) u99 99),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z694,Z5019,Z694,Z694⟩,⟨(R u96 Z1602 96),(R Z6182 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2387 112),Z7136,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3452,(R Z7796 u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨(R u116 Z1022 116),Z5237,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1923 u117 117),Z6562,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2734,(R Z7309 u89 89),Z2734,Z2734⟩⟩,⟨⟨Z318,Z4232,Z318,Z318⟩,⟨(R u96 Z1241 96),Z5630,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,(R Z6838 u89 89),Z2110,Z2110⟩,⟨Z3041,(R Z7454 u99 99),Z3041,Z3041⟩⟩,⟨⟨(R Z560 u67 67),Z4849,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1463,Z6010,Z1463,Z1463⟩,⟨Z2302,(R Z7048 u74 74),Z2302,Z2302⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7604 u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z741,Z5065,Z741,Z741⟩,⟨(R u96 Z1643 96),Z6254,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2427,(R Z7178 u74 74),Z2427,Z2427⟩,Z3505⟩⟩,⟨⟨⟨Z185,Z3830,Z185,Z185⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5259,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1956,Z6650,Z1956,Z1956⟩,⟨Z2779,(R (R Z7344 u89 89) u99 99),Z2779,Z2779⟩⟩,⟨⟨Z366,Z4492,Z366,Z366⟩,⟨(R u58 Z1327 58),Z5720,(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨Z2164,(R (R Z6906 u74 74) u89 89),Z2164,Z2164⟩,⟨Z3109,Z7494,Z3109,Z3109⟩⟩,⟨⟨Z611,Z4910,Z611,Z611⟩,⟨(R u85 Z1512 85),Z6070,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2330,(R Z7073 u99 99),Z2330,Z2330⟩,⟨Z3351,(R Z7696 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z774,Z5105,Z774,Z774⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6318,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2465 48),(R Z7201 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3866,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1137,Z5304,Z1137,Z1137⟩,⟨Z1992,Z6764,Z1992,Z1992⟩,⟨(R (R Z2861 u52 52) u55 55),Z7397,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨(R u65 Z447 65),Z4733,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,Z5837,Z1383,Z1383⟩,⟨Z2212,Z6952,Z2212,Z2212⟩,⟨(R Z3156 u117 117),(R Z7531 u99 99),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z654,Z4969,Z654,Z654⟩,⟨(R u96 Z1557 96),(R Z6136 u99 99),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2348,Z7099,Z2348,Z2348⟩,⟨Z3417,(R Z7736 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5143,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1762,Z6394,Z1762,Z1762⟩,⟨(R u112 Z2484 112),(R Z7225 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3701,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5198,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1860 116),(R (R Z6500 u89 89) u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2668 116),(R Z7270 u74 74),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z294,Z4024,Z294,Z294⟩,⟨(R u32 Z1209 32),Z5540,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),Z6808,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2999,(R Z7436 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z531,Z4782,Z531,Z531⟩,⟨(R u32 Z1431 32),Z5966,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),(R Z7008 u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u119 Z3248 119),(R Z7586 u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z706,Z5027,Z706,Z706⟩,⟨(R u96 Z1606 96),(R (R Z6198 u74 74) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2399,(R Z7143 u99 99),Z2399,Z2399⟩,Z3458⟩⟩,⟨⟨⟨Z149,Z3763,Z149,Z149⟩,⟨(R u116 Z1028 116),Z5241,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1929,(R Z6571 u99 99),Z1929,Z1929⟩,⟨Z2754,Z7315,Z2754,Z2754⟩⟩,⟨⟨(R Z323 u5 5),Z4344,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1250,Z5635,Z1250,Z1250⟩,⟨Z2121,(R Z6851 u99 99),Z2121,Z2121⟩,⟨(R Z3049 u115 115),Z7461,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z565,Z4861,Z565,Z565⟩,⟨Z1476,(R Z6034 u74 74),Z1476,Z1476⟩,⟨Z2308,Z7054,Z2308,Z2308⟩,⟨Z3319,Z7611,Z3319,Z3319⟩⟩,⟨⟨Z748,Z5069,Z748,Z748⟩,⟨(R u96 Z1647 96),Z6274,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),(R Z7183 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3515⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3845,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1115,Z5263,Z1115,Z1115⟩,⟨Z1960,(R Z6731 u74 74),Z1960,Z1960⟩,⟨(R Z2783 u117 117),(R Z7351 u89 89),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z377,Z4596,Z377,Z377⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),Z5727,(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6919,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7512 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z4916,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1522 32),Z6094,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2336,Z7082,Z2336,Z2336⟩,⟨Z3376,(R (R Z7703 u89 89) u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5118,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z6342,Z1723,Z1723⟩,⟨(R u112 Z2472 112),(R (R Z7206 u74 74) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3596⟩⟩,⟨⟨⟨Z262,Z3870,Z262,Z262⟩,⟨Z1148,Z5308,Z1148,Z1148⟩,⟨(R u119 Z2013 119),Z6779,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7402 u99 99),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z472,Z4744,Z472,Z472⟩,⟨Z1396,Z5868,Z1396,Z1396⟩,⟨Z2231,(R Z6962 u99 99),Z2231,Z2231⟩,⟨(R u58 Z3164 58),(R Z7538 u99 99),(R u58 Z3164 58),(R u58 Z3164 58)⟩⟩,⟨⟨Z660,Z4983,Z660,Z660⟩,⟨(R u96 Z1561 96),Z6142,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2352 48),Z7106,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3427,Z7749,Z3427,Z3427⟩⟩,⟨⟨Z926,Z5147,Z926,Z926⟩,⟨Z1774,Z6412,Z1774,Z1774⟩,⟨(R u113 Z2509 113),(R (R Z7240 u74 74) u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z934 u81 81),Z5163,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1787 u33 33),Z6418,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R (R Z7248 u74 74) u99 99),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3875,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u119 Z1181 119),Z5368,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z2025 u99 99),Z6785,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u113 Z2933 113),Z7410,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4759,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1407 u89 89),Z5879,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2239 u99 99),Z6970,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3193,Z7547,Z3193,Z3193⟩⟩,⟨⟨Z668,Z4996,Z668,Z668⟩,⟨(R u32 Z1578 32),Z6162,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z7123 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3437,(R Z7774 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1001,Z5222,Z1001,Z1001⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6530 u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2673 116),(R Z7296 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z299,Z4124,Z299,Z299⟩,⟨(R u32 Z1219 32),Z5599,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),Z6816,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3026,(R Z7444 u99 99),Z3026,Z3026⟩⟩,⟨⟨Z539,Z4829,Z539,Z539⟩,⟨(R u96 Z1446 96),(R Z5986 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),(R Z7039 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3260,Z7592,Z3260,Z3260⟩⟩,⟨⟨(R Z723 u74 74),Z5057,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1628 32),(R Z6216 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),Z7156,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3467⟩⟩,⟨⟨⟨Z161,Z3816,Z161,Z161⟩,⟨Z1036,Z5247,Z1036,Z1036⟩,⟨Z1943,(R Z6596 u99 99),Z1943,Z1943⟩,⟨Z2771,(R Z7323 u99 99),Z2771,Z2771⟩⟩,⟨⟨(R Z348 u67 67),Z4444,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5649,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2134,Z6887,Z2134,Z2134⟩,⟨(R u58 Z3056 58),Z7481,(R u58 Z3056 58),(R u58 Z3056 58)⟩⟩,⟨⟨Z580,Z4873,Z580,Z580⟩,⟨(R Z1490 u21 21),Z6048,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2314,Z7061,Z2314,Z2314⟩,⟨Z3326,Z7626,Z3326,Z3326⟩⟩,⟨⟨Z765,Z5078,Z765,Z765⟩,⟨(R u96 Z1652 96),Z6300,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R (R Z7191 u74 74) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u85 Z1125 85),Z5272,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1973,(R Z6739 u99 99),Z1973,Z1973⟩,⟨(R u119 Z2823 119),(R Z7362 u99 99),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z392,Z4660,Z392,Z392⟩,⟨Z1363,Z5745,Z1363,Z1363⟩,⟨Z2193,(R Z6937 u99 99),Z2193,Z2193⟩,⟨Z3143,(R Z7520 u89 89),Z3143,Z3143⟩⟩,⟨⟨Z634,Z4930,Z634,Z634⟩,⟨(R u32 Z1534 32),Z6110,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,Z7088,Z2341,Z2341⟩,⟨Z3392,(R Z7711 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5128,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,Z6362,Z1749,Z1749⟩,⟨(R u112 Z2477 112),(R Z7214 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z954 51),Z5178,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1822,Z6432,Z1822,Z1822⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7257 u74 74) u99 99),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z287,Z3879,Z287,Z287⟩,⟨(R u85 Z1188 85),Z5436,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2044 48),(R Z6795 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u58 Z2959 58),Z7415,(R u58 Z2959 58),(R u58 Z2959 58)⟩⟩,⟨⟨Z518,Z4769,Z518,Z518⟩,⟨Z1411,Z5895,Z1411,Z1411⟩,⟨(R u48 Z2247 48),(R Z6987 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3208,Z7560,Z3208,Z3208⟩⟩,⟨⟨Z676,Z5014,Z676,Z676⟩,⟨(R u96 Z1599 96),(R Z6174 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2378 112),Z7130,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3447,(R Z7781 u99 99),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3752,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1018,Z5233,Z1018,Z1018⟩,⟨Z1899,Z6542,Z1899,Z1899⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7302,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z308,Z4204,Z308,Z308⟩,⟨(R u96 Z1235 96),Z5615,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6831 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3032,Z7451,Z3032,Z3032⟩⟩,⟨⟨Z554,Z4833,Z554,Z554⟩,⟨(R u96 Z1456 96),Z5998,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),(R (R Z7044 u74 74) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7598 u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z738,Z5062,Z738,Z738⟩,⟨(R u32 Z1636 32),Z6238,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),(R Z7174 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3495⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3827,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5254,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1953,Z6622,Z1953,Z1953⟩,⟨Z2776,Z7330,Z2776,Z2776⟩⟩,⟨⟨Z353,Z4460,Z353,Z353⟩,⟨(R u58 Z1316 58),Z5693,(R u58 Z1316 58),(R u58 Z1316 58)⟩,⟨Z2145,Z6894,Z2145,Z2145⟩,⟨(R Z3101 u122 122),Z7491,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z591,Z4903,Z591,Z591⟩,⟨(R u85 Z1506 85),Z6062,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2327,Z7069,Z2327,Z2327⟩,⟨Z3335,(R Z7690 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z771,Z5100,Z771,Z771⟩,⟨(R u96 Z1656 96),(R Z6314 u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),(R Z7195 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3559⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3862,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1129 85),Z5290,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1977,(R Z6751 u74 74),Z1977,Z1977⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7369 u99 99),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z404,Z4704,Z404,Z404⟩,⟨Z1375,Z5809,Z1375,Z1375⟩,⟨Z2204,(R Z6948 u89 89),Z2204,Z2204⟩,⟨(R Z3152 u117 117),Z7526,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4939,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),(R Z6126 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2345,(R Z7096 u89 89),Z2345,Z2345⟩,⟨Z3399,(R Z7732 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5140,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1755,Z6374,Z1755,Z1755⟩,⟨(R u112 Z2481 112),(R Z7219 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3688,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5186,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1857,Z6448,Z1857,Z1857⟩,⟨(R u116 Z2665 116),(R (R Z7264 u74 74) u99 99),(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z291,Z3885,Z291,Z291⟩,⟨(R u119 Z1192 119),Z5511,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2050 48),Z6804,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u58 (R (R Z2968 u50 50) u57 57) 58),Z7422,(R u58 (R (R Z2968 u50 50) u57 57) 58),(R u58 (R (R Z2968 u50 50) u57 57) 58)⟩⟩,⟨⟨Z522,Z4775,Z522,Z522⟩,⟨(R u32 Z1425 32),Z5958,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2259 48),(R Z7002 u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3234,(R Z7580 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z695,Z5020,Z695,Z695⟩,⟨(R u96 Z1603 96),(R Z6184 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),(R Z7137 u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3454⟩⟩,⟨⟨⟨Z146,Z3760,Z146,Z146⟩,⟨Z1023,Z5238,Z1023,Z1023⟩,⟨Z1924,Z6566,Z1924,Z1924⟩,⟨Z2748,Z7310,Z2748,Z2748⟩⟩,⟨⟨Z320,Z4236,Z320,Z320⟩,⟨(R u96 Z1244 96),Z5632,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2113,(R Z6839 u99 99),Z2113,Z2113⟩,⟨Z3044,(R Z7456 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R Z562 u67 67),Z4850,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1466,Z6022,Z1466,Z1466⟩,⟨Z2305,(R Z7051 u74 74),Z2305,Z2305⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7605,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z745,Z5066,Z745,Z745⟩,⟨(R u96 Z1644 96),(R Z6258 u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),(R (R Z7179 u74 74) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3510⟩⟩,⟨⟨⟨Z186,Z3831,Z186,Z186⟩,⟨Z1095,Z5260,Z1095,Z1095⟩,⟨Z1957,Z6686,Z1957,Z1957⟩,⟨Z2780,(R Z7345 u89 89),Z2780,Z2780⟩⟩,⟨⟨Z372,Z4496,Z372,Z372⟩,⟨(R (R Z1354 u74 74) u89 89),Z5722,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2183 u122 122),(R (R Z6908 u74 74) u99 99),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3115,Z7496,Z3115,Z3115⟩⟩,⟨⟨(R Z612 u74 74),Z4911,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1515 u89 89),Z6074,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2331,Z7075,Z2331,Z2331⟩,⟨Z3352,(R (R Z7697 u89 89) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z775,Z5110,Z775,Z775⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6322,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2466 48),(R Z7202 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3579⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3867,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1140,Z5305,Z1140,Z1140⟩,⟨(R Z2002 u55 55),Z6765,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2864 u55 55),Z7398,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u65 Z450 65),Z4734,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1385,Z5852,Z1385,Z1385⟩,⟨Z2214,Z6958,Z2214,Z2214⟩,⟨(R Z3157 u117 117),(R Z7532 u99 99),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z656,Z4970,Z656,Z656⟩,⟨(R u96 Z1558 96),Z6137,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2349 48),Z7100,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3418,(R Z7739 u99 99),Z3418,Z3418⟩⟩,⟨⟨Z920,Z5144,Z920,Z920⟩,⟨Z1763,(R Z6406 u89 89),Z1763,Z1763⟩,⟨(R u112 Z2485 112),(R Z7226 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3703,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z989,Z5203,Z989,Z989⟩,⟨(R u116 Z1864 116),(R Z6502 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2669 116),(R Z7273 u74 74),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z295,Z4032,Z295,Z295⟩,⟨(R u32 Z1212 32),Z5541,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2065 112),(R Z6809 u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u51 Z3004 51),(R Z7437 u89 89),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z533 u9 9),Z4786,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1432 32),Z5970,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),Z7009,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u119 Z3252 119),(R Z7587 u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z707,Z5029,Z707,Z707⟩,⟨(R u96 Z1607 96),(R (R Z6200 u74 74) u99 99),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2401,(R Z7144 u99 99),Z2401,Z2401⟩,Z3460⟩⟩,⟨⟨⟨Z150,Z3764,Z150,Z150⟩,⟨Z1029,Z5242,Z1029,Z1029⟩,⟨Z1930,(R Z6574 u99 99),Z1930,Z1930⟩,⟨(R (R Z2755 u50 50) u53 53),Z7318,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z326 u5 5),Z4352,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1255,Z5636,Z1255,Z1255⟩,⟨Z2122,(R Z6854 u99 99),Z2122,Z2122⟩,⟨(R Z3050 u115 115),Z7463,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z567,Z4862,Z567,Z567⟩,⟨Z1478,(R Z6036 u74 74),Z1478,Z1478⟩,⟨Z2310,Z7055,Z2310,Z2310⟩,⟨Z3321,Z7613,Z3321,Z3321⟩⟩,⟨⟨Z749,Z5070,Z749,Z749⟩,⟨(R u96 Z1648 96),Z6288,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R Z7186 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3528⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3847,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1119 u21 21),Z5264,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1962,Z6734,Z1962,Z1962⟩,⟨(R Z2784 u117 117),(R Z7352 u89 89),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z378,Z4604,Z378,Z378⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),Z5733,(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6921 u89 89),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3132,(R (R Z7513 u89 89) u99 99),Z3132,Z3132⟩⟩,⟨⟨Z618,Z4924,Z618,Z618⟩,⟨(R u32 Z1523 32),Z6098,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2337,(R Z7084 u89 89),Z2337,Z2337⟩,⟨Z3378,(R (R Z7704 u89 89) u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5119,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6346,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z7207 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3613⟩⟩,⟨⟨⟨Z263,Z3871,Z263,Z263⟩,⟨(R Z1173 u55 55),Z5310,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2017 119),Z6780,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7403,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z475,Z4751,Z475,Z475⟩,⟨Z1403,Z5870,Z1403,Z1403⟩,⟨Z2234,Z6963,Z2234,Z2234⟩,⟨Z3167,Z7539,Z3167,Z3167⟩⟩,⟨⟨Z663,Z4984,Z663,Z663⟩,⟨(R u32 Z1573 32),Z6149,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),(R Z7118 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3432,Z7761,Z3432,Z3432⟩⟩,⟨⟨Z927,Z5152,Z927,Z927⟩,⟨(R u51 Z1775 51),(R Z6413 u99 99),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2518 113),(R (R Z7241 u74 74) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z5165,Z936,Z936⟩,⟨Z1818,Z6422,Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R Z7249 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z277,Z3876,Z277,Z277⟩,⟨(R u85 Z1185 85),Z5388,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2038 48),Z6786,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),(R Z7412 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4760,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1408 u89 89),Z5883,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2241 u99 99),(R Z6982 u89 89),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3205 u122 122),Z7550,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z669,Z5002,Z669,Z669⟩,⟨(R u32 Z1580 32),Z6166,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2375 112),(R Z7126 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3439,(R Z7775 u99 99),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1014 u52 52),Z5224,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6534 u99 99),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2674 116),Z7297,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z300,Z4148,Z300,Z300⟩,⟨(R u32 Z1221 32),Z5601,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),Z6817,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3028,Z7445,Z3028,Z3028⟩⟩,⟨⟨Z541,Z4830,Z541,Z541⟩,⟨(R u96 Z1450 96),Z5990,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),(R Z7040 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3264,Z7595,Z3264,Z3264⟩⟩,⟨⟨Z735,Z5058,Z735,Z735⟩,⟨(R u32 Z1629 32),(R Z6226 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2406 48),Z7157,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3488⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3817,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u85 Z1070 85),Z5249,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1948,(R Z6598 u99 99),Z1948,Z1948⟩,⟨Z2773,Z7324,Z2773,Z2773⟩⟩,⟨⟨(R Z349 u67 67),Z4448,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1307,Z5652,Z1307,Z1307⟩,⟨Z2135,Z6888,Z2135,Z2135⟩,⟨(R Z3077 u52 52),Z7482,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z586,Z4874,Z586,Z586⟩,⟨(R u85 Z1500 85),Z6050,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2315,Z7063,Z2315,Z2315⟩,⟨Z3327,Z7632,Z3327,Z3327⟩⟩,⟨⟨Z767,Z5083,Z767,Z767⟩,⟨(R u96 Z1653 96),(R Z6306 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),(R Z7192 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3553⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3859,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1126 85),Z5280,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1974,Z6741,Z1974,Z1974⟩,⟨(R u119 Z2833 119),(R Z7363 u99 99),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z400,Z4664,Z400,Z400⟩,⟨Z1371,Z5746,Z1371,Z1371⟩,⟨Z2200,Z6939,Z2200,Z2200⟩,⟨Z3144,(R Z7522 u99 99),Z3144,Z3144⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4932,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z6114,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,Z7090,Z2342,Z2342⟩,⟨Z3394,(R Z7713 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5133,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1750,(R Z6366 u99 99),Z1750,Z1750⟩,⟨(R u112 Z2478 112),(R (R Z7216 u74 74) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3670,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u51 Z956 51),Z5183,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R Z1843 u52 52),Z6442,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z7258 u74 74) u99 99),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z288,Z3880,Z288,Z288⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5459,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2045 48),(R Z6797 u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u58 Z2962 58),Z7416,(R u58 Z2962 58),(R u58 Z2962 58)⟩⟩,⟨⟨Z519,Z4771,Z519,Z519⟩,⟨(R Z1412 u89 89),(R Z5918 u99 99),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2249 48),(R Z6992 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3210 u122 122),Z7566,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z678,Z5015,Z678,Z678⟩,⟨(R u96 Z1600 96),(R Z6178 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2385 112),Z7132,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3449,(R Z7789 u99 99),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u116 Z1019 116),Z5235,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1920 u117 117),Z6550,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7305,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z309,Z4212,Z309,Z309⟩,⟨(R u96 Z1236 96),Z5618,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6832 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3035,Z7452,Z3035,Z3035⟩⟩,⟨⟨Z557,Z4836,Z557,Z557⟩,⟨(R u96 Z1457 96),Z6002,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2292,(R Z7045 u74 74),Z2292,Z2292⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7600 u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z739,Z5063,Z739,Z739⟩,⟨(R u32 Z1640 32),Z6242,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2410 48),(R Z7175 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3496⟩⟩,⟨⟨⟨Z183,Z3828,Z183,Z183⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5256,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z1954,Z6634,Z1954,Z1954⟩,⟨Z2777,Z7331,Z2777,Z2777⟩⟩,⟨⟨Z354,Z4464,Z354,Z354⟩,⟨(R u58 Z1317 58),Z5707,(R u58 Z1317 58),(R u58 Z1317 58)⟩,⟨(R u58 Z2146 58),(R Z6903 u74 74),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3105,(R Z7492 u99 99),Z3105,Z3105⟩⟩,⟨⟨Z599,Z4904,Z599,Z599⟩,⟨(R u85 Z1507 85),(R Z6066 u99 99),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2328,(R Z7071 u89 89),Z2328,Z2328⟩,⟨Z3337,(R Z7692 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z772,Z5103,Z772,Z772⟩,⟨(R u96 Z1657 96),(R Z6315 u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),(R Z7197 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u85 Z1130 85),Z5298,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1988,(R (R Z6753 u74 74) u89 89),Z1988,Z1988⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7375,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z405,Z4708,Z405,Z405⟩,⟨Z1376,Z5814,Z1376,Z1376⟩,⟨Z2205,(R Z6950 u99 99),Z2205,Z2205⟩,⟨(R Z3153 u117 117),Z7529,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z650,Z4942,Z650,Z650⟩,⟨(R u96 Z1549 96),Z6130,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2346,Z7097,Z2346,Z2346⟩,⟨Z3412,(R Z7733 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5141,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1760,Z6382,Z1760,Z1760⟩,⟨(R u112 Z2482 112),(R Z7220 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3697,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5192,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u116 Z1858 116),(R Z6494 u89 89),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2666 116),(R Z7265 u74 74),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z292,Z3886,Z292,Z292⟩,⟨(R u119 Z1193 119),Z5516,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2058 112),Z6805,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u58 (R (R Z2970 u50 50) u57 57) 58),(R Z7434 u89 89),(R u58 (R (R Z2970 u50 50) u57 57) 58),(R u58 (R (R Z2970 u50 50) u57 57) 58)⟩⟩,⟨⟨Z529,Z4779,Z529,Z529⟩,⟨(R u32 Z1426 32),(R Z5962 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2260 48),(R Z7004 u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3235 u55 55),(R Z7581 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z697,Z5022,Z697,Z697⟩,⟨(R u96 Z1604 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2389 112),(R Z7138 u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3455⟩⟩,⟨⟨⟨Z147,Z3761,Z147,Z147⟩,⟨(R u116 Z1024 116),Z5239,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1925,(R Z6569 u99 99),Z1925,Z1925⟩,⟨Z2749,(R Z7311 u99 99),Z2749,Z2749⟩⟩,⟨⟨(R Z321 u5 5),Z4288,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1245 96),Z5633,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2116,(R Z6848 u99 99),Z2116,Z2116⟩,⟨(R Z3046 u115 115),(R Z7459 u99 99),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z563 u67 67),Z4853,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1472,Z6026,Z1472,Z1472⟩,⟨Z2306,(R Z7052 u74 74),Z2306,Z2306⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7607,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z746,Z5067,Z746,Z746⟩,⟨(R u96 Z1645 96),Z6262,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),(R Z7180 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3512⟩⟩,⟨⟨⟨Z187,Z3832,Z187,Z187⟩,⟨Z1113,Z5261,Z1113,Z1113⟩,⟨Z1958,Z6718,Z1958,Z1958⟩,⟨(R Z2781 u117 117),(R Z7346 u89 89),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z374,Z4536,Z374,Z374⟩,⟨(R (R Z1355 u89 89) u122 122),Z5723,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R Z2184 u74 74),(R Z6910 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3121,Z7499,Z3121,Z3121⟩⟩,⟨⟨(R Z613 u74 74),Z4912,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1520 32),Z6076,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2332,Z7077,Z2332,Z2332⟩,⟨Z3372,(R (R Z7698 u89 89) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z777,Z5116,Z777,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6324,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2468 48),(R (R Z7204 u74 74) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3589⟩⟩,⟨⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1141,Z5306,Z1141,Z1141⟩,⟨(R u119 Z2006 119),Z6766,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7400 u89 89),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4741,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1394,Z5862,Z1394,Z1394⟩,⟨Z2218,(R Z6960 u89 89),Z2218,Z2218⟩,⟨Z3158,(R Z7534 u99 99),Z3158,Z3158⟩⟩,⟨⟨Z657,Z4979,Z657,Z657⟩,⟨(R u96 Z1559 96),Z6138,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2350 48),Z7102,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3420,(R Z7740 u99 99),Z3420,Z3420⟩⟩,⟨⟨Z922,Z5145,Z922,Z922⟩,⟨(R u51 Z1771 51),(R Z6408 u89 89),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2487 112),(R (R Z7238 u74 74) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3704,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z990,Z5211,Z990,Z990⟩,⟨(R Z1866 u99 99),(R Z6506 u89 89),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u116 Z2670 116),(R Z7285 u74 74),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z296,Z4072,Z296,Z296⟩,⟨(R u32 Z1215 32),Z5561,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z6810,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u51 Z3007 51),(R Z7439 u89 89),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z534 u9 9),Z4804,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1440 96),Z5974,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),Z7017,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u119 Z3254 119),(R Z7588 u99 99),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z718 u74 74),Z5037,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1608 96),(R Z6202 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),Z7145,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3462⟩⟩,⟨⟨⟨Z158,Z3789,Z158,Z158⟩,⟨(R u116 Z1030 116),Z5243,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1931,(R Z6576 u99 99),Z1931,Z1931⟩,⟨(R (R Z2756 u50 50) u53 53),Z7319,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z329,Z4404,Z329,Z329⟩,⟨(R (R Z1275 u9 9) u17 17),Z5638,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2130,(R Z6855 u99 99),Z2130,Z2130⟩,⟨(R Z3051 u115 115),Z7466,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z568,Z4863,Z568,Z568⟩,⟨Z1479,Z6038,Z1479,Z1479⟩,⟨Z2311,(R Z7057 u89 89),Z2311,Z2311⟩,⟨Z3323,Z7616,Z3323,Z3323⟩⟩,⟨⟨Z761,Z5071,Z761,Z761⟩,⟨(R u96 Z1649 96),Z6290,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),(R Z7187 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3531⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3848,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1121,Z5265,Z1121,Z1121⟩,⟨Z1969,Z6735,Z1969,Z1969⟩,⟨(R Z2785 u117 117),(R Z7353 u99 99),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z379,Z4632,Z379,Z379⟩,⟨(R (R Z1359 u74 74) u122 122),Z5738,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z6923 u99 99),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3135,(R Z7514 u89 89),Z3135,Z3135⟩⟩,⟨⟨Z621,Z4926,Z621,Z621⟩,⟨(R u32 Z1531 32),(R Z6102 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z7085,Z2338,Z2338⟩,⟨Z3380,(R Z7705 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5120,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6350,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z7208 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3614⟩⟩,⟨⟨⟨Z267,Z3872,Z267,Z267⟩,⟨(R u85 Z1175 85),Z5312,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2018,(R Z6782 u89 89),Z2018,Z2018⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7404,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z478,Z4755,Z478,Z478⟩,⟨Z1404,Z5871,Z1404,Z1404⟩,⟨(R Z2236 u99 99),Z6964,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u58 Z3175 58),Z7541,(R u58 Z3175 58),(R u58 Z3175 58)⟩⟩,⟨⟨Z665,Z4985,Z665,Z665⟩,⟨(R u32 Z1574 32),Z6150,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),(R (R Z7119 u89 89) u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3433,Z7762,Z3433,Z3433⟩⟩,⟨⟨(R Z931 u81 81),Z5157,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u51 Z1782 51),(R Z6414 u99 99),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R Z7243 u74 74) u89 89),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36503 ok36503)
