import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s37493 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 3506477) (lf 134150485098510) (lf 2113570)) (node (lf 11879702673) (lf 7527028270378879615000) (lf 9224263840848648126502) (lf 11879702673)) (node (lf 14027432133) (lf 7822230229749414133804) (lf 14027432133) (lf 14027432133)) (node (lf 132506789388457) (lf 1157522970835828758) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 47832447049751) (lf 3195219) (lf 97859890528276) (lf 47832447049751)) (node (lf 101717107859607) (lf 7379409283991684235292) (lf 9224480049914646020200) (lf 101717107859607)) (node (lf 9003002018649834406084) (lf 7527172400960118521908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576181) (lf 1107983375673507890) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86440483642843358226989070) (lf 3359103) (lf 9224110709665224228886) (lf 86440483642843358226989070)) (node (lf 4094074909) (lf 8043699236229295472668) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 9371927884122838220872) (lf 14564270233) (lf 14564270233)) (node (lf 13946297033705294348346) (lf 9076473698983914684424) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 97318121824421) (lf 9371630615761105649680) (lf 1107994367903711258) (lf 97318121824421)) (node (lf 178126521434181) (lf 7895981175048344272936) (lf 178126521434181) (lf 178126521434181)) (node (lf 778333) (lf 88520752545804) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 127550328307724) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109962438246537) (lf 3359031) (lf 945846087204503566) (lf 109962438246537)) (node (lf 133603213615283) (lf 6715398552731947221016) (lf 9224254840246463135794) (lf 133603213615283)) (node (lf 5436465169) (lf 8855274919476792344620) (lf 5436465169) (lf 5436465169)) (node (lf 16175112365) (lf 107762944606234) (lf 16175112365) (lf 16175112365))) (node (node (lf 31337759301653) (lf 3440993) (lf 801731996492808212) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 7822176177757792567324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65427317907527) (lf 9372080995515052818484) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023543) (lf 945864784204152902) (lf 2023543) (lf 2023543))) (node (node (lf 1319069) (lf 981868287690563608) (lf 7748515298953851863062) (lf 1319069)) (node (lf 4228341815) (lf 6862945487022662680606) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356819) (lf 9298140911126400680014) (lf 138003676356819) (lf 138003676356819)) (node (lf 1711438235534573660) (lf 8560027915313891016712) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 8560118005452542083208) (lf 7600815242275805528080) (lf 8560036937906308562980) (lf 8560118005452542083208)) (node (lf 118211393167559) (lf 9371756729744811786280) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 135250735710220) (lf 1810649) (lf 1810649)) (node (lf 3522833) (lf 891802890870751244) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1216014782356914191) (lf 3522881) (lf 1044932977064558606) (lf 1216014782356914191)) (node (lf 101716973740197) (lf 6863008534118911098904) (lf 7748524331441874059332) (lf 101716973740197)) (node (lf 16174948497) (lf 7896161321232462676012) (lf 16174948497) (lf 16174948497)) (node (lf 17114734767) (lf 801730896981164065) (lf 17114734767) (lf 17114734767))) (node (node (lf 32437673631771) (lf 3285391) (lf 1044942872669356052) (lf 32437673631771)) (node (lf 12416622761) (lf 7600842270470639566876) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 7896161326730020814902) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 141303620632680) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125355869667493) (lf 1116979577059827742) (lf 801730896981164058) (lf 125355869667493)) (node (lf 17114325175) (lf 7896026205547059920926) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 16375881857) (lf 6241755165) (lf 6241755165)) (node (lf 14093889002893577470014) (lf 9076599799773481287688) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 12684992677) (lf 7600896307069098344464) (lf 9224254832549881741348) (lf 12684992677)) (node (lf 99135754527527676485877768) (lf 8043681228427855724584) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908965) (lf 127554154201102) (lf 1908965) (lf 1908965)) (node (lf 3244315) (lf 1044932977064558604) (lf 3244315) (lf 3244315)))) (node (node (node (lf 114359947894920) (lf 3424585) (lf 1108000964973576206) (lf 114359947894920)) (node (lf 65424767508519) (lf 8043681219631762702360) (lf 1098993771087544390) (lf 65424767508519)) (node (lf 48933972369477) (lf 8043699246124900122670) (lf 48933972369477) (lf 48933972369477)) (node (lf 1974449) (lf 891803996489564198) (lf 1974449) (lf 1974449))) (node (node (lf 85837127663781805736280076) (lf 3473785) (lf 135256305745940) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 7822239228152575868956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901719) (lf 8043708259921224646714) (lf 8120901719) (lf 8120901719)) (node (lf 13872528070709319761976) (lf 945830694041534472) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 26940786663461) (lf 1144026463994478627) (lf 882803388063301658) (lf 26940786663461)) (node (lf 1564833) (lf 8043708244528061857822) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 1157532865501102088) (lf 6376054863) (lf 6376054863)) (node (lf 2105597) (lf 9224479997138087886856) (lf 2105597) (lf 2105597))) (node (node (lf 1433767) (lf 6862891440528599253016) (lf 7305712385186817523750) (lf 1433767)) (node (lf 7969930299079227113608) (lf 9298239969427482083368) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892519) (lf 108862456250388) (lf 1892519) (lf 1892519)) (node (lf 3178789) (lf 1126035154961088524) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 40134926016521) (lf 3440943) (lf 91262015455246) (lf 40134926016521)) (node (lf 16174686381) (lf 9371702677753190219800) (lf 9224317884044176670758) (lf 16174686381)) (node (lf 5436465223) (lf 9150395803058917769260) (lf 5436465223) (lf 5436465223)) (node (lf 136905372803273) (lf 1044923634303172630) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1252047979033116695) (lf 3342675) (lf 127550328356884) (lf 1252047979033116695)) (node (lf 105015642841239) (lf 7895918118056491204636) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269653364932) (lf 9371846808334429126708) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205973) (lf 891820487016497220) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 86441664369572614550765582) (lf 3473791) (lf 7748380190965030502422) (lf 86441664369572614550765582)) (node (lf 8389107741) (lf 7896161312436369653788) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278171) (lf 9372081006510169096264) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204713140411) (lf 882780298318921736) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 97318121824393) (lf 6641530507245635469328) (lf 1108000964973576218) (lf 97318121824393)) (node (lf 1026937276964864197) (lf 7527055300772736909352) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 761937) (lf 141298250317836) (lf 761937) (lf 761937)) (node (lf 3178761) (lf 801723200399654924) (lf 3178761) (lf 3178761)))) (node (node (node (lf 42333143965709) (lf 3506487) (lf 1125990074983677966) (lf 42333143965709)) (node (lf 133053122248883) (lf 7600842268271616311320) (lf 9076689894855773044786) (lf 133053122248883)) (node (lf 7583965257) (lf 7822320301741961707564) (lf 7583965257) (lf 7583965257)) (node (lf 16980418765) (lf 127550328414234) (lf 16980418765) (lf 16980418765))) (node (node (lf 84626873552489231146975240) (lf 3539297) (lf 1044926379994693652) (lf 84626873552489231146975240)) (node (lf 3825655833) (lf 6715389547731715719196) (lf 3825655833) (lf 3825655833)) (node (lf 103366625961301253300994070) (lf 7896044233139708969014) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975031351) (lf 1107994370789785670) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 319523) (lf 927827290380066844) (lf 8560181045397803286550) (lf 319523)) (node (lf 4228309039) (lf 6641602572536254922782) (lf 4228309039) (lf 4228309039)) (node (lf 137453853442267) (lf 9372026969911710318676) (lf 137453853442267) (lf 137453853442267)) (node (lf 1711438235534327868) (lf 7231871349203642138632) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1433773) (lf 7379472327789397770256) (lf 7231925407792333471780) (lf 1433773)) (node (lf 126458200129735) (lf 7600878305864728363048) (lf 126458200129735) (lf 126458200129735)) (node (lf 1777873) (lf 88520752545806) (lf 1777873) (lf 1777873)) (node (lf 3326229) (lf 1125990074983677964) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9346855575561) (lf 3227973) (lf 891820483057057806) (lf 9346855575561)) (node (lf 134702322573477) (lf 8043600154838469885976) (lf 9224263857341322543172) (lf 134702322573477)) (node (lf 185823237144659) (lf 9371927868729675431980) (lf 185823237144659) (lf 185823237144659)) (node (lf 139654084739278) (lf 945846092506480676) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 1270046982769180699) (lf 3457393) (lf 945864778902454292) (lf 1270046982769180699)) (node (lf 16711622825) (lf 7379508363183486566428) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 9371927874227233570870) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805189939383) (lf 135256305745953) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30239724216359) (lf 927836086473162787) (lf 1044925280483049498) (lf 30239724216359)) (node (lf 516157) (lf 7600896314765679738910) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 88519812956168) (lf 16980353243) (lf 16980353243)) (node (lf 17114816759) (lf 9224254817156718952456) (lf 17114816759) (lf 17114816759))) (node (node (lf 12684992677) (lf 7822320286348798918672) (lf 9076689887159191650340) (lf 12684992677)) (node (lf 128106595147973) (lf 7896125290236420390952) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007269) (lf 135250735710222) (lf 2007269) (lf 2007269)) (node (lf 3375389) (lf 134153572483084) (lf 3375389) (lf 3375389)))) (node (node (node (lf 29139004497941) (lf 3162443) (lf 1126027458379579406) (lf 29139004497941)) (node (lf 65424633258023) (lf 9371864807339775852568) (lf 9224416980828165046342) (lf 65424633258023)) (node (lf 46734814781461) (lf 9372080992216517935150) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 141303620091942) (lf 16846332147) (lf 16846332147))) (node (node (lf 120958896832669) (lf 3219847) (lf 801723200399687702) (lf 120958896832669)) (node (lf 16845873339) (lf 7527109337371195686940) (lf 16845873339) (lf 16845873339)) (node (lf 5973385241) (lf 8043735281518988918842) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812360888) (lf 74768535683080) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 26940786663433) (lf 1144031961552699427) (lf 134152364376090) (lf 26940786663433)) (node (lf 1548449) (lf 9150566932148176764958) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 1157540562082611208) (lf 6375989279) (lf 6375989279)) (node (lf 3187075) (lf 97859890429964) (lf 3187075) (lf 3187075))) (node (node (lf 3288719405) (lf 7895909108658213191704) (lf 9076599816266155704358) (lf 3288719405)) (node (lf 7181295693) (lf 9372080988917983051816) (lf 7181295693) (lf 7181295693)) (node (lf 1908841) (lf 141301337702420) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 97859890479118) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1188989886728896521) (lf 3162419) (lf 127550328356878) (lf 1188989886728896521)) (node (lf 1466419) (lf 7379472332187444281368) (lf 1108019659892768806) (lf 1466419)) (node (lf 12322848423588720590862) (lf 7822239236948668891180) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9150666052579048063176) (lf 1157560354231730198) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 118209782210711) (lf 3424599) (lf 747687700647411732) (lf 118209782210711)) (node (lf 105015642742935) (lf 9297870667660967264284) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 7822347327737772490804) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664330421) (lf 1044942872669356065) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 122058542678175) (lf 702640709056036880) (lf 9224119716864478986262) (lf 122058542678175)) (node (lf 16980091067) (lf 9371909845535072895004) (lf 16980091067) (lf 16980091067)) (node (lf 8255168603) (lf 9371900864724097204300) (lf 8255168603) (lf 8255168603)) (node (lf 140204578857147) (lf 134149545607176) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 97318121808009) (lf 8043483056850111528976) (lf 1126027458379579418) (lf 97318121808009)) (node (lf 125358554316997) (lf 9371729708147047514152) (lf 125358554316997) (lf 125358554316997)) (node (lf 1056849) (lf 107760797122572) (lf 1056849) (lf 1056849)) (node (lf 3244301) (lf 91262015455244) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1207006483456327693) (lf 3473723) (lf 945847186716147726) (lf 1207006483456327693)) (node (lf 31339638579237) (lf 6862999526919656341528) (lf 9076743938051301589042) (lf 31339638579237)) (node (lf 14027448521) (lf 9150485875051465343020) (lf 14027448521) (lf 14027448521)) (node (lf 138554573095084) (lf 16375881754) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 84628054252200188107194376) (lf 3260771) (lf 882803388063301652) (lf 84628054252200188107194376)) (node (lf 8120639541) (lf 7822194192156302082076) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 7822320307239519846454) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537855774774) (lf 134154512121889) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10773132750418941878306) (lf 1144000075715076124) (lf 1098993767866318870) (lf 10773132750418941878306)) (node (lf 8523341871) (lf 6862972508620426952734) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 9372026973210245202010) (lf 6241869909) (lf 6241869909)) (node (lf 139105067049149) (lf 1098969577670623240) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1417261) (lf 8855211853688846254096) (lf 1098976176619536420) (lf 1417261)) (node (lf 57729259987013) (lf 7379535391378320605224) (lf 57729259987013) (lf 57729259987013)) (node (lf 1712289) (lf 90168610816014) (lf 1712289) (lf 1712289)) (node (lf 3293463) (lf 945847186716147724) (lf 3293463) (lf 3293463)))) (node (node (node (lf 26939175837705) (lf 3162439) (lf 1107993268392067086) (lf 26939175837705)) (node (lf 9002857885867424759972) (lf 7822257240352062128152) (lf 9224317900536851087428) (lf 9002857885867424759972)) (node (lf 133605092925651) (lf 7527082325669036064814) (lf 133605092925651) (lf 133605092925651)) (node (lf 139653413453998) (lf 141303620075556) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 15944730714125) (lf 3211639) (lf 1126008766681628692) (lf 15944730714125)) (node (lf 67624059232307) (lf 7896017197248293535772) (lf 67624059232307) (lf 67624059232307)) (node (lf 8191327264458147414166) (lf 7896107285733515526202) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150697582724241866934) (lf 801715503818178568) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100617059377319) (lf 981883680853491747) (lf 801731996492808218) (lf 100617059377319)) (node (lf 499761) (lf 8855274911780210950174) (lf 499761) (lf 499761)) (node (lf 16980353229) (lf 88519813054472) (lf 16980353229) (lf 16980353229)) (node (lf 17114783967) (lf 8560235080896750436360) (lf 17114783967) (lf 17114783967))) (node (node (lf 11142112670088899641358) (lf 9371873810140984098832) (lf 9076743930354720194596) (lf 11142112670088899641358)) (node (lf 128107668906183) (lf 9150512894450206359592) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 10804740116) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 1044950569250865164) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1243022086335823893) (lf 3293515) (lf 747680004065902612) (lf 1243022086335823893)) (node (lf 93694038668630720082395158) (lf 8043744270026546003992) (lf 1099005866520936530) (lf 93694038668630720082395158)) (node (lf 12544200349672429617172) (lf 7822239241346715402292) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16577880275) (lf 882803392157089842) (lf 16577880275) (lf 16577880275))) (node (node (lf 17044242358287) (lf 3342715) (lf 1125982378402201622) (lf 17044242358287)) (node (lf 16845856947) (lf 8855274910680699322396) (lf 16845856947) (lf 16845856947)) (node (lf 14564384981) (lf 8855419042361449857082) (lf 14564384981) (lf 14564384981)) (node (lf 2056315) (lf 891787497707831304) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241161) (lf 1144034160575987747) (lf 945863679390810138) (lf 57727112241161)) (node (lf 2105529) (lf 9372062969021915398174) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 134151224229896) (lf 17114587355) (lf 17114587355)) (node (lf 3252619) (lf 135247849177100) (lf 3252619) (lf 3252619))) (node (node (lf 3288703017) (lf 6641539518842936737816) (lf 8560172046994641551398) (lf 3288703017)) (node (lf 181426532761676) (lf 7600842279266732589100) (lf 181426532761676) (lf 181426532761676)) (node (lf 66527500509225) (lf 16375881748) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 16374726670) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 110512261177481) (lf 3326259) (lf 747687700647411726) (lf 110512261177481)) (node (lf 1378133375302656034) (lf 7895981166252251250712) (lf 7748515314347014651954) (lf 1378133375302656034)) (node (lf 1712209) (lf 7379535393577343860780) (lf 1712209) (lf 1712209)) (node (lf 9150666052579047833768) (lf 97859890585626) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117659959230615) (lf 3539291) (lf 1044925280483049492) (lf 117659959230615)) (node (lf 9076653869361651925158) (lf 6715371533333206204444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641470487) (lf 8043744285419708792884) (lf 52232641470487) (lf 52232641470487)) (node (lf 9298276040563618382004) (lf 134153572483105) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 270365) (lf 927820693310300176) (lf 8560090973405255712790) (lf 270365)) (node (lf 12684992669) (lf 9371927859933582409756) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694811) (lf 9371927886321861476428) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052860663316666) (lf 6567779555349635563528) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 128105521160329) (lf 6862900443329807499280) (lf 6567788577942053109796) (lf 128105521160329)) (node (lf 1468220762757857351) (lf 7600869298665473605672) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 127554154201100) (lf 1827033) (lf 1827033)) (node (lf 3408145) (lf 16374775820) (lf 3408145) (lf 3408145)))) (node (node (node (lf 43432789811215) (lf 3408193) (lf 1125991174495322126) (lf 43432789811215)) (node (lf 33538661720085) (lf 7822230218754297856024) (lf 9224416969833048768562) (lf 33538661720085)) (node (lf 16174948557) (lf 8043699245025388494892) (lf 16174948557) (lf 16174948557)) (node (lf 17114734823) (lf 747687700647411745) (lf 17114734823) (lf 17114734823))) (node (node (lf 972865490711134344) (lf 3211625) (lf 134152364376084) (lf 972865490711134344)) (node (lf 12416639157) (lf 9371720694350722990108) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415255) (lf 7822338321638029361206) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672231) (lf 1108000967859552338) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1315079681447600162) (lf 918821190502735902) (lf 1108019658819026966) (lf 1315079681447600162)) (node (lf 12819325087) (lf 7896017198347805163550) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 9372081032898448162936) (lf 6241820749) (lf 6241820749)) (node (lf 16980353213) (lf 7305712368694143107080) (lf 16980353213) (lf 16980353213))) (node (node (lf 1351112876781576204) (lf 8043564121643404345360) (lf 7748515306650433257508) (lf 1351112876781576204)) (node (lf 57729259986953) (lf 7527172394363048755240) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 141299189956622) (lf 1892581) (lf 1892581)) (node (lf 3473689) (lf 1125991174495322124) (lf 3473689) (lf 3473689)))) (node (node (node (lf 82209907429036952849072140) (lf 3293511) (lf 1107994367903711246) (lf 82209907429036952849072140)) (node (lf 1098981675520925860) (lf 7527172385566955733016) (lf 1108019661906034756) (lf 1098981675520925860)) (node (lf 133055269994707) (lf 7600896323561772761134) (lf 133055269994707) (lf 133055269994707)) (node (lf 13577380161131920359472) (lf 801732003941990438) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 51129237069837) (lf 3342711) (lf 1126015363751493652) (lf 51129237069837)) (node (lf 67624193450011) (lf 9371756723147742019612) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798001593970114710) (lf 9371846811632964010042) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417176) (lf 738665108095483912) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 126455515512999) (lf 981886979388424227) (lf 1044926379994693658) (lf 126455515512999)) (node (lf 96718788214909369626001440) (lf 8043681222930297585694) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 747672313591545864) (lf 6376087639) (lf 6376087639)) (node (lf 1056893) (lf 9076842994153359736840) (lf 1056893) (lf 1056893))) (node (node (lf 11879702695) (lf 6198808653873847435288) (lf 1108019659758551076) (lf 11879702695)) (node (lf 114912455598217) (lf 9371900844932887904296) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 97859890585620) (lf 15638257863) (lf 15638257863)) (node (lf 3440927) (lf 1108013059601661964) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1237015) (lf 3490125) (lf 1107967979624251412) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 6346391615862070296604) (lf 1126034061355073618) (lf 93696104730988573316399126)) (node (lf 134705007206611) (lf 7822257255745224917044) (lf 134705007206611) (lf 134705007206611)) (node (lf 16309182643) (lf 945853789087875122) (lf 16309182643) (lf 16309182643))) (node (node (lf 52228882915343) (lf 3441021) (lf 7305649325995941199894) (lf 52228882915343)) (node (lf 4094124077) (lf 8043681221830785957916) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 9150666026733141884986) (lf 14564368585) (lf 14564368585)) (node (lf 69827243630651) (lf 1125974681820758024) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 89462576903014139050622984) (lf 6862873421732043227152) (lf 1126007667169984538) (lf 89462576903014139050622984)) (node (lf 9445588753034933305504) (lf 7379472340983537303592) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 10804641804) (lf 14967038111) (lf 14967038111)) (node (lf 3318163) (lf 97859890479116) (lf 3318163) (lf 3318163))) (node (node (lf 7583703081) (lf 6420223625954293252120) (lf 7748524314949199642662) (lf 7583703081)) (node (lf 5436448781) (lf 6862999537914772619308) (lf 5436448781) (lf 5436448781)) (node (lf 1621361843598065704) (lf 88520752578582) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3457321) (lf 747680004065902606) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 1122313) (lf 3522861) (lf 1107967979624251406) (lf 1122313)) (node (lf 16174686383) (lf 7600815246673852039192) (lf 8560235097389424853030) (lf 16174686383)) (node (lf 14832738501) (lf 7896017206044386557996) (lf 14832738501) (lf 14832738501)) (node (lf 136904835899593) (lf 882794047717539862) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1252030385236410391) (lf 3227987) (lf 107756703137812) (lf 1252030385236410391)) (node (lf 135802102669479) (lf 7526983236581629083676) (lf 1126035163148402806) (lf 135802102669479)) (node (lf 990910679573217476) (lf 7600959377255090946100) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 134706483601589) (lf 1157560356110778418) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86441664234464075638292494) (lf 3383707) (lf 6567788570245471715350) (lf 86441664234464075638292494)) (node (lf 8389107765) (lf 9371864809538799108124) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 9298239987019668127816) (lf 16711884953) (lf 16711884953)) (node (lf 13946306040904549089338) (lf 738665108095582216) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 101716168335525) (lf 5829873768000938803216) (lf 1126008766681628698) (lf 101716168335525)) (node (lf 178126521466949) (lf 9371720700947792756776) (lf 178126521466949) (lf 178126521466949)) (node (lf 778329) (lf 141297310679052) (lf 778329) (lf 778329)) (node (lf 3482023) (lf 16374726668) (lf 3482023) (lf 3482023)))) (node (node (node (lf 109962438312073) (lf 3408183) (lf 1044925280483049486) (lf 109962438312073)) (node (lf 133603213631667) (lf 6862972505321892069400) (lf 7748524321546269409330) (lf 133603213631667)) (node (lf 5436448841) (lf 9371783753541599313964) (lf 5436448841) (lf 5436448841)) (node (lf 16980517069) (lf 108862456250394) (lf 16980517069) (lf 16980517069))) (node (node (lf 31337759285257) (lf 3473761) (lf 882796790993436692) (lf 31337759285257)) (node (lf 1515577) (lf 7895963154052764991516) (lf 1515577) (lf 1515577)) (node (lf 65427317907479) (lf 7379535399074901999670) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827109511255) (lf 1157540566243360838) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319065) (lf 711654505380560924) (lf 1098986071284809750) (lf 1319065)) (node (lf 4228341807) (lf 7527028273677414498334) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051474) (lf 9371927887421373104206) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1711438235534573628) (lf 9076536749378697986056) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 8560118009301034123400) (lf 6420241635954756255760) (lf 1098969579549671460) (lf 8560118009301034123400)) (node (lf 127007486189767) (lf 6863008542915004121128) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810641) (lf 137449758998540) (lf 1810641) (lf 1810641)) (node (lf 3178773) (lf 945846087204503564) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1216014783430656015) (lf 3547567) (lf 134152364376078) (lf 1216014783430656015)) (node (lf 134702591025331) (lf 7527091320773662916632) (lf 8560181070686570725444) (lf 134702591025331)) (node (lf 1728595) (lf 9371900847131911159852) (lf 1728595) (lf 1728595)) (node (lf 16174932143) (lf 801730904430362660) (lf 16174932143) (lf 16174932143))) (node (node (lf 50029859676187) (lf 3375473) (lf 134153572483092) (lf 50029859676187)) (node (lf 12416622745) (lf 8043564128240474112028) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 9371900852629469298742) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421719) (lf 1157560359734657128) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125356406538405) (lf 1134993975837745182) (lf 882795691481792538) (lf 125356406538405)) (node (lf 12819226783) (lf 8043600158137004769310) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 137449759055994) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711704186634616894) (lf 9224173752363426136072) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1417381) (lf 8043618164838932889616) (lf 7748524313849688014884) (lf 1417381)) (node (lf 99135754527527676485861384) (lf 9371846801737359360040) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 141302814277646) (lf 16443580645) (lf 16443580645)) (node (lf 3277083) (lf 134152364376076) (lf 3277083) (lf 3277083)))) (node (node (node (lf 114361021759633) (lf 3457353) (lf 1126015363751493646) (lf 114361021759633)) (node (lf 34638307680295) (lf 9371846792941266337816) (lf 9224317901636362715206) (lf 34638307680295)) (node (lf 48933972369429) (lf 8043708253324154880046) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175145169) (lf 1044926379994693665) (lf 16175145169) (lf 16175145169))) (node (node (lf 85837127663781805736230924) (lf 3506553) (lf 137455329034260) (lf 85837127663781805736230924)) (node (lf 11585104751533025091610) (lf 8043600157037493141532) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401625) (lf 8855364999165921312826) (lf 5973401625) (lf 5973401625)) (node (lf 136905775554793) (lf 1044909887320080392) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31338833174565) (lf 981897974504865827) (lf 891810587452260378) (lf 31338833174565)) (node (lf 2105535) (lf 8043735266125826129950) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 891801246032773128) (lf 8523604055) (lf 8523604055)) (node (lf 2105593) (lf 82464848592908) (lf 2105593) (lf 2105593))) (node (node (lf 1564847) (lf 7379400274593406222360) (lf 7748434242956652068902) (lf 1564847)) (node (lf 8560262142083443769480) (lf 9372026945722454507560) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781959) (lf 141300532297748) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 82464848642062) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 40134926082057) (lf 3457327) (lf 97859890528270) (lf 40134926082057)) (node (lf 11879653521) (lf 6420241640352802766872) (lf 1099005863568146470) (lf 11879653521)) (node (lf 6375989319) (lf 9371756731943835041836) (lf 6375989319) (lf 6375989319)) (node (lf 136905372803241) (lf 1157552657650221078) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 100615985504407) (lf 3391829) (lf 16374775828) (lf 100615985504407)) (node (lf 100617327796375) (lf 8043492070646436053020) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854716100) (lf 7822338320538517733428) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905641205941) (lf 1157533969039278148) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 104464343359638) (lf 3506559) (lf 8560036930209727168534) (lf 104464343359638)) (node (lf 12685107381) (lf 8043735265026314502172) (lf 12685107381) (lf 12685107381)) (node (lf 8255152219) (lf 8043708269816829296716) (lf 8255152219) (lf 8255152219)) (node (lf 139105067229403) (lf 891787497707880456) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 128104984289447) (lf 6862891436130552741904) (lf 1126015363751493658) (lf 128104984289447)) (node (lf 116561924391109) (lf 7600842277067709333544) (lf 116561924391109) (lf 116561924391109)) (node (lf 1056861) (lf 91270269943820) (lf 1056861) (lf 1056861)) (node (lf 3211529) (lf 134150485098508) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42334217707533) (lf 3522871) (lf 801731996492808206) (lf 42334217707533)) (node (lf 133053390684339) (lf 7822203197156533583896) (lf 9224263847445717893170) (lf 133053390684339)) (node (lf 5436416017) (lf 7896107278036934131756) (lf 5436416017) (lf 5436416017)) (node (lf 16980418733) (lf 127554154201114) (lf 16980418733) (lf 16980418733))) (node (node (lf 84628054144109948558278664) (lf 3162467) (lf 134151558971412) (lf 84628054144109948558278664)) (node (lf 8120639543) (lf 6862963500321660567580) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 8043618185729653817398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1684415537923154006) (lf 1126008769299300422) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 417827) (lf 981870486713819164) (lf 9076689879462610255894) (lf 417827)) (node (lf 4228309023) (lf 6862963501421172195358) (lf 4228309023) (lf 4228309023)) (node (lf 137453719216338) (lf 9372081013107238862932) (lf 137453719216338) (lf 137453719216338)) (node (lf 16980599029) (lf 7305658325498614562824) (lf 16980599029) (lf 16980599029))) (node (node (lf 1532077) (lf 7600833256674315042832) (lf 7305712384087305895972) (lf 1532077)) (node (lf 126458200178887) (lf 7822239234749645635624) (lf 126458200178887) (lf 126458200178887)) (node (lf 2105561) (lf 10804740110) (lf 2105561) (lf 2105561)) (node (lf 3211543) (lf 801731996492808204) (lf 3211543) (lf 3211543)))) (node (node (node (lf 26939175854093) (lf 3260741) (lf 945863679390810126) (lf 26939175854093)) (node (lf 134702591025317) (lf 9371765728147973521432) (lf 8560235113882099269700) (lf 134702591025317)) (node (lf 185823505580115) (lf 9372026947921477763116) (lf 185823505580115) (lf 185823505580115)) (node (lf 139654084739246) (lf 1044925284308811812) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 1270064574955225115) (lf 3482023) (lf 1044943972181000212) (lf 1270064574955225115)) (node (lf 16711622809) (lf 7527082315773431414812) (lf 16711622809) (lf 16711622809)) (node (lf 135804653068439) (lf 9372026953419035902006) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372063017957968363734) (lf 141303754948726) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1324083581899038754) (lf 981879282806915107) (lf 134151424737306) (lf 1324083581899038754)) (node (lf 516153) (lf 7822257243650597011486) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 88519813005320) (lf 14832853149) (lf 14832853149)) (node (lf 140204578889919) (lf 8560181037701221892104) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1433647) (lf 9371846788543219826704) (lf 9224263839749136498724) (lf 1433647)) (node (lf 110514274869385) (lf 8043699242826365239336) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876165) (lf 135248588226574) (lf 1876165) (lf 1876165)) (node (lf 3391773) (lf 945864778902454284) (lf 3391773) (lf 3391773)))) (node (node (node (lf 46731190542357) (lf 3195211) (lf 135256305745934) (lf 46731190542357)) (node (lf 65424633258007) (lf 9371873814539030609944) (lf 1108019662040252486) (lf 65424633258007)) (node (lf 48933972254741) (lf 6863008549512073887796) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 1107976778603741222) (lf 16443662547) (lf 16443662547))) (node (node (lf 120958896832669) (lf 3244411) (lf 882787994900316182) (lf 120958896832669)) (node (lf 12819325107) (lf 7600896313666168111132) (lf 12819325107) (lf 12819325107)) (node (lf 8120901705) (lf 9371900854828492554298) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812229816) (lf 738665108095533064) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727649128487) (lf 1080983764853276707) (lf 1107983372787269658) (lf 57727649128487)) (node (lf 2105533) (lf 9298140884738121613342) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 1044909887320236040) (lf 8523603999) (lf 8523603999)) (node (lf 3195139) (lf 115454223958028) (lf 3195139) (lf 3195139))) (node (node (lf 3288719401) (lf 8043483061248158040088) (lf 9224173768856100552742) (lf 3288719401)) (node (lf 7181393997) (lf 6641611587432091074604) (lf 7181393997) (lf 7181393997)) (node (lf 66528037642313) (lf 127554154201108) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 107756703088654) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1188989886728962057) (lf 3195187) (lf 16374775822) (lf 1188989886728962057)) (node (lf 32439284441139) (lf 7527046284777389129752) (lf 1126034058402283558) (lf 32439284441139)) (node (lf 14027448519) (lf 7896026213243641315372) (lf 14027448519) (lf 14027448519)) (node (lf 9150666052579048063144) (lf 1125988427595989014) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 100066162573463) (lf 3539287) (lf 882795691481792532) (lf 100066162573463)) (node (lf 135802505322663) (lf 9371657643955939688476) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 7896161325630509187124) (lf 65426915254295) (lf 65426915254295)) (node (lf 134705544077493) (lf 1044942876494856260) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 999903581619609750) (lf 711647908310794256) (lf 7231925400095752077334) (lf 999903581619609750)) (node (lf 12685058221) (lf 8855419025868775440412) (lf 12685058221) (lf 12685058221)) (node (lf 6376087579) (lf 8043744298613848326220) (lf 6376087579) (lf 6376087579)) (node (lf 140204578660539) (lf 1107960283042889736) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128104984289445) (lf 9371648630159615164432) (lf 135256305745946) (lf 128104984289445)) (node (lf 1630279) (lf 6715425583125804515368) (lf 1630279) (lf 1630279)) (node (lf 663585) (lf 108862456250380) (lf 663585) (lf 663585)) (node (lf 3211535) (lf 97859890528268) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1207006484530069517) (lf 3522875) (lf 1044926379994693646) (lf 1207006484530069517)) (node (lf 33538661834789) (lf 7379508360984463310872) (lf 9224317890641246437426) (lf 33538661834789)) (node (lf 16174948559) (lf 9371846803936382615596) (lf 16174948559) (lf 16174948559)) (node (lf 131956697825452) (lf 17248976922) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 101715094462601) (lf 3309923) (lf 891810587452260372) (lf 101715094462601)) (node (lf 3825541145) (lf 7895981168451274506268) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 7896107283534492270646) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204444672243) (lf 134154512769106) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10773132750418941878306) (lf 783713199668355102) (lf 9076743922658138800150) (lf 10773132750418941878306)) (node (lf 8523341855) (lf 8043564129339985739806) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 9298276037806919712880) (lf 6241869901) (lf 6241869901)) (node (lf 16980549853) (lf 9076545756577952743432) (lf 16980549853) (lf 16980549853))) (node (node (lf 26941055082509) (lf 9150359758868735950864) (lf 9076599815166644076580) (lf 26941055082509)) (node (lf 40136939708425) (lf 8043618178033072422952) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445732885817342951584) (lf 91270269943822) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375385) (lf 1044926379994693644) (lf 3375385) (lf 3375385)))) (node (node (node (lf 44531361882121) (lf 3211591) (lf 1126007667169984526) (lf 44531361882121)) (node (lf 1098981675520925874) (lf 7896044216647034552344) (lf 1099005865581412420) (lf 1098981675520925874)) (node (lf 133605361361107) (lf 7600869301964008489006) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974385) (lf 1125990074983677985) (lf 1974385) (lf 1974385))) (node (node (lf 33537051025429) (lf 3252619) (lf 1044950569250865172) (lf 33537051025429)) (node (lf 67624059232283) (lf 8043591149838238384156) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061571222) (lf 8043681238323460374586) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372063017957162926262) (lf 134149545492488) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 127005875314855) (lf 981884780365135907) (lf 882796790993436698) (lf 127005875314855)) (node (lf 466993) (lf 9150422816960100646942) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 738678858701897736) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099733975230) (lf 1098993766926794760) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1360121175547961382) (lf 9372026932528314974224) (lf 9224317882944665042980) (lf 1360121175547961382)) (node (lf 119310502125705) (lf 9371873823335123632168) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369543845) (lf 8657256468) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 134154512121868) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1243039678521868309) (lf 3342667) (lf 801723200399654932) (lf 1243039678521868309)) (node (lf 93696104730989123407855654) (lf 9372026936926361485336) (lf 9076843034835289964626) (lf 93696104730989123407855654)) (node (lf 119311307530437) (lf 7896026217641687826484) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880243) (lf 891810587452260385) (lf 16577880243) (lf 16577880243))) (node (node (lf 34636696870935) (lf 3375485) (lf 6125057705276382412822) (lf 34636696870935)) (node (lf 1126004373065261234) (lf 9150422815860589019164) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384969) (lf 9150566947541339553850) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979483) (lf 1044909887320129544) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 57727649128485) (lf 5756068777307456864272) (lf 1044942872669356058) (lf 57727649128485)) (node (lf 1450145) (lf 9372080983420424912926) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 141303619846152) (lf 14967070879) (lf 14967070879)) (node (lf 3260675) (lf 137447140868108) (lf 3260675) (lf 3260675))) (node (node (lf 3288702993) (lf 6862900447727854010392) (lf 1098986072358551590) (lf 3288702993)) (node (lf 181426532859980) (lf 7822203208151649861676) (lf 181426532859980) (lf 181426532859980)) (node (lf 1621361844068098120) (lf 17248976916) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3326247) (lf 135247849226254) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 110512261243017) (lf 3375413) (lf 801730896981164046) (lf 110512261243017)) (node (lf 1378133375436873762) (lf 8043555118842196099096) (lf 8560172053591711318066) (lf 1378133375436873762)) (node (lf 5436465229) (lf 7527109346167288709164) (lf 5436465229) (lf 5436465229)) (node (lf 9150666052578913616040) (lf 97867339808794) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 117659959279767) (lf 3318163) (lf 134151424737300) (lf 117659959279767)) (node (lf 9076653869361651925142) (lf 6862945485923151052828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003847) (lf 9371909858729212428340) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150688575524852891828) (lf 141303620337732) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 270361) (lf 981863889644052496) (lf 1098976175680012310) (lf 270361)) (node (lf 16980091053) (lf 9372026939125384740892) (lf 16980091053) (lf 16980091053)) (node (lf 8255135771) (lf 9372026965513663807564) (lf 8255135771) (lf 8255135771)) (node (lf 1135045111048782010) (lf 7231862342004387381256) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 6789194545579406164104) (lf 7526983229984559317008) (lf 7231871364596804927524) (lf 6789194545579406164104)) (node (lf 179225630408775) (lf 7822230227550390878248) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827025) (lf 141302814277644) (lf 1827025) (lf 1827025)) (node (lf 3440913) (lf 135247849275404) (lf 3440913) (lf 3440913)))) (node (node (node (lf 43433863553039) (lf 3440961) (lf 882803388063301646) (lf 43433863553039)) (node (lf 93089501971846011145191444) (lf 7896017195049270280216) (lf 1108019660698075186) (lf 93089501971846011145191444)) (node (lf 14027432081) (lf 9371864818334892130348) (lf 14027432081) (lf 14027432081)) (node (lf 16175128783) (lf 747687708901818404) (lf 16175128783) (lf 16175128783))) (node (node (lf 972878685320454294) (lf 3260777) (lf 1107983372787269652) (lf 972878685320454294)) (node (lf 12416639145) (lf 6641611578635998052380) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 7896125297933001785398) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204444672215) (lf 1157560358258262098) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517413531813) (lf 927828389891694622) (lf 1126034057328541718) (lf 99517413531813)) (node (lf 17114325179) (lf 8043591150937750011934) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 88519813898248) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 7748434226463977652232) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11068316686594672459788) (lf 7379508356586416799760) (lf 8560172045895129923620) (lf 11068316686594672459788)) (node (lf 57729796874309) (lf 7600959370658021179432) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 107762944606222) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 882803388063301644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 82209907429036952849072136) (lf 3342663) (lf 1126008766681628686) (lf 82209907429036952849072136)) (node (lf 1499191) (lf 7600959361861928157208) (lf 1126034060415549508) (lf 1499191)) (node (lf 133055538430163) (lf 8043618181331607306286) (lf 133055538430163) (lf 133055538430163)) (node (lf 13577380161131920359472) (lf 882796790993436705) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 51131384569877) (lf 3408249) (lf 134155988697108) (lf 51131384569877)) (node (lf 67623924949019) (lf 6863008536317934354460) (lf 67623924949019) (lf 67623924949019)) (node (lf 1777753) (lf 7896125300132025040954) (lf 1777753) (lf 1777753)) (node (lf 13872528070710259417144) (lf 747672307484442632) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 126456052383911) (lf 1144016568389681187) (lf 134151558971418) (lf 126456052383911)) (node (lf 1564861) (lf 7600977379558972555294) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 1157516372826439688) (lf 6376087631) (lf 6376087631)) (node (lf 1056889) (lf 9224416946743304585224) (lf 1056889) (lf 1056889))) (node (node (lf 1450159) (lf 6346382606463792283672) (lf 1126034058268065828) (lf 1450159)) (node (lf 128106595131529) (lf 8043744278822639026216) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 97867339808788) (lf 15638257831) (lf 15638257831)) (node (lf 3473695) (lf 1126027458379579404) (lf 3473695) (lf 3473695)))) (node (node (node (lf 30238650343447) (lf 3359055) (lf 1125982378402168852) (lf 30238650343447)) (node (lf 101717107957927) (lf 6420178592157042720796) (lf 9224480037820018114642) (lf 101717107957927)) (node (lf 134704470319301) (lf 7896044232040197341236) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 1044932980890206258) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 52231030431771) (lf 3473789) (lf 7748371183765775745046) (lf 52231030431771)) (node (lf 4094124061) (lf 9371846795140289593372) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 9372026955618059157562) (lf 16711885013) (lf 16711885013)) (node (lf 69827243499579) (lf 6567716504954852261896) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 89464347790445215167578120) (lf 7379382255796850196496) (lf 945864778902454298) (lf 89464347790445215167578120)) (node (lf 1613893) (lf 7527046293573482151976) (lf 1613893) (lf 1613893)) (node (lf 17114587343) (lf 17247092748) (lf 17114587343) (lf 17114587343)) (node (lf 3326211) (lf 107756703088652) (lf 3326211) (lf 3326211))) (node (node (lf 7583703057) (lf 6641584554839210524696) (lf 8560181054193896308774) (lf 7583703057)) (node (lf 5167947789) (lf 7379508371979579588652) (lf 5167947789) (lf 5167947789)) (node (lf 136905372803303) (lf 738678859641421846) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522857) (lf 801723200399654926) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 22541666230281) (lf 3359023) (lf 1125982378402168846) (lf 22541666230281)) (node (lf 11879686313) (lf 7822176175558769311768) (lf 1098993768940060710) (lf 11879686313)) (node (lf 120960239378628) (lf 8043591158634331406380) (lf 120960239378628) (lf 120960239378628)) (node (lf 136904835899561) (lf 891801246972297238) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1252047977422454807) (lf 3277139) (lf 108856348983316) (lf 1252047977422454807)) (node (lf 135802102669463) (lf 7600770212876601507868) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269854716114) (lf 7822320306140008218676) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104933028053) (lf 891820483057057825) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86441664369572614550798358) (lf 3408255) (lf 7231871356900223533078) (lf 86441664369572614550798358)) (node (lf 4094009373) (lf 8043708243428550230044) (lf 4094009373) (lf 4094009373)) (node (lf 9150562459341049888920) (lf 9372026963314640552008) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204713140467) (lf 747672307484540936) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 92919941079177) (lf 6198808649475800924176) (lf 1044950569250865178) (lf 92919941079177)) (node (lf 117111747322053) (lf 6715398561528040243240) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056863) (lf 10804740108) (lf 1056863) (lf 1056863)) (node (lf 3514795) (lf 738672804676943884) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652559497) (lf 3424567) (lf 134151424737294) (lf 900812294652559497)) (node (lf 102266796671155) (lf 7379481339386699038744) (lf 8560181060790966075442) (lf 102266796671155)) (node (lf 7583965261) (lf 7527172396562072010796) (lf 7583965261) (lf 7583965261)) (node (lf 16980517037) (lf 115459526115354) (lf 16980517037) (lf 16980517037))) (node (node (lf 48929945329673) (lf 3490145) (lf 891803990382395412) (lf 48929945329673)) (node (lf 3825655861) (lf 8043537106642709839900) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 7527109351664846848054) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511223) (lf 1044943976006484038) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319057) (lf 774704900767768604) (lf 9076680872263355498518) (lf 1319057)) (node (lf 4228341791) (lf 7895963155152276619294) (lf 4228341791) (lf 4228341791)) (node (lf 122060556427474) (lf 9372026966613175435342) (lf 122060556427474) (lf 122060556427474)) (node (lf 14020102025499227422780) (lf 9224110701968642834440) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8560118009301034107016) (lf 6641602564839673528336) (lf 9076545771971115532324) (lf 8560118009301034107016)) (node (lf 117661570236615) (lf 7379517376979811090472) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105565) (lf 10804690958) (lf 2105565) (lf 2105565)) (node (lf 3277077) (lf 1044925280483049484) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1216014783430770703) (lf 3178821) (lf 1107983372787269646) (lf 1216014783430770703)) (node (lf 103915996995749) (lf 7822239225953552613400) (lf 1098987173883461700) (lf 103915996995749)) (node (lf 50033618231379) (lf 8043744281021662281772) (lf 50033618231379) (lf 50033618231379)) (node (lf 17114652847) (lf 882795691481792545) (lf 17114652847) (lf 17114652847))) (node (node (lf 50031738724379) (lf 3408241) (lf 1107993268392067092) (lf 50031738724379)) (node (lf 16711622837) (lf 6715425576528734748700) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 8043744286519220420662) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421687) (lf 1126027458849489000) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125356406571173) (lf 1144001175226703902) (lf 891802890870751258) (lf 125356406571173)) (node (lf 17114325167) (lf 7379535385880762466334) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 88519812939784) (lf 14832853205) (lf 14832853205)) (node (lf 14093889002893577273406) (lf 7748515291257270468616) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1548461) (lf 9297996761853464100880) (lf 8560181053094384680996) (lf 1548461)) (node (lf 114912455614661) (lf 7600977385056530694184) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 16375881742) (lf 15638241477) (lf 15638241477)) (node (lf 3293467) (lf 1107983372787269644) (lf 3293467) (lf 3293467)))) (node (node (node (lf 936845490254913672) (lf 3490121) (lf 134155988697102) (lf 936845490254913672)) (node (lf 65425170161715) (lf 7600977376260437671960) (lf 1099005865715630150) (lf 65425170161715)) (node (lf 51132995625029) (lf 9371873826633658515502) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175145137) (lf 1044926383820439590) (lf 16175145137) (lf 16175145137))) (node (node (lf 12617777309) (lf 3539321) (lf 1126035154961088532) (lf 12617777309)) (node (lf 12685107379) (lf 9371765730346996776988) (lf 12685107379) (lf 12685107379)) (node (lf 5973385289) (lf 9150512904345811009594) (lf 5973385289) (lf 5973385289)) (node (lf 136905775456473) (lf 1107960283042791432) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 22542605918217) (lf 981902372551442467) (lf 945853783786012698) (lf 22542605918217)) (node (lf 1548473) (lf 8043744273325080887326) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 1157533965012746248) (lf 6376054815) (lf 6376054815)) (node (lf 2105585) (lf 90162369511436) (lf 2105585) (lf 2105585))) (node (node (lf 12819226791) (lf 7526974227183351070744) (lf 8560090982201348735014) (lf 12819226791)) (node (lf 8560262142083443753096) (lf 9298275998224501112872) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 115459526115348) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 90162369560590) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1188972293469110281) (lf 3506479) (lf 107756703137806) (lf 1188972293469110281)) (node (lf 16174686377) (lf 6641602569237720039448) (lf 9076843010646034153510) (lf 16174686377)) (node (lf 5302181903) (lf 7379517379178834346028) (lf 5302181903) (lf 5302181903)) (node (lf 132506789159081) (lf 134151224344598) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118208171548823) (lf 3424597) (lf 135247849275412) (lf 118208171548823)) (node (lf 135801968418983) (lf 8855148809891132719132) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 7896125296833490157620) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 945863684692525124) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 122056529404054) (lf 3539327) (lf 1098969578610147350) (lf 122056529404054)) (node (lf 12685107373) (lf 9371900838335818137628) (lf 12685107373) (lf 12685107373)) (node (lf 6241869851) (lf 7896161338824648720460) (lf 6241869851) (lf 6241869851)) (node (lf 139105067229371) (lf 945830694041632776) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 101716168335497) (lf 7379400270195359711248) (lf 134155988697114) (lf 101716168335497)) (node (lf 125358017413317) (lf 7822203205952626606120) (lf 125358017413317) (lf 125358017413317)) (node (lf 761889) (lf 97867339808780) (lf 761889) (lf 761889)) (node (lf 3326217) (lf 1125982378402168844) (lf 3326217) (lf 3326217)))) (node (node (node (lf 42334217805837) (lf 3359035) (lf 882796790993436686) (lf 42334217805837)) (node (lf 133053390700723) (lf 9371729699350954491928) (lf 8560235103986494619698) (lf 133053390700723)) (node (lf 7583965201) (lf 8043681230626878980140) (lf 7583965201) (lf 7583965201)) (node (lf 16980222125) (lf 127552006717466) (lf 16980222125) (lf 16980222125))) (node (node (lf 84628054252200188107210772) (lf 3195235) (lf 1107976775717404692) (lf 84628054252200188107210772)) (node (lf 3825639465) (lf 7379472334386467536924) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215052822) (lf 9371783759039157452854) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1684415537923153974) (lf 1126008767151816774) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1351717) (lf 1080949679992365084) (lf 9224263832052555104278) (lf 1351717)) (node (lf 8523341879) (lf 7527046288075924013086) (lf 8523341879) (lf 8523341879)) (node (lf 137453853434066) (lf 9372026971011221946454) (lf 137453853434066) (lf 137453853434066)) (node (lf 16980599005) (lf 7748380183268449107976) (lf 16980599005) (lf 16980599005))) (node (node (lf 1532079) (lf 7895981161854204739600) (lf 7748434241857140441124) (lf 1532079)) (node (lf 1646665) (lf 7896026211044618059816) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 90162369667086) (lf 1777825) (lf 1777825)) (node (lf 3227927) (lf 882796790993436684) (lf 3227927) (lf 3227927)))) (node (node (node (lf 44531361898509) (lf 3293509) (lf 1044942872669356046) (lf 44531361898509)) (node (lf 134702859460773) (lf 7527109335172172431384) (lf 1098993770953326660) (lf 134702859460773)) (node (lf 185823505596499) (lf 9372080991117006307372) (lf 185823505596499) (lf 185823505596499)) (node (lf 131956832059566) (lf 1157552658589745188) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 1270064576834273307) (lf 3506545) (lf 134153706717204) (lf 1270064576834273307)) (node (lf 1531963) (lf 7600869292068403839004) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 9372062982216054931510) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957968363702) (lf 141304023384186) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1324087979945549858) (lf 927837185984806947) (lf 1107975676205760538) (lf 1324087979945549858)) (node (lf 516145) (lf 7896044219945569435678) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 141296371138568) (lf 14832804045) (lf 14832804045)) (node (lf 17114816735) (lf 1098987169856929800) (lf 17114816735) (lf 17114816735))) (node (node (lf 26941189316623) (lf 7600977371862391160848) (lf 8560235096289913225252) (lf 26941189316623)) (node (lf 128107132035271) (lf 9371864816135868874792) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876133) (lf 137449758998542) (lf 1876133) (lf 1876133)) (node (lf 3440925) (lf 134153706717196) (lf 3440925) (lf 3440925)))) (node (node (node (lf 46732801155093) (lf 3244363) (lf 137455329034254) (lf 46732801155093)) (node (lf 65425170161703) (lf 7896161310237346398232) (lf 1126034060549767238) (lf 65425170161703)) (node (lf 102762089264516544363790356) (lf 7379517383576880857140) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 1157562554328760358) (lf 16443662515) (lf 16443662515))) (node (node (lf 120958896832669) (lf 3277179) (lf 1044917583901573142) (lf 120958896832669)) (node (lf 138001528610995) (lf 7822257242551085383708) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973286937) (lf 8043744288718243676218) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302006923448) (lf 747672307484491784) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 31338833174537) (lf 1117012562409111587) (lf 1125997771565187098) (lf 31338833174537)) (node (lf 1515697) (lf 9371927861033094037534) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 1044923633363648520) (lf 14967070935) (lf 14967070935)) (node (lf 3219847) (lf 127550328258572) (lf 3219847) (lf 3219847))) (node (node (lf 3288719377) (lf 9371648634557661675544) (lf 7305793449980110340134) (lf 3288719377)) (node (lf 7181393999) (lf 7379481350381815316524) (lf 7181393999) (lf 7181393999)) (node (lf 66528037642281) (lf 141302814277652) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211559) (lf 108856348934158) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 92919001391241) (lf 3277107) (lf 135247849275406) (lf 92919001391241)) (node (lf 11289668611578937106466) (lf 7600833261072361553944) (lf 9224480013630762303526) (lf 11289668611578937106466)) (node (lf 14966972615) (lf 8043600165833586163756) (lf 14966972615) (lf 14966972615)) (node (lf 8855486620552901755048) (lf 90170758299674) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117658348617879) (lf 3359067) (lf 891802890870751252) (lf 117658348617879)) (node (lf 135801968320663) (lf 6346436651858344083484) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470535) (lf 8043735278220454035508) (lf 52232641470535) (lf 52232641470535)) (node (lf 9298276040563618513108) (lf 1044942874347372612) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1318945) (lf 783705503086960656) (lf 7305712376390724501526) (lf 1318945)) (node (lf 12685058205) (lf 9150566931048665137180) (lf 12685058205) (lf 12685058205)) (node (lf 8255135827) (lf 9371909871923351961676) (lf 8255135827) (lf 8255135827)) (node (lf 1144052860663513306) (lf 1125974681820807176) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 101716168319113) (lf 6346391609265000529936) (lf 137455329034266) (lf 101716168319113)) (node (lf 47834058006599) (lf 7379508369780556333096) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194915959185433296928) (lf 115459526115340) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244303) (lf 115454224056332) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1207006484530167821) (lf 3350935) (lf 134151558971406) (lf 1207006484530167821)) (node (lf 29140480991253) (lf 7527082313574408159256) (lf 1099005864373452850) (lf 29140480991253)) (node (lf 14027448465) (lf 7822338316140471222316) (lf 14027448465) (lf 14027448465)) (node (lf 138554572898476) (lf 135250735710234) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 119307280507017) (lf 3342691) (lf 945853783786012692) (lf 119307280507017)) (node (lf 8120639529) (lf 8043555121041219354652) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 8043681236124437119030) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775538391) (lf 134154512506962) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1315075283132653602) (lf 819741997224189982) (lf 9224317875248083648534) (lf 1315075283132653602)) (node (lf 12819325111) (lf 6715425577628246376478) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 9372063014101892137072) (lf 8389369947) (lf 8389369947)) (node (lf 16980549821) (lf 9224119709167897591816) (lf 16980549821) (lf 16980549821))) (node (node (lf 33538124849165) (lf 7379481334988652527632) (lf 9224173767756588924964) (lf 33538124849165)) (node (lf 44535120453641) (lf 8855274917277769089064) (lf 44535120453641) (lf 44535120453641)) (node (lf 876579) (lf 91268122460174) (lf 876579) (lf 876579)) (node (lf 3408153) (lf 134151558971404) (lf 3408153) (lf 3408153)))) (node (node (node (lf 44533509398537) (lf 3227975) (lf 1044943972181000206) (lf 44533509398537)) (node (lf 1098979476296319140) (lf 8043618169236979400728) (lf 9076843027138708570180) (lf 1098979476296319140)) (node (lf 1089990970954121427) (lf 7822230230848925761582) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1657395039200673872) (lf 1125990075454144548) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 51129237069845) (lf 3277175) (lf 134154512121876) (lf 51129237069845)) (node (lf 34638576115739) (lf 8855247889082935050268) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076770979996205891734) (lf 8855337977568157040698) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372058511608756486326) (lf 74768132980744) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100067236446375) (lf 1144014369366392867) (lf 891803990382395418) (lf 100067236446375)) (node (lf 1056825) (lf 9297996769550045495326) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 747672307484598280) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 9224317867551502254088) (lf 2105473) (lf 2105473))) (node (node (lf 1360121175547961358) (lf 9372080975723843518480) (lf 1099005863433928740) (lf 1360121175547961358)) (node (lf 128106595147913) (lf 7896161319033439420456) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908967) (lf 90170758299668) (lf 1908967) (lf 1908967)) (node (lf 3359007) (lf 1126015363751493644) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1243039680132481045) (lf 3391821) (lf 891795194289242132) (lf 1243039680132481045)) (node (lf 93696104730989123407855638) (lf 9372080980121890029592) (lf 9224416987425234813010) (lf 93696104730989123407855638)) (node (lf 134704738771155) (lf 9371765743541136310324) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846315731) (lf 891810593559330866) (lf 16846315731) (lf 16846315731))) (node (node (lf 52228882915351) (lf 3391869) (lf 6567779563046216957974) (lf 52228882915351)) (node (lf 1548349) (lf 9297996768450533867548) (lf 1548349) (lf 1548349)) (node (lf 16711885015) (lf 9298140900131284402234) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979451) (lf 134149545558024) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57728185999397) (lf 5829855753602429288464) (lf 134153572483098) (lf 57728185999397)) (node (lf 2105521) (lf 6641602578033813061672) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 1107974028146950152) (lf 14967038159) (lf 14967038159)) (node (lf 3285391) (lf 1744994316) (lf 3285391) (lf 3285391))) (node (node (lf 7583703085) (lf 8043492068447412797464) (lf 9076680881059448520742) (lf 7583703085)) (node (lf 181426532859982) (lf 9371729710346070769708) (lf 181426532859982) (lf 181426532859982)) (node (lf 1621361844068098088) (lf 135250735710228) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3375401) (lf 137447140917262) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 92369178460297) (lf 3391797) (lf 882795691481792526) (lf 92369178460297)) (node (lf 102816619602099) (lf 9371720692151699734552) (lf 1098986073163857970) (lf 102816619602099)) (node (lf 5436465225) (lf 7896044227642150830124) (lf 5436465225) (lf 5436465225)) (node (lf 1007723) (lf 97865192325146) (lf 1007723) (lf 1007723))) (node (node (lf 1253401) (lf 3375457) (lf 1107975676205760532) (lf 1253401)) (node (lf 9076626847213796245654) (lf 7379454319987958022172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 9371927873127721943092) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298262528114529304756) (lf 1107993268392067105) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 270353) (lf 702645107102547992) (lf 9224173760060007530518) (lf 270353)) (node (lf 16980091037) (lf 9372080982320913285148) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357961242) (lf 9372062994310682837068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1144052310303523002) (lf 7305649318299359805448) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 8560118009301034123428) (lf 8043492064049366286352) (lf 7305658340891777351716) (lf 8560118009301034123428)) (node (lf 179226167279687) (lf 7896017203845363302440) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105567) (lf 16375881740) (lf 2105567) (lf 2105567)) (node (lf 3457297) (lf 747687700647411724) (lf 3457297) (lf 3457297)))) (node (node (node (lf 43433863667727) (lf 3473729) (lf 891810587452260366) (lf 43433863667727)) (node (lf 11363464596172608782356) (lf 8043591147639215128600) (lf 1126034059207589938) (lf 11363464596172608782356)) (node (lf 16174948553) (lf 7822347323339725979692) (lf 16174948553) (lf 16174948553)) (node (lf 16175128751) (lf 747687706754334756) (lf 16175128751) (lf 16175128751))) (node (node (lf 7969822190145161576584) (lf 3309929) (lf 1125997771565187092) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 6862972507520915324956) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 8043699250522946633782) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672183) (lf 1126015366369067090) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 98967590600869) (lf 963857187447529502) (lf 9224480004834669281302) (lf 98967590600869)) (node (lf 12819292335) (lf 6863008537417445982238) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 10805583884) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 8560090965708674318344) (lf 2089087) (lf 2089087))) (node (node (lf 11879686309) (lf 7527091316375616405520) (lf 1098986072224333860) (lf 11879686309)) (node (lf 57729259970569) (lf 7822320299542938452008) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 108862456250382) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 891810587452260364) (lf 3522841) (lf 3522841)))) (node (node (node (lf 82209907429036952849055752) (lf 3375433) (lf 1044950569250865166) (lf 82209907429036952849055752)) (node (lf 31339772796967) (lf 7822320290746845429784) (lf 9224480030123436720196) (lf 31339772796967)) (node (lf 133055538446547) (lf 9297996778346138517550) (lf 133055538446547) (lf 133055538446547)) (node (lf 1974505) (lf 882796797234806822) (lf 1974505) (lf 1974505))) (node (node (lf 85835946946058649289785356) (lf 3424633) (lf 1108013059601661972) (lf 85835946946058649289785356)) (node (lf 11584834534455804051482) (lf 7379517370382741323804) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401685) (lf 8043699252721969889338) (lf 5973401685) (lf 5973401685)) (node (lf 13872528070710259286072) (lf 801715503818194952) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 126456052433063) (lf 981894675969933347) (lf 1107976775717404698) (lf 126456052433063)) (node (lf 1564857) (lf 7822338308443889827870) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 801729253485199368) (lf 8523604059) (lf 8523604059)) (node (lf 1056881) (lf 1108019657879502856) (lf 1056881) (lf 1056881))) (node (node (lf 11879702695) (lf 6420169582758764707864) (lf 9224480012531250675748) (lf 11879702695)) (node (lf 128107132035209) (lf 9371909852132142661672) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023655) (lf 97865192325140) (lf 2023655) (lf 2023655)) (node (lf 3490079) (lf 135256305745932) (lf 3490079) (lf 3490079)))) (node (node (node (lf 47830836387863) (lf 3490127) (lf 90162369609748) (lf 47830836387863)) (node (lf 101717107957911) (lf 6641539521041959993372) (lf 1108019664321953896) (lf 101717107957911)) (node (lf 134704738771141) (lf 8043618184630142189620) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028083) (lf 134152365285426) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 34636696838159) (lf 3506557) (lf 1098968479098503190) (lf 34636696838159)) (node (lf 8389107771) (lf 7822338307344378200092) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 7896161336625625464904) (lf 14564368537) (lf 14564368537)) (node (lf 13946306041455445885018) (lf 7748308125674411048968) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 89464347826477860678582280) (lf 7822104113566684741648) (lf 1044943972181000218) (lf 89464347826477860678582280)) (node (lf 46734412161093) (lf 7600833269868454576168) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 10804690956) (lf 14966972575) (lf 14966972575)) (node (lf 3350935) (lf 108856348934156) (lf 3350935) (lf 3350935))) (node (node (lf 11879702701) (lf 6715371531134182948888) (lf 1098987171870195750) (lf 11879702701)) (node (lf 6241755149) (lf 7527082324569524437036) (lf 6241755149) (lf 6241755149)) (node (lf 128108608430249) (lf 747686058896179222) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391789) (lf 882787994900283406) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 40133852274697) (lf 3408175) (lf 90162369609742) (lf 40133852274697)) (node (lf 11879686289) (lf 7895963151853741735960) (lf 9076743931454231822374) (lf 11879686289)) (node (lf 1695823) (lf 8855247897879028072492) (lf 1695823) (lf 1695823)) (node (lf 128108474212521) (lf 945844442500841494) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1252047979033067543) (lf 3293523) (lf 115454224056340) (lf 1252047979033067543)) (node (lf 105015642841255) (lf 7822131141761518780444) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098997070630109380) (lf 7896107282434980642868) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139104933028021) (lf 891820489163980868) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86441664369572614550798350) (lf 3441023) (lf 7305658333195195957270) (lf 86441664369572614550798350)) (node (lf 8389107757) (lf 9150512887853136592924) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 9372062992111659581512) (lf 1794139) (lf 1794139)) (node (lf 140204713140443) (lf 801715503818293256) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 128104447402149) (lf 6420169578360718196752) (lf 134154512121882) (lf 128104447402149)) (node (lf 125907840344261) (lf 7379481348182792060968) (lf 125907840344261) (lf 125907840344261)) (node (lf 761945) (lf 90170758299660) (lf 761945) (lf 761945)) (node (lf 3547567) (lf 747680004065902604) (lf 3547567) (lf 3547567)))) (node (node (node (lf 24740957921293) (lf 3473719) (lf 1107975676205760526) (lf 24740957921293)) (node (lf 1089973376620331187) (lf 7527055291976643887128) (lf 1098987172675502130) (lf 1089973376620331187)) (node (lf 5436448785) (lf 7600959372857044434988) (lf 5436448785) (lf 5436448785)) (node (lf 16174915757) (lf 141301337702426) (lf 16174915757) (lf 16174915757))) (node (node (lf 48932092846101) (lf 3514795) (lf 945847186716147732) (lf 48932092846101)) (node (lf 3825655849) (lf 6641602571436743295004) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151174) (lf 7822257256844736544822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440148023) (lf 1157552660871446598) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 303139) (lf 837755296490479644) (lf 9224254824853300346902) (lf 303139)) (node (lf 8523341883) (lf 8043537107742221467678) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967399051474) (lf 9372062995410194464846) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 14020102025499227422780) (lf 6567788562548890320904) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550791341) (lf 6862963493724590800912) (lf 9224119724561060380708) (lf 12550791341)) (node (lf 126457663258823) (lf 7527091329569755938856) (lf 126457663258823) (lf 126457663258823)) (node (lf 1810593) (lf 17247141902) (lf 1810593) (lf 1810593)) (node (lf 3293461) (lf 134151424737292) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1187857) (lf 3195205) (lf 1125997771565187086) (lf 1187857)) (node (lf 134702859460787) (lf 7896026202248525037592) (lf 9076689904751377694788) (lf 134702859460787)) (node (lf 1522266157846528083) (lf 9371909854331165917228) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 17114456239) (lf 945846087204503585) (lf 17114456239) (lf 17114456239))) (node (node (lf 50031738740763) (lf 3441009) (lf 1126007667169984532) (lf 50031738740763)) (node (lf 12416524441) (lf 6862999529118679597084) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 9371909859828724056118) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 1157562558757945448) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 981877083783626787) (lf 945846087204503578) (lf 1368103)) (node (lf 17114325151) (lf 7527109338470707314718) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 141296371073032) (lf 14832853197) (lf 14832853197)) (node (lf 14093889002893308837950) (lf 9076680864566774104072) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 11879686309) (lf 9371783738148436525072) (lf 1098987171735978020) (lf 11879686309)) (node (lf 119310502125765) (lf 7822338313941447966760) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 16375619598) (lf 15638241445) (lf 15638241445)) (node (lf 3326235) (lf 1125997771565187084) (lf 3326235) (lf 3326235)))) (node (node (node (lf 936845490254913672) (lf 3539273) (lf 1108013059601661966) (lf 936845490254913672)) (node (lf 30239992635415) (lf 7822338305145354944536) (lf 9076843028238220197958) (lf 30239992635415)) (node (lf 51132995624981) (lf 9372026949020989390894) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 1157552658723962918) (lf 16577896691) (lf 16577896691))) (node (node (lf 14765260957) (lf 3187075) (lf 738672804676976662) (lf 14765260957)) (node (lf 138001394393267) (lf 7379535384781250838556) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901717) (lf 7896161328929044070458) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360920) (lf 675614712372822024) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 57727112241189) (lf 1135024762163740707) (lf 1044932977064558618) (lf 57727112241189)) (node (lf 1548465) (lf 8855419026968287068190) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 945844441561317384) (lf 8523604047) (lf 8523604047)) (node (lf 3162371) (lf 91262015356940) (lf 3162371) (lf 3162371))) (node (node (lf 1450033) (lf 7822122132363240767512) (lf 1098976176753754150) (lf 1450033)) (node (lf 6107553869) (lf 9372062974519473537064) (lf 6107553869) (lf 6107553869)) (node (lf 15503777959) (lf 115457378631700) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 91262015406094) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1188989885655154697) (lf 3522863) (lf 115454224056334) (lf 1188989885655154697)) (node (lf 16174686353) (lf 6715389545532692463640) (lf 9224416963235979001894) (lf 16174686353)) (node (lf 6375989263) (lf 7527091331768779194412) (lf 6375989263) (lf 6375989263)) (node (lf 136904835670185) (lf 1107974029086474262) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 118209782161559) (lf 3359063) (lf 137447140966420) (lf 118209782161559)) (node (lf 135801968418967) (lf 9150296715071022415900) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254355) (lf 9371864822732938641460) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664461525) (lf 945863682545041476) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 999903581619609750) (lf 684626310546522128) (lf 9076545764274534137878) (lf 999903581619609750)) (node (lf 12685107357) (lf 8043744272225569259548) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978075) (lf 8043735291414593568844) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067032763) (lf 1044909887320178696) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128104447402121) (lf 7600761199080276983824) (lf 1108013059601661978) (lf 128104447402121)) (node (lf 125358554284229) (lf 7895990182247599030312) (lf 125358554284229) (lf 125358554284229)) (node (lf 729169) (lf 107762944606220) (lf 729169) (lf 729169)) (node (lf 3178765) (lf 90162369609740) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1206988891270283277) (lf 3391803) (lf 891803990382395406) (lf 1206988891270283277)) (node (lf 1482805) (lf 6715425574329711493144) (lf 1098993769745367090) (lf 1482805)) (node (lf 14027448525) (lf 8855337969871575646252) (lf 14027448525) (lf 14027448525)) (node (lf 138554573095116) (lf 141302814277658) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 84628054252200188107210760) (lf 3228003) (lf 1125991174495322132) (lf 84628054252200188107210760)) (node (lf 3825639449) (lf 7527046286976412385308) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 7527172402059630149686) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684412239320891446) (lf 1157552661676752978) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 29140078370853) (lf 1116978477548199964) (lf 8560235088593331830806) (lf 29140078370853)) (node (lf 4228243487) (lf 8043555122140730982430) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 9372081014206750490710) (lf 1810525) (lf 1810525)) (node (lf 16980598973) (lf 8560036922513145774088) (lf 16980598973) (lf 16980598973))) (node (node (lf 12483674284) (lf 8043555114444149587984) (lf 8560090981101837107236) (lf 12483674284)) (node (lf 44535120453701) (lf 9371765736944066543656) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105553) (lf 90170758299662) (lf 2105553) (lf 2105553)) (node (lf 3277079) (lf 891803990382395404) (lf 3277079) (lf 3277079)))) (node (node (node (lf 26939175854089) (lf 3342661) (lf 134153572483086) (lf 26939175854089)) (node (lf 846777897163571364) (lf 7600896311467144855576) (lf 9076743947946906239044) (lf 846777897163571364)) (node (lf 120410953392339) (lf 7379508373079091216430) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654084542638) (lf 134151425761316) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 1270064576834289691) (lf 3539313) (lf 1107994367903711252) (lf 1270064576834289691)) (node (lf 33539064487963) (lf 7822230220953321111580) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061571270) (lf 9372080996614564446262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957968232630) (lf 74768535617544) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1324087980348203042) (lf 981880382318559267) (lf 1125990074983677978) (lf 1324087980348203042)) (node (lf 499769) (lf 8043618172535514284062) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 725162012505718792) (lf 16980353237) (lf 16980353237)) (node (lf 17114816703) (lf 9224263824355973709832) (lf 17114816703) (lf 17114816703))) (node (node (lf 34637770711055) (lf 8043708236831480463376) (lf 1098993768805842980) (lf 34637770711055)) (node (lf 114912455614601) (lf 7896134297435675148328) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 88520752545812) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 1126008766681628684) (lf 3473693) (lf 3473693)))) (node (node (node (lf 46732801187861) (lf 3260747) (lf 1126035154961088526) (lf 46732801187861)) (node (lf 65424633159703) (lf 9371900836136794882072) (lf 9224480031222948347974) (lf 65424633159703)) (node (lf 12544200349672429731860) (lf 7527091336166825705524) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16846348531) (lf 882803394304573490) (lf 16846348531) (lf 16846348531))) (node (node (lf 1302559) (lf 3309947) (lf 134150485131286) (lf 1302559)) (node (lf 16845889723) (lf 8043618171436002656284) (lf 16845889723) (lf 16845889723)) (node (lf 8120901657) (lf 9371909862027747311674) (lf 8120901657) (lf 8120901657)) (node (lf 9445854496202495295672) (lf 801715503818244104) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 57728185999399) (lf 1135026961187029027) (lf 891820483057057818) (lf 57728185999399)) (node (lf 1515681) (lf 9372026940224896368670) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 1157552656710696968) (lf 14967070927) (lf 14967070927)) (node (lf 3227907) (lf 16374677516) (lf 3227907) (lf 3227907))) (node (node (lf 7583703087) (lf 6198817661073102192664) (lf 7748515307749944885286) (lf 7583703087)) (node (lf 181425459019852) (lf 7527055302971760164908) (lf 181425459019852) (lf 181425459019852)) (node (lf 62129453998121) (lf 16374833172) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260711) (lf 127550328307726) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 110511187435657) (lf 3309875) (lf 137447140966414) (lf 110511187435657)) (node (lf 1378131176279400482) (lf 7822194189957278826520) (lf 7305793456577180106802) (lf 1378131176279400482)) (node (lf 122059751022790) (lf 9371765739143089799212) (lf 122059751022790) (lf 122059751022790)) (node (lf 9150634525732254580904) (lf 91270269943834) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 963870386419859607) (lf 3490139) (lf 945846087204503572) (lf 963870386419859607)) (node (lf 7010591510958326464662) (lf 6641584557038233780252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907539) (lf 9371900851529957670964) (lf 65427317907539) (lf 65427317907539)) (node (lf 9298276040563618513076) (lf 1157552660737228868) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 270367) (lf 837748699420712976) (lf 7748434234160559046678) (lf 270367)) (node (lf 16980091061) (lf 9298140883638609985564) (lf 16980091061) (lf 16980091061)) (node (lf 6107586587) (lf 9298140910026889052236) (lf 6107586587) (lf 6107586587)) (node (lf 1144052860663513274) (lf 6125057697579801018376) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 128104447385737) (lf 6641539514444890226704) (lf 1126035154961088538) (lf 128104447385737)) (node (lf 1468220762757857351) (lf 7527082322370501181480) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 141301337702412) (lf 1827037) (lf 1827037)) (node (lf 3375377) (lf 127550328356876) (lf 3375377) (lf 3375377)))) (node (node (node (lf 25840603766799) (lf 3375425) (lf 1107976775717404686) (lf 25840603766799)) (node (lf 31339638464533) (lf 7600869289869380583448) (lf 9076843017243103920178) (lf 31339638464533)) (node (lf 14027432137) (lf 7896125292435443646508) (lf 14027432137) (lf 14027432137)) (node (lf 138553767592108) (lf 137449758998554) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 828750302635278472) (lf 3178857) (lf 1044932977064558612) (lf 828750302635278472)) (node (lf 8120639513) (lf 9297933718055750565916) (lf 8120639513) (lf 8120639513)) (node (lf 119311441649815) (lf 9371846809433940754486) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775538359) (lf 141303620452434) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1315079681179164706) (lf 837756396002107422) (lf 9076843001849941131286) (lf 1315079681179164706)) (node (lf 12819325103) (lf 6862999530218191224862) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 9372081028500401651824) (lf 6241869853) (lf 6241869853)) (node (lf 139104664395965) (lf 7231925392399170682888) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351112876781576228) (lf 7527055287578597376016) (lf 7305793448880598712356) (lf 1351112876781576228)) (node (lf 48933166964745) (lf 9150422822457658785832) (lf 48933166964745) (lf 48933166964745)) (node (lf 23757406242) (lf 97867339808782) (lf 23757406242) (lf 23757406242)) (node (lf 3424537) (lf 1107976775717404684) (lf 3424537) (lf 3424537)))) (node (node (node (lf 82208726765350394861289480) (lf 3260743) (lf 134153706717198) (lf 82208726765350394861289480)) (node (lf 1098981675319574692) (lf 9371783742546483036184) (lf 9224416979728653418564) (lf 1098981675319574692)) (node (lf 119861130461395) (lf 9371756733043346669614) (lf 119861130461395) (lf 119861130461395)) (node (lf 1657395039200477232) (lf 1157562554194542628) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 33537051025421) (lf 3309943) (lf 1108000964973576212) (lf 33537051025421)) (node (lf 67624193450035) (lf 9150395794262824747036) (lf 67624193450035) (lf 67624193450035)) (node (lf 9076798002144061472918) (lf 9298059835337991585850) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 675614712372772872) (lf 2039929) (lf 2039929))) (node (node (lf 1035927981531660455) (lf 963872580610506787) (lf 945847186716147738) (lf 1035927981531660455)) (node (lf 1056817) (lf 9371783745845017919518) (lf 1056817) (lf 1056817)) (node (lf 1826911) (lf 747686057956655112) (lf 1826911) (lf 1826911)) (node (lf 1056895) (lf 1099005861554880520) (lf 1056895) (lf 1056895))) (node (node (lf 11142112670088899641358) (lf 5829873772398985314328) (lf 9224416962136467374116) (lf 11142112670088899641358)) (node (lf 128107132035269) (lf 8043735271623384268840) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 91270269943828) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 134155988697100) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1243039680132513813) (lf 3457357) (lf 134150485098516) (lf 1243039680132513813)) (node (lf 93696104730989123407757334) (lf 6198817663272125448220) (lf 1108019662845558866) (lf 93696104730989123407757334)) (node (lf 121510330785989) (lf 7379535397975390371892) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315699) (lf 891810591411847218) (lf 16846315699) (lf 16846315699))) (node (node (lf 34636696870927) (lf 3416479) (lf 7231862349700968775702) (lf 34636696870927)) (node (lf 4094124085) (lf 9371783744745506291740) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 9371927876426256826426) (lf 14564384921) (lf 14564384921)) (node (lf 68727731871803) (lf 1107960283042840584) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 57727112224777) (lf 6641512492847125954576) (lf 1107993268392067098) (lf 57727112224777)) (node (lf 2105505) (lf 6715389554328785485864) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 1125988426656464904) (lf 17114587351) (lf 17114587351)) (node (lf 3293443) (lf 91262015406092) (lf 3293443) (lf 3293443))) (node (node (lf 3288670225) (lf 6346436649659320827928) (lf 9224254833649393369126) (lf 3288670225)) (node (lf 1679437) (lf 6715425585324827770924) (lf 1679437) (lf 1679437)) (node (lf 1621357445551554600) (lf 137449758998548) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3424553) (lf 738672804676943886) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 109961364504713) (lf 3506485) (lf 891802890870751246) (lf 109961364504713)) (node (lf 133602945179827) (lf 6641611576436974796824) (lf 9076680887656518287410) (lf 133602945179827)) (node (lf 7583965263) (lf 8043618180232095678508) (lf 7583965263) (lf 7583965263)) (node (lf 16980517093) (lf 141299189956634) (lf 16980517093) (lf 16980517093))) (node (node (lf 13745439023113) (lf 3408225) (lf 1125990074983677972) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 7527028272577902870556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 9372026952319524274228) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298276040562678857908) (lf 1126007669787672644) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1319071) (lf 711652306357305368) (lf 7305793441184017317910) (lf 1319071)) (node (lf 9298010295745849426076) (lf 6715371534432717832222) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003542139091) (lf 9372081008709192351820) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 7748371176069194350600) (lf 2072701) (lf 2072701))) (node (node (lf 8560081976655523119240) (lf 9371657637358869921808) (lf 7748380198661611896868) (lf 8560081976655523119240)) (node (lf 179226167328839) (lf 8043591156435308150824) (lf 179226167328839) (lf 179226167328839)) (node (lf 1826977) (lf 17248976908) (lf 1826977) (lf 1826977)) (node (lf 3490065) (lf 801730896981164044) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1215997190170869775) (lf 3506497) (lf 945853783786012686) (lf 1215997190170869775)) (node (lf 11363464596172608667668) (lf 9371756720948718764056) (lf 9224480020227832070194) (lf 11363464596172608667668)) (node (lf 14027399313) (lf 8043708252224643252268) (lf 14027399313) (lf 14027399313)) (node (lf 17114734799) (lf 1157516374705487908) (lf 17114734799) (lf 17114734799))) (node (node (lf 972878685320454280) (lf 3342697) (lf 891820483057057812) (lf 972878685320454280)) (node (lf 16711622839) (lf 7527055294175667142684) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 9371864823832450269238) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775440055) (lf 1157562557281550418) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1026919682631073957) (lf 981871586225446942) (lf 747687700647411738) (lf 1026919682631073957)) (node (lf 12819292319) (lf 7822239229252087496734) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 10805583898) (lf 8389369933) (lf 8389369933)) (node (lf 69827243728991) (lf 1098976174740488200) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1450157) (lf 9371765723749927010320) (lf 9076680879959936892964) (lf 1450157)) (node (lf 99135164195684672269221896) (lf 7896107275837910876200) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16242229476) (lf 115459526115342) (lf 16242229476) (lf 16242229476)) (node (lf 3195163) (lf 945853783786012684) (lf 3195163) (lf 3195163)))) (node (node (node (lf 96767761850504) (lf 3408201) (lf 134154512121870) (lf 96767761850504)) (node (lf 65424767508531) (lf 7896107267041817853976) (lf 8560235114981610897478) (lf 65424767508531)) (node (lf 1744981) (lf 9371783754641110941742) (lf 1744981) (lf 1744981)) (node (lf 1974481) (lf 1157532867514368038) (lf 1974481) (lf 1974481))) (node (node (lf 85837127663781805736280084) (lf 3449251) (lf 1126027458379579412) (lf 85837127663781805736280084)) (node (lf 11585104751533025091634) (lf 7527091322972686172188) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973401673) (lf 9371864826031473524794) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445145505848) (lf 891787497707782152) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1384489) (lf 981896874993221667) (lf 1125991174495322138) (lf 1384489)) (node (lf 1564849) (lf 8043699237328807100446) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 882794046778015752) (lf 6376087583) (lf 6376087583)) (node (lf 2105599) (lf 1126034056389017608) (lf 2105599) (lf 2105599))) (node (node (lf 12819226791) (lf 6641530511643681980440) (lf 7231925408891845099558) (lf 12819226791)) (node (lf 8560262142083443769540) (lf 9371927866530652176424) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892551) (lf 107762944606228) (lf 1892551) (lf 1892551)) (node (lf 3522847) (lf 137455329034252) (lf 3522847) (lf 3522847)))) (node (node (node (lf 47832447000599) (lf 3162451) (lf 91262015455252) (lf 47832447000599)) (node (lf 135802102669491) (lf 6862900449926877265948) (lf 1126034062831468648) (lf 135802102669491)) (node (lf 134705007206597) (lf 9371783757939645825076) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 141303620190258) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 52228882882575) (lf 3539325) (lf 9076536757075279380502) (lf 52228882882575)) (node (lf 4094074925) (lf 7896125283639350624284) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 9298140907827865796680) (lf 16711885001) (lf 16711885001)) (node (lf 13946306041455445884986) (lf 8559964864919107715080) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 89464347826477860678565896) (lf 8043465042451602014224) (lf 134153706717210) (lf 89464347826477860678565896)) (node (lf 178125984563269) (lf 7822194198753371848744) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587295) (lf 17247141900) (lf 17114587295) (lf 17114587295)) (node (lf 3416479) (lf 115454224007180) (lf 3416479) (lf 3416479))) (node (node (lf 11879702697) (lf 7379454317788934766616) (lf 9076689888258703278118) (lf 11879702697)) (node (lf 12249052440094493409292) (lf 7600869300864496861228) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803301) (lf 801729254424723478) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457325) (lf 891795194289242126) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p37493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc1b882510c624c8c73f92d90ebe4de463a4251a70e1d7c1b8836b0b9a094463a8e7f26f34de47285387a7020dc41b58679045a08a49c385cd04b14e1e3b28761035618c29c0d38101d54e0e09d82588f7b1e1c3de53818ebe1d946658763199a17ac65b85ed175e17a43b085af0b561724318938307be4e143369380a70b1d8c3b0837506e216fc34b85e7027606729c0c5ab0b4a120c3af8763199a1d9466585ed175e1d841b8836b27021a7a9c1c7650ec2172431786310ebe332c3b18ccd0bd632dc2f68baf06e20dac1c286950d3e19b49c0c13b049d4dfe1bf88458b6e211447388aaa6fb1734318537b81da2b92075ce331b3e1d7c2d2836b06ee03ac57280d11be54de611a8df2a56b19b495a4885889a1dce000888511821dca9bbc5dd0c911fce2ef83aa8f13239c3c4476d8fe61db41ce537589860eaa9b9c75f0af616ca9b8c54b01d54dbe19c8110a6db182c3774ab7a6da0bf417c8ab6a6db2aac1838af4a6d713843ad82ab06521a9c1ac86df268a20ea9adc43726b54c6e98d80e2a6d31d7c325536786c616740885365824203a29a0c595268211c29b0c7570a621bec2ca93610e854d8e2ca930126c3240444e535f82420c3c19a8378a69b0cf40a8934d268d4d469a88524a6bb19a42df535b870a0f829acc4f909091b4e2b793550da54d5e1c2854d08094d562a2854707214d4e41c83588da710c436985b2a6a3115c22c86750a514ce699c8358a69f04ec0d246d3878e105a367c6cf0b7a1b4a9a6c29f0ce608aa9a5c9010f914d263c388a8a68f054414b53458f02237298dc5950f9623dc44f4b85975e0cc45c2446d8a6211b206ed31b01b94d0e47b87fc88db1564236423b864208ea2a9c1210aa603aa236c4dd088a16542369341913e222e47b888a914b1e144528594a67f166420b48798a7e06ec1ff8801114e21e299ec2a50d524cee1ac9301267320dc480c90312011efe3df87ab91d21eaa40ec51723a508ee17b82a504260d6440e823aa66f08fc99ac359103b207447b8838a66713fc3765331819e220c3e0c8d30f814cbe2e2838ea65b0bb4143932b8cee08b2994c60f0ddd362610283130276361e6c48d8706f14c9e09193130b560de2992c66f0b7d4c8e09d831304a14c862e085bea63f0c4c1028378816f048c05b410b823e042a98ec38507c94c6e3e883590f0a20fa98cc11f024627ba98bc74f0c954c5633b85be817b048c28080bca627048c05e5311823e0ce4085530f90da220a986c5df0b7d4c2e2ee85bea613234c3ca47478eae158c3a34491893212442ca53078e92177436a482d920620b2982c87711961f3a981c7570ace1d1a980c7570e8d4bfe47b87caa5fb0d6446488cb10794bee47b88c491d7220c46988eaa5eb19b43398fdca5cb17442df52cb8ce616fa447c903111d21ee481887aa58f1fb40a548ad915a16da765c7ef0f5f23043d74ebb8b5e0ddc1ba8062976b1d943b18bb7176217ac5da414f8ec21d7c972814e90b3226c42c4e83a57e1faa70fc76f0f81380620392948efb1df44274db98efa1fca409c7f30f270e7c3b6c77d10b5053e0a387610ebe16942ce814f0cde177438a88130a49053e0a387650ec21d7c2d2859d06ee0dc41b182990eda16e42dd86490c961c5438b84070396141c1668111029e4b2c70f8db90a4a4bd470080f1019e01143df877591d21e4a0a7c3630eda051c1b882991d0616741b1837702221d843af85bb0e2e0b3438a85070eca16e432581cb0c9204a40a792c725ea3aec3ba8ecaa5eb16bc2ce841725db130c04d476d8eca1d843af92ed0c92193c2de81ad0e2d053e094876d029d4bb63b287610ebe4bd497652cb825209a496592c2a5f317543084815902a1dd63ba92f78ee6000297ac5af0b4a167429286750b7e177c20b52f389364bc61cf844d25df214c4748880a5db1c6438a85bd25d2192a436c8d310d94bae1c18769908a1da43b3c76700014b0e09492c2a5d3069c31852e78efa1fa2972c67705e21c5a971d2a910fd4b663b2876125b14a8e00092a302711e8e47387a2a5c3034406652df84d2126c96b52dda5aa112a443c89b110d22c62db844b11624b6e4608884a5b3070c31847ed8b6e1fb447488ac9d971d8c3b08815110a0864225822f08be1a6476552d7889a086c96ac8871136205a963c269258d4b4e0b3814ca57304a413485b72572086a968c4070755204e3b1875f06e20d8c36586cd098a0a5a3b6c7ed0eda204c10d52cf83560512966c0d100ed4b2e0a7928f10254b260d58140842f085c409876d0fda0532963c2671c214b1623d8694a58709a410d52c1916216da408c811257f239c3f052bd8ec61d841b8836b049e1a5a3c7c8e70f1d4a46948886ca5771d943b0862ea57322c495bc8c110291dbe469876ea56b1d8c3b082490d2d4a5694a83f490e3226c438477187e621b43b892b38ede000294ad29510d94ac61cf92afa52e21aa956c3f307064aae43492a991ce2112953c14f25374a6c3f647798b6e22cc3bbc7790eee0002952c00125471f844738766a543034401a529f873e4a76429929b8eda1dae3b58000a53322b494bc8e910a54a563b888af915e16da949c4c308b94a4646988aea51f23a43f6528d8eca1d7c0f0864aa51704a40a7421582560852944c12b042d4a1e21481f90bde1962942c3a107bd) (ReplayFast.packedGroup 6 0x40e2f486e081d716ac1bb83710176236c3af87630eca34d43aa85af06ee0dd442f8d2d09c203ac4e980672782005400b8be30c320ad46cd8ded0dbe034408140eb8ebe1d8c3b28d3510be34b407582b51b062f8a075c75f0eca217c696883902321d843af87651a6e0c243aa8c6706b2227c6c1837706e216ac05f804700421d7c3b187651a6a13843b08d370a8604643aa85af0b3a03ac5b785650b2a109c21089611a4a4ea41e5841681d71d943af859d06ee022c075832126de33ea6c1c37706e216ac05f875f0ec61d9469a84e1113e1d8469b854302321d5400d8d05085616542b2936716dd217e3af876510721d8469b830902321d8c69a8755011a023c5b780eb05560cac1ac875f0eca16bc1bb837518ce4bea080c8390fae1ed43b0875f0eca34dc18481190ec634d43aa85af06ee0dd415893bf14e604042c184e109d634b468293ab011a023c5b780eb06560d6403189d310be1d943af85ab06e20d340fb804b17c6042400d8b6f011a4c4a42fc75f0eca1d8c69a810109d634142708d2d0b061ed49df8a73056220e43eb87611a6e0c2408c87551b0602340478b6f01d60cac1ac810903ee013c5f1801b1a8d04063af87650ec634d43da93bf14e60ac446d879902321d542d5837706e21b8442f806f017e34a400181012782274c9e18c6700b94f0e3b2875f084e10ac4b08d05070a4ea2633c7650ebe07cc0f68c4b0352319a9e0c015002e4e3a080c37706e21d7c3b287631a6a1ed49df8a730b56217c05d82b10ec234dc3aa88db0dba20e43eb8309023216bc1ba80d1020634b4046808f16de03ac195810106b2012c97d4103913e1f5c3b0875f0eca34dc2a181190ec634d43aa85af06ee0dd435380eb01162dbc2b285950206013497dc06313a5217e3af87630eca34d4158875511b61b7437087b5277e29cc1178d7f1be61d843b1869906ee0dc42d580bf00061a8444f885f0ebe1d9469b8543023234d43aa859d25f60dec2e7847b1bd24f041c28d05271e00544e9842b0b2a0efc24b8393099e34b29e0c75f0eca25841c68029002e274a97dc5c925f54efe158811909de01a405653bd8236150c0349388a733046c9cc53bb8ec61d8423d866b0d294ee61ac80af10761ede46f87b6a76f20ec1ac53b59ae6027c6f953b38b8a18429d8c7650ebe177c32553698eca4da29d7c11b016201749d6c7b711be1e6a415c787105520864818820a7570ddc1b885ab01754ea62d785a508094e9e47193a5914e1eea9c9c1ef0cb54e362f7938ca7130c240714e8b85621b826b0d3891ac23a2c1dc8e96a71f1d943af938f0bd64e4a9c7c7650ebe4e3c68253a386ea0dc49a753a1a73622729cfc595273b1edc46f88a08f071e0c3ce539b92061f529ccc0b10f96038a468c8e911a14e5e2e88696842f04a410b53899ac20ef49c45395824e4a9409b53938be22f8a9c8c5d102854e3e2f68bc2a71b00246b7538b8ec61d843af8d390d4e34ba9c4c3b31d4d4e1e3b287630b5e16ac1ba837103360f842ed8610a70b0f6c1c653818eca1d8c2ed818f0c254dee3c387a0a6f319b42df4397872e4a6694c85b6a5f71d8c3b085ab0b4a1a5c34c866b09051ff697d87fca57b16bc1bb83750032019a948c8e10dc1347645585b69a3716dc94883f092c31d843b286350ebe25843b18d1d1a364af40e187610eca18d40d88e51257617042e58ec11d3617ac2f6837f109a04d295ec7650ec2172431747cb8f9623dc3da4e7f8f0623226b2ccdf0dee346230dc7650ec6184c00d86108c33186c2dc861896e303ac03d82a90eca1d8c3b0875f0eaa16941bb836b1aca2dcc5b78b710bd61df40768a929acb01e42ce837706c6044a6b0cd651ac20ec46b74ccd8dc20f0c431c8e10d3f232c43146998d3e16ec34c4ccb87860dec24547fb8f0e1fea5d7c197028126fe33585be8ff30e741c08251a5522142075c25101d617042e48ec081d71d7c3b18ccd0eca1d842d585a50c5e03ac3fc84e709d6330c65b8385090525560fd842d0cb50c0e18187288ff31d7c2d2837706d64dec128875f0ec633343b28ccb0ec2333c3aa85ab06ee0dc42a183090e521df447a8353056a0adc3bf8baf1496231405f865b003610a465b477d8612150c370872908a3236c098c8f711e903ae3b2876104a21d7c3b18ccd1996333c3aa85a506ee0dac0758baf056a07e409886e111b623743bf878111ea231c32d85890e520c249bd4131826204b43b287610c5e18c43af8763199a16ac2d284e109ce13ac6638cc3196e11441c2848b257a06ac11641318ebe1d9466580eb175e07e43b18ccd056a09443aa85ab06ee0dc409886e10b1e13bc32d8a4b118e02fc3c080030fee05fa098c75f0eca332c0fc8763199a0ad412887550b5e0ddc1ba88dd11c21e043c188c70ff2196c0bf842d0006019c4df40eb8eca1d8431783f70c6206c4128875f12aa1d8c0af80eb0cd61a5434b85bf08be11ec117813b0baa393474b877d026121363f387e991362132075c0eb1cfd1df63f4877d07054c8e283848d08b939fe3b1876504a24be476040eb8eca1d84317863101d61d8c3b085af0b5619ac34a85bf070a17f49c283de84a31d7c3b18ccd0eca332c3b085af0b5617a42f685eb175e32dc9c082510b9219ac318862f0d2a4e141c283de84a34e1c3af8763199a1d843b28ccb0bda)) (q (ReplayFast.packedGroup 6 0x16ac05f8a7509de0adc24885e90eaa1b8447188a70f76046c14b8079015e125c2d785a506ea0dac074838501da019c58e89d5277e00146508be90206319a074c7610ebe1d5424885e906ee0dc42d580bf14ea1d8c69c829700f22dc42d2836b1a5601ac0748b1c852f114424b87610ebe1d8c69c837706e216ac05f8a75056e12442f4875509de1b8446e88df118e172402987650b5e16741b183e117c6134414b866d0d2a0e1468f84250d9e274c667829f0bb6184c0a8939318d11b3e3b1875f0bae1b2a14bc5ab0b3a13443b1875f052e1b3c33386ca8d9f1d843af837106c634da24bc7610ebe1d8c69c837706e216ac05f8a75056e12442f4875509de1b8447188a70f7617243b2859d06ea0d8c68486190c22175c2ec85db03364ad414c8ccf092e135c4e944978ec21d7c3b18d3914ea13bc15b811b06ee16bc1ba80790db602ba248c3770b4a0dac07484910b5e16ac367875f0ec22c743b18d3900a634242f588f489231d7c3b08b1d02321d8c69c80530eaa0ddc2d5837106f62f8c2488d09085217ac2758ded1d5e35a40018ccd07860d2c1a982ab056a0adc42e886510c2333c5f48a751206229c46f801501761f54471879b13aa01e4047808b0db201746978b7301a2125c0824d6980a61d843af87631a7217ac1bb85af0b560dd41b880bf1ade29d436dc00700ce2752248c75f0ec22c742d785ab092211441f144918ec21d7c3b18d390922128e15a82b717d2006c53a44918796000c5f187610ebe1d8c69c80530eaa16ac2ce86db14ea13bc24885ed17d200644ea81fb085a360c36e86a1099e34bc2518d1f070a34ac0358de91ad2378a251c1190a8200a402e87a10f3a210c46588a90f72165425180ae9b07014c21681fb0ec21d7c3b18d3909de046446e88e311be229c3cd87bb00ba02c4014806b1a3e0e1469544918ec21d7c3b18d390db629d427783cb00062f8c08c80530eaa16ac2ce8ded1d5e1b8403588dd11c634ac46f88a7070a22843dd8d1f015e10942a080790922134469746db8796000c5f181190b921d843af87631a72014c3aa8017003627545f481fb085a17b47578ea71ad23b0c36d866711ba1a5446f83850f36347c014805c9ad31d843af85ab0b3a1a8424d84cf1a5d333621485eb09d6333269bc29b1a691b3e22883de852f1d8c3b0875f0b5616742688297199e1b3c4e94d3593a6333a698c6670b8634b62eb85be8bfb17f42df4d2980a61d843af85af0b560dd41b881a507c62fa4682d38d1a112c6e2a1938916361ca264fc4c30129319e3b287610c69312e1e5838c97c7173c9dd49d38ec21d7c9c589d31a5d2dc608d82b709de02b45b7d3a70dc12c6e47e87d1914e1f42549c7650ec617643094a738cce16fa4e9c07f1c2125862e785be8203040458c8af7018e2a4a080c10116ae030c67b48f59b3638bc0688dec907319ac94947df8ec21d7c38c47878f0e1f7a228c4510f0b1d943b087818b9218c23bfd2fd0cb511460d493b082a70f2c0104101818a03045b640538eca1d7c2d2837706d6014c0768b1a81d70f2c00f40538ebe1d942d7837706ea0dc41b5836301d601e40808067264e274c539805312c200a46a3809f1afd040e9d186072575014e029875f0eca0dd41b1836b06e203ac03c8101264e4ed453940538b5e169420285cb0ebe1d8c3b28d3506ea0d8c1b5837101d601e4080932714e60adc277837700ce274c3b08d370612150c08c87550b5616749dd872911ea1dfc44f88db0dba1a842698d2d093e128c6cb8d6900a61652080c0eb00f21d843af87651a6e0c242a187631a6a1d542d785ab0b4a16741b88363000611446948c6714e613bc15b8781020225849ab84051a0a11ec5b887290efa23d49c7877f11b61b7435084d3053e34b40a9849f094a0ea4751410182321d843af87651a6e150c184800308a234a4080810317c603823c0c1190ec21d7c3b28d370a860c2400184511a52040408180e10f02312c4b047818ec21d7c3b28d370a860c2400184511a5204046338a730ec634d427782b70e4a16ac2d28069193e0dc41b5848b04b2046408180e10b5e0ddc1ba83851071040e3e8878511fa1d7c3b281028e4b04646c1410181d601e43b2875f0b5616741bb837106c6043c5b780c3020234c2228c0eb00f21d843af87651a6e0c242a187631a6a1d542d585a50b3a0ddc1b8836309ce4d9c0878b6f018634c429485250de2110c39288f90f022234237806b08a14d9e3af87630eca34d43b08d3701d601e418485430b560ddc1b8845125f7139c08c82b700d6360e05887cb01bd0a5e1b88363052e179414d4cfb843a0bca633c0eb00f24eaa080c10108a302ec53941018ebe1d941b1859d01d601e41bb810f16de1d8469b87631a6a1d542d585a509de0adc03e8d2d089e134c29386a10de20c242a1872508a21b72075c7650ebe1d8469b830901d61dfc47a810098971d943af8be38b5e0ddc1ba802925f521e62e9839090bf174c1c74839a5f61d943af8047004e312c09d802082071d8469b83090203150c3aa872881d71d843af87651a6e0c2408c87631a6a1d542d785ab06ee0dd43da88db0202327c0758a7309de0adc05780ad000601ac0338d2913a600140038be31a0a20e4096813b1896009c42f810307c9217e0f9837b070a2584213887890731d541ba8371034a) (q (ReplayFast.packedGroup 6 0x1ba2373c7630dcd043608f810c8223047c08847538ebe1d4a39dc7610e751e7e092879e8cb7048c32d4ccda7622dc2455c5e1251905f60be883b86b220ec3fbc8df0fed21061ac8595269221023f0c5b70fc222aa41bc83706b132861ac8843108131a609492d297c3126c5f04c678a52116a626c67526412fa633c9320900b240c402421b8256096c10d4be782564b5a5f0c51525e12ed695783f496e719e42df4b7191921d943af85af0b3a105c3244b6fa53a0e6a58ec4a5073d235646088d48273049c09c48ed918223b2549c12b0435214e4748853073529d6409928a8fc3239c3f0813493a7145c97949cd8c3a146c1fa47938f2620624dcc0530eca1d8c47a86f5176a33e42f88cd491eb1d943b1876111e9014e3b1875f00a64e3c4dc85ef1a0d1fb63f6814c93731d8c3af938f17cd22d645a85b6936f12341cf48f59a662f842f88d0280cf1bec37b806691bb26dc4e6803d133523262d785b90eca1d843af859d0bbe105c32781a90c61231e09492c690bb1e544ce803d13711e5601c803b16651dbe078804500021dbc3ca47d5823201ac15980b08f77001c0f98027275d1a3e33f868f0b7d1e8610380628f3f110410780648f3b10dc2a385b28cb31d7432c476d887e018a348c6910a9e1cea3aac761058a1a1c37546db86121c9a36cc66f1a591b3e2e293848cb7023c15e81f88c37172c1c646198b960e422d5c4f30aea10c42d944d186fa108c1ff44a38b2a4e84084449189ca0df41df445182320bec06280de884b138c03e80ac86ef0464182802701c50dae0008e1f01910d8e15b84ef056316549ce80ac83f313dc05d41138eda053207fc5cb071d03b63b287630bb2036e1e493b280cf03b406d80ff03f20f541e480670ec21d7c1bb85ab0b4a0dc41b58259017e122c6508a75022637ca0fcc0ff01da036c03387610ebe1d8c69c80530b5616941ba837106d609642128ca10bda2fa40d283cb0036128c2458a75022701b469540ff81fe014c3b0875f1a1210a43b18d3909d6036c1c985eb0782219445388e301da019c3aa837106d609647458ca081ff1d843af8d0906ee16bc1ba800300ca03fc4ea40fd8b9a4b62076c7610ebe0ddc2d7837508a2036c03387610ebe1d8c69c805306ee16ac2d2836b01fa03b458e811307960f542458d2b1d8237cc6cf806f0bda009c6508be902763132089c7610ebe0dac2d2837701fa03b458e8053008e1d8c69c8d09004217ac0cb88f481ff1d7c3b0837706e216ac05f8a7500ce001c6b940fd8ebe1d841bb83710b5602fc53a812d01b6019c02985a506d603b407f8b1d00d601a46958ca10916174c07e80270052313468f813b070a2fa45498d0481fb0dec3b0875f0ec634e4029837106c6351c07e80051a122fa41c28d8918cd036e3b0875f06ee16bc2d585a506ea0dc41b580db00ca275405f80ed14ea2c7407f806b092234ac089935b07c6319c2ea81a926d1044e3af87610b5e0dd41bb80db00ca27543b18d3900a634242f581131b8635bc0248d9a8227044c2e987650ec64be2089c75f0ec216bc1ba837701b601944ea87650ec616ac1f081131a1235842e392f8822716ac2d783e10eca1d8c69486190b824e1a07fcd7f1a9a01246d340fd89de10b40fd811d0bd6001c02e83c30f42210c43340db8ec21d7c3b18d3900a6000c15885eb0bda34245f481f90036006453a89d502360adc277842d09a201749d7879f0f421e744538843119620fc45487b9015e1d843af859d06c60ddc03c811316e61d542d2836b1af603b407e80ff163a0d6406d859489a31d7c3b080530ec634e415885eb1a1217b45f4801913aa006c53a81f900060ddc2d2836b09a2186c0768b1d004e01a4626813b1941186e029842d0ec21d7c3b18d3914ea13bc15b811b0eaa02c43dd88a7119a195a268c0530ebe1d843b18d39056217ac68485ed17d2006c53a84910947019c6f9449180ce1d843af83770b4a0dc41b580ed04b22c740348ca085631d843af87631a720ac425182b103f21094248875f0ec2186c46488cb11c21d8c69c875509a22fa400d8a7509de1b8230dc0530eaa196a268c15f0eca1d8c2ea85c10c25125e035853d273112463b0875f00a60ddc2d78375085a114603189d4884b019c76041f980a61d843af81f903f62fa400c89d48563019c760875f0ec2109453a87631a72342427580530852019c3b2875506e20dac30c8197002a09644ea8ca103f60ac432c88c911964a42212c42500f21d843af87631a72342427580030eaa046c15b8b6f015d10960338ec10ebe1d849d58a751a12000c3b287630c32065c3b0875f0ec634e415b806700a61d542d585a506e20dac12c8ca1199a37cc1bd806d091634aa14bc5d50c91040e453879e81d307ec216805880cf12442f485c90ec21d7c3b18d390eca1d541bb85ab0b4a16741b8836b06c6019c001938101d20f540768b1d0232040c53a82b709de1b8446e88e311be229c46387bb015e01e414b92bd0c26175c26b829f1a690a5e2f480530ec21d7c3aa895513a9040e3b0875f06d616941bb80ed163a0464248806701d2000c2f485c90ec616bc30d80170b7a275434a810300524d5c68f410380a610b40fd875500ba1e7c45388cd12a903a624887650ec6172497c40678b5e16ac24b806708a20f82033c7610ebe1d8c69c837706e2) (ReplayFast.packedGroup 6 0x16ec38b47df999a1d943b0875f0e2a1f7c2dd92e8a87f096c40b8a92a87b23b43814da787f6369aa1dc845070150e62e685bea86f04c441f54358b921a5aa19c515089950c609a942f8fc64a3c0a6529ba53605329f6d28f27d9214e1f8885310d550b673f8908a85706140ac53a3876234da9bfc3b107364e8c4284d6f87624dfa6add42b1ade059c6ad542b82ca05dc7334d9f9b3e0fdc1fd8e9b0b964aeaa14c2bf0dd9509e08e889f113a1e0c3db805b06a602c2a12c5a10b3213f427b9350a8471514294542186860442a0fc01b058e02faa0ec48d08b1506e1d686149d47072c7514e0b813a008a704ce0b1c120de2a0cc49f25f9505e0989352a82b127c224541388be141c22d541184b6056aa07c03b00b55036134814ca81709bc0a65409891a501e22f8458a80b17542df5403891a117c22a540186ce0db412953ff880e19429fec26b15254fee97b87c301954fe618981fd06f14fde2ef83a69b2f365c6ca83789c4f389c7128378a62f079498b53f582be052a972c677048a4b929f9c4fd01754fa62ed93e8a7e340ec1d98edca7df194c2fb53ed84b605329f5c49b07394fa60c38158a6734ce43a253e78582068a9f2c48d07494f8e7178902a7c3092c9c853df8b8e065c1ea8614a7bb11249edc3ad27b312341d453d787ee0e429eac4c326ea0ea421883a9274e0f449d953d3a5661da44368d46a7a319d422d8459095e4eca9e7c413270d4a969528134a79b14c41c153cb880e1fca9e4c2bf0dd50f3620983cd074d4f1e2f081590c1a193269bc37f109a04d2150c40d1a6d0a76150835d053934de69b839aa78b0ec41bf53c38d4e17e29e0c45f07054efe0b8814c9a8f0eb46a353bb85921baa9dac1990dd54ece28f85210b654ec62e7838ca75711ec22c53a78cea11729d1d2a906fd1da63b4837ea7430fd4987844aa73b21641ce53938e7a1ac20c5c5db03ba062c0ac538f8cd2170c2df4e118a2e38429c6c3db265d4e2e1e5838ea7130adc4205387878a0e9a9c2c5d907920e9a9c0c16502694dc6217838ca6c317649b0536f84de4a2a9b6c7dd06b1237e46a88dea6d319dc9a4536784da0984420536187920ea294cd29907394d6e1fb845f07214d5e164934d89ea1baa9a4c5c50b7d4aae95583f0a68f0eb422f838ea67b1abc2f8814ca6670ec41ce53299ac21d12993c3b9073934e669c85b6a63f103495883f0a6370e74977d2ef08914bf604f80870f5e4bda97dc77725f3205c94452e585ce08aa96fc2bb05354b660368448a5af1c142df52d58b760512969c5d302894b462aa831d26c91d363a68648a58f17840ee818102b14af60248032a56b103494f5291a35623dc80d528d8936127c87c4d479a8e0e9a943d1bd08d2426a761ce4510813a9e0bb81349d47096c0ae4e8b82be04d2717c48d25a1387e28b83a70752101c2468e1187ea4c3c4814df3910e1f9a6f6c3ad06fd37a611a88109bc7112496a92889b87194c3264da788d234ca6c4c04925661e440194811a512204409c4d838cee0a2c1164d7f87e235ee955837e92c319a44b04d7391a21aba6b4c5df1a5d3586452890a9a9b202c3bd4d47880e0fc269cc887089134de1f883ad07ee0e3269ac76b252e0e72699c44925c60e0a697c66925c934ae5498d29903221ca355c73d0d552c6e11781389207145c22648f7881a0e7a474c65711cf39fc44f48df8d62113439e85070e39234e196933c9197046498d40dd82320372460c32726c11eee21587ba86c7046c1b148b982322c6a3bec7590ef922de15d934c916704a496f449789d2125a454c53d25f51f5627487d48923108c248442582361092268c53909a11b6e3ac86da86071d6c18148a78ec64db244dc2c1263d225e15d934690871d8c99446e18eb61b8236fc75b0dbd038608c80e081bf046406f40e38232038a3a1c7570e851d163ab87448e831d5c3a04057823a015a36ec75b0db91c8e3ac8722826b049c09a4137824e04da099c1270265017608e805c80b3047402c46558eba1952058c11b016102ae08d80aa815b046c05640a9823602a2057c11b015d1ca63ac87288e431d6439047278eb21c9a32bc75d0cad20ce4218832901f210c40748039086200a3e9c8430fa521f6453889690cb229c43e4835914e21923eec8a70fb9000641a8000903320d440c47c7906a1f1a3d4c8350f511e3641a878c8f8b226c3e247b191361ec23d3c89b0f4d21de46588769017232c40547ff91961ffa448c8df1121223646f888c90c3237c430482591be209243ac8f710e920be47b882e912b240c44a47c391821f0a3d2c8c10f491e464698790914723a445c478b91d21e2a450c8e7116d16de45985b68b2b22a42ca489f9146165244ec8a10b2920fe44f8594907b22742ca4359907e0d623bdc83d06b100063bd8000820b045c0824107822e041a02dc11d00b508660958218829b04a40a6414b8252052a084c11702111a463b086909a131d8c99947a1824a1e823b6c1250ed907e609181f881d3047407444518a6e11424aac75d12a9341e27c935a9a0b04849b84d03823e4dba67cc43726ad0186092806080bf049402f4065824a0192031c12500c5039e09080e681cb0484072410f823e043a66ac75d250d02fe09180be8173048c05c40bb824602ea377c7630ddd1bb63b186ec8dd71d8c37546e98ec6)))) (q (q (ReplayFast.packedGroup 6 0x1c7419a829aa8c313cc3ce545f87ea5176987844ca8a319ac67f4939857e50a437786b719fd018603085070256049c09491990bce0eac20383a90862406ca2a85b522823e7c1fa81e110d621bc0ac878b0eea1f0ca28809521ea03c402080cb009200a478c89390796151c202545182be0eb4093812b013a006c0098f189287250c37a894480c304ac09381292332179c1d583a9086207840ac82bb0256049c80d94552282018487a80f128a224fa030c12702563e7c8a0901b28aa51748d680950036145c78c80610092246aa2ec457012a13e400d80bea8b7179c1d54091867e02442bc810ea8b315cc0885455824e04ac0948e432331514628d8517236a4e9c8d64e4383c217846a793d1067e04426a7c57d0afe1942186c205061a095a48ec1870bb6185a487c12b121e04a472c8e4328a6357409081251b1a376c6db891d1c35243ea2c8763024e04a448794551b5251446a7490f86de047c090836906e60d84093890f28a6375470a8daf1b0e03c40688922a8b3167c092811f024216c409181291bae36cc70b8d8b01a22444491804901e200e46ab8dfd1252007c04a94578742105a6a7cdfb1a9e514e092812328a551566c587631b015146092812102520124488891f0ec6373c0688df8923f385c0688dd6923b03440248910921f0494091891d1ba235446d58d85013e0124487491d8242048c48f8d791a923694068809f1239247e08f812101e2248c48f8d4501a2352a48fc11f024603c448f9451013e35f23b1c11f02461d8aa29c18500395146092811f01e20124489544ba8960e0aa27c2f10a4d39462f18e50a89b0fdc1c1544ba5c6112a978c49d25e1390e09581271c85512633c8458a88f0c5c311869110f151063188633062e154439d53f9876217dc1cd885911794f562f383a6a7a307849d9c5e102b94ea62bc810ca6bf17743a486caa5bb19dc11552bba51e4a5c1ce86a702993b3612482269d8f19dc1144ec18252099c94d4ebf857e4f2437786b70d7e4c8275dc6c127913ade27a86ec9d5f13c422784d29d3717549c74e9786260c341b2835b04560a6a741c4c50ce21162421c2c9108539b603484e3015939a69a181b89ccf022c05d4e5f8aee0d0436387528c0f140c05d45fd8c0e17f272bc0bb017e1b3c243848b098a19c42a2845c9ca313341d54e4d8f9602b271fc5791a0538ce28186ee9b3f27ec5cd806b152d366e337930a9ab7175432e864c9a03151c2a6845a999b19743194c5f8eea1eac0228e2f0111014e02993f898bb014c9ea4be580a64f425f1c05327651e76029879c8b57014c2d546d380a61b4a44dc053113516ce029935e86f3014c2d9425780a60de212ac25706ca09525a0c0f104d62d023dfc7bf16d52bd60618af4976f317462f86f318b51f860af87e0909b0e04426813696e3057c0a14b5786661d125a6c56b06662102422c84507052cbe480874496572c045af80c119b92c6e53c8b2f018a2caa4dcc44f0a492116093884491c30adc27786df0cb2232673f88e08fdb04a43f6411382521294137811291572c7c5d6807d13f91f7e26682988f7f33d40608b168f0b1dd4021476582ce231a3b1c28b01251d8628b844a8ebf4d1444e45afa5820e5e95b9288870f06c458d437581e2033c3df808886e32d3459e807f13e5054e3798b56829f117c1c040fd8d460e5a076c6750b7d019e08287870b29014e5b887851192019c2e587650ec218c402983f701fa22ac0a9840701da049c0a78d1b0c3a34044b08e68829f2dc43c2840702a603f4455805307ee019c2e580ed0eca1d8431881b102ce2f8c30e814f1a0103b671f81291a3618740a78e5680cf4ea4029c06702a603f4076837506e222ac0ce87df075a014c66687650ec61d8431a9441034e34044dc86f50bde17ac5db415396e21e1420380ed01fa393409381530ebe0e1c68d415396e21e1407688ab1cce03f41ba8371033a39342038ccd0396172c95d83f71d7616bc435928f0296054c6ad475f81da1d7c74b4be3824e1f8247ac16702951f7e1d687630ec223d42f785eb17c91e1603383ad11920e9a2d2c185028103b603383ad11921d943b185c10c21019e2d2806701da2dc2033c0670b4a1e145f18eaf0b96232407e92bb12c239341fb8ec7024e187428a87708f0b019c76045af87e20fbc30e85070fbe3b1a2d2c7650ec216bc2d287850b821014317478580ce03f47268e970ebe0dfc9548387024e34723afc3fb1b350e1e30e83871d8d167696e821880cf019c3af84430b4a167429287de80cf019c76687851a0306c466681cb01fa22ac72b8e6d02ce04d4741814a8ebf019c3af8ebf1d9a19ac680475f9b3e3adc66687610ebe19a43c281a70e2d367e33a814f0ebe1d8438a8507119251042df83f70b9623243b2875f0c9222ac2038e5f1af60fba680c8c919ff17242df4cd784b608bc11443878b5e1694202944080cf019c66681a90eca1d842d785a50c6a18c41c3840480cf019c30e8e51024e22bc68e886d2552335c67f8e9b0b964aec1fb83f299ff367c1bf4cd78a3638ca033c5c90de2333446487610ebe16942ce87850b7e069c335852319fe019c66b4cff8ec21d7c6698d010dea33fa728c0fd1ca1335e66c86f319ad50ee093943aa85b50b432b5445a5de0e7aa21c3f706fd510666687650ec21d7c31a862f034e) (ReplayFast.packedGroup 6 0xecc08949b98a8a15b44dc549d8a321132a4dc3d5074d1e8600e8023087e1e82a4cc229061608b2a4bc5c128094eb615b84ef015e13669d6805a89ab13642cc84d4a92b0aec0ff815103451b7615b86dca92715fc08754918cf25244116948fa6220ce408884bf291d524633c833f01220444a47c57308b9523628c844aa91313e427883a8a90f134c33c8e96a90b07240e38256a5c7112497183808d230c5c348547d8bce4f541d584f307c951d63958716a767179499251998f120042148c29102b91ea63d4884e929b15549b240618ba6050a019c061038600cc0309475028124661f283a8806700cc48c81df03b20184487818302a2466412b493b838606ba499c3470afe044248cc061038606bc0d68061006624640c181ab122b24540ac4919835600cc030890f0b9a05040a281810616095c19a93b2922b16e40a04913922a24ec4998912922b253448a803d1231253601b893312994fa60c385c7028206a49f454798386173431954618b8e1b62539c5d114e54e861008062a5571bd437d896e8e2715c43898752a14313fc27d885e9c7f15ec6bfc3410ea525262b6837909e613c442f48798ada51822a5c3fb06fd00ce43c81db039604ac0948fab0066101c03085b5205610348f081e30bbe152c023803900923c9c9fb87f3075a0f2c24691df07f60dfc423884910da0fcc4a4910326ea478c28a91eb1ad2479a4a4c7ab00c2243c62f808504b602748cc801d032a095a48bc1c30b9a18da2a5c129025600cc815840d23c2177c43c81db080e06b49fb87f322a213cc3b689171222244c06380f10a96246c88185a30b364dd429249118af250822a5c90f018e030448d89110ada152c1bc48798066101c095812910f206bc815840d23c2177c9fb87f30c9a38fc4998949122a00f44894949841e1db2499c03b007224ca43cc1c300c121ae28a93a0806704a4095886b1f564aac8ef803300c2174c2da81c302820514a418879129235fca4283f09aff01842e983f728fa00ac1c6860d041a246400c81a290f30184094812b10d64aac8ef85d30386520c0a28141121e21e41fb86330c6e0834a2383170c86095c17781ae90f30184094812b10d64aac8ef85d30386051411785b507e221a43d190a090d704ac094806108be00cc8ef8fab07f621ac43c81c31afe3c9c1de91e5199a04a4095845f0066477c7d583fb10d635fc79383b323c20ef48f285d9075a018443c81c3074e10bc20285511c2319743184d7f825204ac22f803323be3eac1fd886b10f201840e18141032e47941d891e10b6a0eb42ef9439075245442468e1128f2478a43cc129025601842e891e690d716d46bf4033825604a403085b510be21e41d683f707e221ac43492970f161e3c1cd91e1025204ac1e58f27075a01842e98fab291206c4a438032a917177c3265489825604a47d58f2700c205040af8011290f012481552ab8b6a0fec9558382a90b117c43487a3045e04ac09490a1a1424b348a85483828a0b040a05481832a050aa3fc3bd06fd51f603083f7038618caa3dc4f109ad51e633591e6a33304a409593d1233251d403081c1080e0d9c1ad8145205645447d58315081a42848f080d127ee1fcc3b689110072248c2bc8110a8ef0124008546f830a51baa3ac5cd00c151ce91283b3243551c62a68378a8df05041898142a8cb133404c519980c217340e08145062e18c403081c1025604a41858315035e4f4485086431f5624a406891508f1b1e3442747ad904a4eda030c7ad024e04ac030812927664662a31c2c70125517e2f3815ca8ab027c009541f8a2a517a948c501283d256e2b7857508b91ac61d8838080c3515409581270252466480d806123561ac494890f505220a0414a91b303c2178404a9141081a51948d6895b236a146ca31865112c615c43a954638bc20784a31859b0ade15ec4a7864b0f62246c01b893ea8c707843a99462a8cb16d424d8e1092b704ac093901b2356243c094919903c217840ac840d28aa4e9ca1285210a3e0de44ad94630e2606bc10281c504ad256e49d864d129a110401b8918926324c4060895aa5231ac4030929128c951b622c942308b951ae0ec820d02b1519609581272356406c2068127025646aca2a893d094a46cc24e91ad0ce204a48cc893b08b211742a2856f03c214a43a49462a523049c095901b01e24502358c12702561ac48a0483b824e04a400282b3107605e2358c12b024e406c03091ab091a51941cf885526121ac40e58045252203c487a46b1824e04ac03091ab091a51941cf885711aa1ac4094919928d615d4a31546b8256049c0949467233151a60c78158a8cf178432846b1891a096c093812b0e7a1b1c35891b2a8cb049c09580612356103480d5291891a049c09580612356096c0949199052a46cc3d69291080e15d41cf885711aa1ac439e94638bc2192c9e3c433082d4a460958127025246642f086510e7a1ac446b8859252122ee22087b1841e018a3d6c127025604a40f0919880c304ac093901b00c212340958127025246642f3825b0f5a101c9ea83ad03c219343288159278e194c39e86c702be46bc8d985f70d62235445d47ad824e04ac8a0848d025246642f3825b0b6a38448d684c3098243d48d980f101121eb43d8930910da235c02283f5139a1ac40e58507236a1cf40ac86750576)) (q (ReplayFast.packedGroup 6 0x319454882fd0e4631e659788f298cb047c091812113ae1a143438a8714fa2d9e0368df69627047c0908b1301822d9a62ccb3d16d12ede00282b300ba035c6504b698b5a0dbc32e86ec967b199c9854a6b8b3e0d843a986b929c1271e28589c719e51efe285811f02421efa527c3270e8527462d6836f06d2169c035806904a6121463c49cf81822b4a4e3c11f02422da24e2c50b023e04846558b3d01862b6a285c50b29b638c2314c62925ad27062f285be9343170432e94972a521c1431747e18e92537a3d0c48d01291d967158e210def17549a4451183860962285c5110a16385a288ce370a22072c0d781b10386187470a890f0bc21f840ac45118b3e0d84a9587531b0a38dc1b781250b620dcc09181e12a521784a3381af0c96105c0e186250c4e05645db8d17034a0fec0758e208a1736ac2cf83612a561d4c6c28e370b621bdc288850b0bbe388c20b840d139d14462de81471b0a167c1b781250b620dcc0e581af0386525c2ef8e15033a530c7158e23082e059c6a8840d00922682285c50b0a2216f469f85ad0b3e0dbc09281150b62048ca4b85df0dda388c20b840d0eca1bec62c8ce5149e270431e84ef11d2338a3b2c125022a048c63289d114d6349c31e84ef11d2349237bce370c3a54ac2cf83610ea60dbc1b483730eca145471387a11a1638d40a38e370b3e0d843a9836f06d2169c33586790e76386c14c826925161fbc95b89c70df61bdc66747a1828e36141b7812506e6048c0e581af038654a4325819d0c4a1e84a5689c48ecb38dc30e952b0b3e0d843a9890f0eca072c70086508ecb38dc30e8d852a56167c1b087530eca38540e185cd028a05040af814b0fe221c41fa83f3080e0fdc1fd86490c6e511c71047659c6e1874a95859f06c21d4c69084070c9219743b24d219c6e187448792949a1750e4a4b8e150ecb1d947154c3f881a4a524e7c1250242273c6918ce1160a1bd401380291a4230fc3168d0a98c7049408f8b61139e00dc631552b8bba538471855298cba175432555278bba5382a5dc67109821172a56c0491aa14e260fd865691d307ec21688e8995b13bc9c449d5845a16fc22e828b2965271e71a93fd04220dbc08f812106c2048c70b829904d2290459e8cad042a2b6ca56855f06660c0429b94ba938b271437b86f3138d27164e286fb13a9359612484849a3f001c60c4d179aca345c37d8d1ea9730acca5c4d659aca1bcc37a8cdcaa4b170c3718610aa4707840ac545d8b861b8c3094b6da8ba0fca0a9c1530dee1bd45b6415382a62d3aa90c121023e048c4eb84e309de2a24a8c8a8eaa131ef49bd950896af15ac5ab40fb81f610b40fd884106b2035406c8103274a03a407880ac81f707ec07d4b1783f613bc15b83092a4203ee07d80f901ea0d6408193a5162d54861848543085a07ec27782b71082165407b80f326f603a40688362aa3f047c5a7812106660cac080950f195554769d2810309da542aa8dc5ad023e0acc1578b2716761a34421550d8b5a0dbc08f890d11fe1d0c35086eb0d0a5432a8cc5ad0b3e0dbc1b086bb0dda53a6a7486eaaa2f047c0908321064e2d0ca8ad50f0201541e15981f7000a0d64a5c81032a0d544e08f80c1024a267417d85ad06de1d5437694f716d617a439388fb2a2339fc4aa550f8b5a167c1b783610d7a1bb4a7493c8aa1b1c9c5b5550b800e10aca84c0b12a0f034402e54b9800a07dca5c80b0aa0b1a345855503824a048c00f5501904209d2a7fc11f0242031c06286f7152153f6092811f133207ec5a854fb823e04845a980c315e52bd608f812115e953e6092811f133210b42108b510c7e2d224f0c11f0242048c4f080c313e52c5e07480d101592c5609281150242048c5778b17162a26444f58b1305a60b643ac82b703f610b465088cf0cad2da658a80c116d153de060854316d527d608f8121024627d406089ea8ebf1d6c15b84ef0ebe1b7a9b6c07b05524db408454f5823e048437d86f50f7d2d5608f81210de62bd657a8b548d170a3433982290ce60a343a485e10d9a0b14a7b94f50d1616faa7bc5e102b553d62f0828d0ce61d24366930709ea1bbc30285bea9e719cc11654f185720a7aa77d4e510b60e6a3b9c773089553b61f2843d086e18d2a75c2e504552466a718918a7f7046408b93faa5331f040654e6387624a626b5c4fd017d35567318d6b02ce3552731c16502ee398aa74ce9b0ea5539e26f85610b2911fe162868d0ddd11f623e847f06f153960948000a9c70ea421883aa810703c404154e18cce33faa6fc66f0e395376a4e85192661536e334872b0e3553661e583a8a9af0f1c1c754d586fe0fa41cd54d388d2112a475c44b11d61c02a68c5d72691533e334872b0b921c5c32285bea99b17641e485c50c29532e166859c8fbf0dbc08f83610246024c3ef8094a9931d249bb539184924e42a63c2cd043153162f081e10c992f9e24f8be6a9870494091801ca983116434486caa97f388c1d98d50993f047c0918c9ea97b177433885bea977037c082939b0f9152e63db93b6a96f393407154b58ad60ccc08354b38b5a167c2f285e709ad52c60d88138a95f19b41144815902a2a4aa56c069042921360358069109952ae1de83b11ac552a633b82e70e2d529e15e815aa94b10d49d054a385820ae40ad54a18b760c4c18b8636a93f) (q (ReplayFast.packedGroup 6 0x1bc42cf8361023e048428587bf00ae2bbc37a81010ea617742d6836f01f6538458a86ef0d66525a1bbc12100ae2bbc17e875905b2047c5458325024627ac28585ad06de045439388f311fa23fc4808ca105520adc1578ae3138e2b4ca8781010ad61d0c45286a109d2541437542d98242015c577811f15160c9409189eb024a264428585ad022a16442c48427085a10845958b13160a189c31187bf156e03ec39388ff19420acc15482b7154a2b8c4e3860b0c7624e207dc50b023e048437a80d78c7e040202bc50b121e049408f80d713ea03044ce837708fe03ec1a582d90646545c4e384ef081e1efca7b86db11f223ec47f87b70f06150c0589509015e0344210876f00ad150e28580d70182047c092899d13ea0ddc23f80fb06960b6420794f70f7e1b6c47e951d16b223ec73f832316660c845a18003000a2c9ca4a85e90c1a2554589440f8a16035c4fa80c106ee11fc07d9517138e13bc08f8121064e04041918b3306422d0c092899d05f604543208b13085a150c58d862d16be00a42a08795119a040c4528059081e191c5b04795824a047c4ce86c1885a4e222a1c42d004e06e440093430206231402e8659000600142f49495164d11fe092811f0a16035c060899d0eba1d645898b6b0c462d7c0148d3c86ef049408f850b01ae03044ce81ed03f62ccc5898641024a047c28580d7018226740fd8b13024207cc58d862716be00a431287bf0e32054c6d140fb823e142c06b80c105f627d408a812106d2169c07d85830b0e138c27484ef09da2d945b189c716b25464a8d81011942543437894f50d0a1cea07dc11f0a16035c06089f5024203ec15482b7055e2d0c4e38b3b2a1e04040eb87bf29ee53d436d88fd11e624041bb856316ca1b045b4951316250dde092811f0a16035c060899d022a2294216874316261a845b441d78b5a0da42d387550d0e537c39d40fb824a047c28580d70182267417d89f50b5a045409085b10ef632849a983590ffe21dc73f88ff25fe4e94a8e8b5901f6541c0eb8377108253dc2a080d50a7a2cac0588b630c46000c1c28b1307ca17a43bf43778a16035c060811f024a267417d85810cae2c4c1bb87bf0e4e054c31f86410f2a2d821bbc125023e142c06b80c1133a0bec4fa81210c4a188c58d8b5f004e06ec1bb884d07fd075e08a80d705f64d4c07d877b1cfe1e0c092811f0a1603044ce812100b2009c0148b1b1656189c9c48b1281f7049408f850b01ae03044ce82fb0242109c2168b2b1626189c58d80271cd1035e285836f024a047c08a812106c2048c5a78a551386035c5db8c59138e1d6c277847f0b92536c6718101066615ac07d8cf10a863384321863b18b653842df81ed006e19b43bd936d101627140eb81470531150e08a850b023e2d3c09289c30246295462c89c70eb613bc5db80d7024211fc2e494db19c6040419980fb19e215ac2108039162e07cc60f86250f7e150c45288fd0e512c5e3bd88410f06036402c447f8246295462c89c709de1d6c5db80d7024a270c08f8b4f0a16045409083690b4e11fc6788b1703f610b407d8cf5066603dc079832f06561cec08093ad18b627143828003000a001c5d98cd30bfa525266ec5d70a2319bc990447f824a270c23f8511183e009c6ce447f8246295462c89c709de1d6c06b81251386047c5a7850b022a04840f981ed183e316c23f86270c821efc66e81010a861ca4213856b286d31665db80d7024a270c0918a550a1616b41b781152a3e31646a086ef0bd21dfc67888a70c122ecc01280051ae13166285951f176e035c09289c30246295408f8b4f022a04842e494db19c604043ab8c5919e207ec07d8ca10b0e13a447f8ce90e521a1467a4c598b9231625dbc0d7024a270c0918a55023e2d3c285811502420d5415482b7055e27144e38c7d2a1e04042b58bb70d0e1a343df8ce90a8613a40358729117223f40138029114a307c595842d0c4e33c25dbc12314aa0adc4e382a9138a16b475f451188fe1efc09289c3023e2d3c5db8cf10c4e337421380290a221e0c02c80370072316c3218ce08a2304944e1847f0f7e2edc678862719ba00a40918a5506de0da43e793bd0a2231f25dbc5430eb2035c09289c30246295408f8b4f0a1616b41b7811502422c5c21689c70dde547c2f48955119a233c73f810319422edc1548bb3138a210ca878cd3020213b42b5889e88ff035c09289c302462954312862d19e23374014854108fe1f3c0718d0b00d231f2685c36f06d2144223fc125138610b40fd81339cfe195a06bc50b069e0d4418280d70602034c1848c1f18fa33d43128cf1026604944e1842d024629542d6805d275e040c27484ef119a33a44e386590bd211fa099cc1f18fa04944e1812314aa243c1b78373000600140038bb319a61ddc09d87e7034a04cc2fe86811c9d33ce3948427286d1dfe0fd842d0efd3396090812513222bbc28581f303f62ad43128b128cff048c09089eb0cda19fc3408b0b15a601b46ed4ce38b3e0d8459e8752999f188c5aa4c79885a239e473895494d7047c28594db18ca1c8406189e10d0a2d2c0358c788e43142c63289e129b6047c0908a6b02021c84342868715da2b1c0368c798a3637da390c11f024229fc199855f15ea2d5429a8c790e413196a6d850b023e048406280c714d6040437d855d064e) (ReplayFast.packedGroup 6 0x4ec216842b15e21824573413b824a04844c58a9b000a07dc09d805a81530494090898b153600140fb82b3023e29fc1b785ad0dde17a408a836901e203dc32e8af10eba25543bf88cd119e4e943fd80a902fe04b411c8259158d054626683a882770494090898b153600140fb811f14fe157c1b785ad0dde17a408a85a702461e6c081937b10c2233432c8af10c1200945738d3b09da0f0c2ca837b0a62122c57640f586de16b402787210dde17a407a86a10a16047c09080c7027629dc0a8865d1519054608f81230242142c02780c713ae04944c1800503ee0acc48781150eba10b44aa88c3119a233c48081030ff601740bf92f725661e943c881512a42040410fc6fb149d05469d282b3114a02c42998531259a04bc01a40578a16013c07d836f0b5a1c8437785e900ae210c0a8890f024a047c08a812113c2262c53f8af115ce157c3ae842d12aa13b400388cd106a22941e185330a624baa0a8c36f0b5a013c39086ef0bd2142c4878125023e04540908123018e260c4eb8a8d15021d74216895509da001c4668e7f106a0f0c000884f0276227c29993cc8277013c285811f024215742ac81012a322a2207dc11f024253ec0638a8e81eb013c2d6836f0e421baa02bc04f0b5a0dbc090805715e61c844534057809e142c2d6836f023e04840638a8f18ca229a027c50b0b5a0dbc092812100ae2bbc4c8813b03e607dc0fd8ab5154a2c4c310804f138e229c3058b3d0dd9013e02b813b0a1604845778125132207ec589804f19ca1efc0f98ab50c4e2c0429f84270c4207dc55281ed15860d4c1ab811f1516048c4f5836f022a0d8427780fb015e01e403d807d01ea2b8c58788a502a2225c47e829f06062b4c10f86c90b7d03ee02b813b19ca1efc0908125132207cc55a850b15de07ec5898627160214fc213835106ae047c54581150f6a1edc098889d0e4e15a407d8b0483af03c407c939f015d013e0908125132201440278d788277047c09080571516048c4f5812513222bbc285836f06d20dcc1bb82d901e200dc01c8ac3160a191c207834f05f20b3c17b8ab515a6075c4e384ef08fe02bc0018005000e2a9457c813b034a096433f85fc88ff048402b82d9023e2a2c0928991006e2b0c01c8b050c8e2bbc28581010a8603e41928b2f0f65103e08f81210a16015c1bb82d9151604944c88037158600e4582864702021d5c2a180f901e22bbc192812313d616b41b7811508fe14ec4e3840f106e4edc48087b70e8602bc35084e90dd61a14585453b89de0adc9dc447f8a86048402b811f151604944c882d9006e2b0c28580f906ee2bbc192812313d60dbc08a8373000600140038aa515f211fc4e3875b056e20dc480853b0e8a040438286450bfa50e40d245438242015c08f850b06ee2bbc48783690b4e150a16cc3770242015c577850b023e243c1b485a705b2150e378873b0b92338c08086f90ef10b66090805715de048c4f581251322243c16c8005154a1ddc3f3854305f20bdc55a813515a604ec6d745438246048402b89eb06ee04944c882d9000a2a940038af908fe271c15b875b15de047c5458003064a16b41b781150b620dcc1ac88370fba240429d85430e0a17f41f181a3034a179ca1c45438242015c577811f15160c9409189eb0a160dbc08a83610202537c38e856b0cee04249b6807905362b8a29dc12100ae2bbc08f8a8b064a142c1b485a70e76172467181010ad61d1223fc1230242015c4f585ad1086536c343868515a62d9c58542d986ee0b64090805715de047c5458325024a26442d6836f022a016c081847f0a76271c375840f0eaa536c5698d4305ee0d6229dc121024a015c4c882d900b6040c1bb8aef023e2a2c192812313d616b42cf836f022a0d843ad82b7275a0d6403c807b00fa0be417b8ae3161e2ad4569829b053e134c315821f13a911fe090812500ae264416c805b0f2e24040818aef023e2a2c192812313d6142c350847f138e4eb403d807d01ea2b8c58787430d8e040223fc3770242015c577811f15160c9408a840f0a760d6417c82f7156a2b4c31581d70d6611fa29dc12100ae2bbc285811f0eba1d5c6a18b1302021c1430f847f8d7216fa207c1230242015c4f582a9055e2b8c569950f03ad0dde16c812100ae142c08f812513221efc1bb853f0a762cac585840f08fe1c642a187950b22016a3cac123024227ac0928991121e001c57c87690e470e1474f4591881e048402b8aef0f7e0bf43cc81310e45150e02b8121023e2a2c092899100722c1401b8ac30a1611fc080840f05b22bbc3218b57285a2c4a23fc121023e015c5458125132211fc5828543006e191c561454380ae048423f8b050f7e0ddc29d8b0b023e142c29f8b2b0b022bbc17e875905b22a2c192812313d604944c8811526da2b8ca8789c7056e1dec1ac87830fba016c0848003000e01f457c8b0f0742341a23fc12100ae1efc1bb853b1616047c285853f1656160457782fd0eb20b645458325024627ac0928991022a00e49b68ae32a1e271c15b877b0f06016c0038cf915f1103e3df811f0242015c545812513222bbc285859f06c21bc437a80fb02022c143a980390bba53846e243778242015c57787bf05fa1d6416c811f15160c9409189eb024a2644285811506ee1bd408080fb160a00e42b4936d195a2b8ca8789c681f7))))) (q (q (q (ReplayFast.packedGroup 6 0x243c08a8b4501ae109c452851b0a2e0f9c1f588e31d7a2d2436e866b01fa16fc1d18eaa81af013c28580550186047c5a2812101521724a6d8ce30202157409289990a6e015c4f082b709de1d6c2d685b1168e035c099837b01f6189c3118b1b15ea0c14013877d273217a403483df166e177c24b85bf0d062d2a07dc11f024a266408a8b5129fa10b407d4133823e142c05494db009e0154061853700ae278415b84ef02662d2c1c2851b1d3d04ce03580f5816211c4079c88b0f69035e08f8b47168a04944cc84ef0eb6243c2d685b10006001459087770ed204ec07983e511b60e144458b4b00d611c202ac0a929b6142c02789e1121e0494090898b01ae001c57380550a6614c42878ae90ed21c8c5764055809e142c08f812114fe243c092898b13c2035c3bb8007000a02a42e494db19c60404199855f00ae0adc277875b022a015407988e311ca22946508427085a2ba457886270c462ada079c8bd056e13bc3ad81150dc223a42fb4055824204944c5850b009e278406b800715ce001454d811f14fe02a42e494db19c60404199855f00ae13bc3ad811503f607cc0f6805515e22aac55e883d114a1834312882111fa2bd418180f281af047c090850b01521724a6d8ce30202013c53f855f024a262c02b89e1056e13bc3ad811501ae03d4578813306a207cc55586270c4a2ba46798af48267048408a89e1024a262c08f8a7f0abe03d4578833303ae109c16c8ccf15d103d60fd842d03ad035e285850d009d02a60928121009e142c05480c3131627841b485a701ea14d429985310a122bd4576873b01ae00140bf8a9a81af142c02780f50152030c090853315d214c457681251316035c578842d03f6015c4f082b709de0d2c07880af02661ee20bfc12115d204944c5890f000e05fc57387690bfa0e1433a8e8c86970494090898b085a07ec2d685a700b6040c46689550bd6122c1c28ae682ff0494090898b0b5a16c40018007263a2b9a07ac1250242013c28580a90186262c06b8af10abe015c4f084ef0eb603d2079c04f0a16015c4f082b7121e0dbc1b98003034652543bb8147138a205c03d821904e1035e0928121009e142c05480c31316157c02b89e1056e13bc3ad811f022a0d3c06b8a9b01e6165444f88a526f621dc47e8371155607cc1a58ae90c4605fc57a8ab70de62104080832f0c822af21b8c34f02420dbc1b4862515ea0c0c9c18ac686970494090898b0b5a16c40f9802b00ba0ffc001800706f62b9c30683e482ff0d3c09086270c462adc3938af481e7013c28580a901860484092898b00ae278415b875b023e109c2108ae915d6189c555863f03e60404199817f05b1035e285804f01860d3c09281211316157c02b89e1056e13bc3ad811f022a0d2c213842115d22bac3118af501e61bcc06b40f381860484092898b022a27842af834f0696109c574862315ea189c55b800503ee0b6439380f311f21edc057434f824214d42998af50c462ba21a5c00503ee075e0eb859526f6016a16cc1250242262c08a8589084e2ba43138623156e2bd465088ff0e4d02a608f81251332142c09080a929fa07cc0f68b1b1662189c5a384270c820b62054c04f023e048453f8537024a266402b850b13c20adc3ad8115015204040bf82d9084e10b42108b4716a22d2431386230c862c6c57a8b31060a1c9c198941685b3142c027811f024204040bf855d14fe14dc02b89e109de1d6c2d6859f06de04541b485a706c2048c45288fd0db62bd439d94df0e3a19dc33a89d106c601e414d84d306e105fe1b485a70de21cec5aa413b823e04944cc81150bd2183409d4153800e10ac07dd5090b2902a6027811f024229fc29b81251332015c28589e1056e13bc3ad8115015203ec2f4865d027731e45a840fb823e048453f8125133216b408a85b101ea2d4431f94f90c822d2441e8595166221ec9bd87bd2a1200ec208950b00060e4c1f18b4481eb045447440a98a16144c0274057809e142c2d6836f024a047c08a81210246015c0618537018a26644f98b5301ea03ec42186ef114e2d142f480a916a253f4276875d12aa2334a8e88a505521574a8a89c481f7013c28580570186047c0628b530a6e04842e494db19c629ac0808af50aba2d54184872911e6240407d834d0e8903ee02b850b009e0314061811f16a629ac57a83090a6e1ca447d8e7f11e6240409085c929b6338c0808b550aba03d409289990b5a0dbc07d834b0e861a8437685e90c1602a432c8b5081f7015c285804f018a030c08f8b5314d62bd418485370e5223fc47e81210b92536c67181010eae03d408a8ca101f60cb44e240fb823e048c4f98125133216b41b7951d168a183c37686bf127103d6027850b00ae030c08f80c516a6048c4f98125133214dc0908b21000a03d42e494db19c629ac0808af516aa0c2439488f90f6e1f545a5868d166e01a46fb40f58a16013c02b80c50246047c06189f3024a266400281f716a616b41b781210dd61bbc2eb80a901ea0174013802916362d1c316932115ea1acc35b86b50cde054c1b880971c2503d608f812513320dbc2d686ef015217a409189f3000a07dc2d3879b02061edc43088cd0faa19645a58b510c122d142768cca815310b42158b510c122d1202bc04f0a1616b41b78125024203ec39086ef00ae03d44f0898b0152) (ReplayFast.packedGroup 6 0x43ba5a2c5c921552d0e11a8f829677096c47e4b398eea010259bc0cf0f8a205a59ac81704312ccea178b2a966312940444b2b846a04da593c2671643059458bd42f026d2c560af8e0a96271b5c2fc4b0582ce04da57cc5c90b82494a578c16715e12bd60ae82bb02b1010e023804295e71d243254af184ce0532577c22f026d2bae1d88f2095d305640ae82bb03492b8e11a85ae91e320644784ac782ee4e5244bc49d112d2ade1fb8ab695870ecc1cd4abd909221b41f747738a2e1dca1bbc37700411ea63d4838287ff05dc04f83bd07fe1e340094ab7875a0e2a555c4692199111e28b80011112111a54dc49d073902de05b80bb0a020082548c4f109052a3e2b79422951b1234a2d4a8b870211241d6848d0a852a2626183a8950f059c0b28ee28f2b045c3ca4a8184aa09641788a7f857214aa53dc33504ad29de0ae92df02b129ae19a8a6a94ab16ec2dc8a54939f29dc4e78a7d018a2cea4e7c0c7139d29de5638c7d01862cda535c33728bd293e3878a4e94ab12bca448458949f0c4439d49f58502518c0ad49f38b7207940ae83410ca127862cb85990915275e2d185a9091527563a4871493a306340ad49c78b7616e4324861f0e2927164278380938731cc59a807d145d26662b9810c931716ec2dc86490c3e1c5a326c5b90cc2077432647518b8216ec2dc85990ea21b5449c86ca91ff23fc59c807b1475247615e80ba91ff020403f89f091e71164479845c91fb07840ae48fb8826197ca4548f99fe208d482148f38a8a122a3f2c137072f0e5c3f248e98fce205c472c13702be504494448d3851a08a2467d0270c0b078409944b98b7616e414a87490c52056c36684b90c0a0b2437748c5824e1de2460c2cd0a1522e624d8d38914f0f4425b83a8912f00044448902911713ec373479b8f36417a442c3b1070209449f5487b85e2142a426c2f10455210e2a2837890770f541d444898a2e1dc2243c4890b42121a401c8590fd253521cfd3ff073d0fae1f587728ff7145430e88b08f7f149c02747bb911252323cdc4691fe11e5e08d8cac8f2b1d5c5a645af825616ba3bfc75711a51df608e94b88ebf04ac4424727823a20ea391c4fd1cad1c862ec8c5c8e27157446046f98b9a103a0ebc1f303ad1bce08d875e8dbb1074a7346db82560002363c1270eed1afe27687ba86c71d6c1b14309861222e21a6c5d506990d2621783488d7319ac9d5468d855e39b207ec68701f9015627780548d07175ca92467f8bae51720d0c67908b9067e0d0836d033d18fe15e8e668c5b15b4757462b8b8e2472314c66f260d184e337935e8c1f19b4766460d83c2519a303c5e1262d17f62ec93de879b177c1e645918592229a2afc5d929350d1e1a394928a87179c1d4453f859638ca29dc4f51d7514d616586068a5b0cec389452b8cf208b2287c5d30719142e33c822a8a130ec495d85f888ff4fac24d92ee881f070c0a243ff877a0e021bbc2c701750dc621a8062869f179c2df434d8cba184a1a5d4a304510d262d185a908620e341c585cf09090c0e29685970a550b662f0817f83ba057209dc4a5073904ce2f2829502b9040627585eb0dbd03f618b82c501f71cec2d086ee81af152439d40a986221c3439d405783de196202ac2b70dbd013e08f81210a16035c080804f00aa02a4289805681530da42d386f129fe1cec2e48ce280af047c090850b01ae040402b804f00aa031409180c713ae13bc09289830eb6045407d8349064629ec07e80a915221c9c47e88a5085a190454640a980ae1d6c285804f00aa0314063811f024604844eb84ef01f60d2406b8101064629ec07e813b10060d340928983022a02a444f8e7f02fe2a0c0eb81331635075e01581b882ff02a408f812102fd03f608f812106d2169c29a85330a622a445418a870c8a18a4347873a81f7047c090850b00ae013c02a80c50246031c4eb84ef024a260c3ad80fb119e03f458d82f903e604ec2c485350a662a44541817f8c46195c546413b91fe047c08a81210b2a1c9c0548a9081fb0484092811f1306045407e8595084e10b45418627151903f608f8121027503ee02b850b009e0154062811f0246048406389d7056e04944c1875b022a03f458d80fb027714d42998a910c5a2a0a07dc50b0242047c0278055018e045402b875b018a04944c1812313ae0adc07e8b1b09de03ec54881338c4a23a454640fd85f207cc65040fb80ae142c0278055018a047c0918121018e275c15b84ef024a260c3ad811505fa1c9c65088fd03f607cc4528a8d1636109c3138a8281af015c285804f00aa031408f81230242031c4eb82b709de04944c1875b022a1bec2ae832701ae2a4429a82fd0e4e23f447f88a51942109c21681f315062a343138b1a81af0154193804f0aba1bec02b850b018a047c0918121018e275c15b812513061d6c08a80d70a662a0c311862d151a2c6c0fd82f92671035e285804f00aa031406380a9064e157437d8057023e048c09089d709de1d6c08a932881530484092811f1306109c2168a830c462a3202ac0570eb6013c2858125023e045409089e109de0adc05485c929b6015406185371332338c080855d01ae001c215815301f622941a881f311fa1ca458d862515e9035e027811f0242142c05485c929b601540618ce30202157409289990a6e015c4f084ef0eb6)) (q (ReplayFast.packedGroup 6 0x6c43258627103e03c424c8b5f07f63f8240fc7730106179c47894b92052127c09a8df31205206e67487168ee7020c3b985e7264a333c16681e10e9206bc310864a8ee7020c2f388f129c21b6c63e90e28ea319a40b7c5c9069d020e66782db010605bc24c86e3a42a4844167c5df1d5908fe690930c82df333c16d82cd0dc604ac24c87730ed611a494790dd21ca438457894cf12764272041cccf05b60b342f180830db622243a895272425020e66782cf05aa1b8c095826710221dcc3b5846908c21eac9478aab15e23b0472793bf02de05ac11f881b103e20149d281d50162020a555c12b000222242f18ccf05b60b3455587518cde1d442df4aaba9c249fa3a8c66f08861d2438e87170a0e15242268525091a1d421ddc3bb1556333c16d849924de17849358ead8cd233fa555c3bb0dc604ac55584990ed647fc9478af11d7647242e893aa9557126493343bba9864a9c1dd8ccf059a2aac33785e529bd2aae2f294e124d90eeea6183bb199e0b34555866f0e9251d21ddc6e3254e04ac28b93fb275a480475683bb07f63f3aa61d4c30bca333c16682db20b619bca6fc1e10e9206bc32586250e2d530e2ee8aab2986537c697901e9c9f04ac72754df999e0b6c82d54c3a986537a667c517199d537e3719054a98740bc0b38ec0a75b47ec9d69268a8ef0ef40bb9476a9371f440714be785b62f9aa08c49923b11b8e371931d8256225a371c4990dc64c742ed94112936170c9ae94b90db64a9c63e90e4a97323c483752a782564a9aa4dc6e3263a50442ed86db18fa4382a0dc5db031e056aa08c499263a176c371807924d6170c28b935d025649bc16d941aa63b4c74371949b282152b63d588810899526e24c85c30bb24d74095949b242a146416d84b5206d526e2e185d926ba04ac40a82db0ee611a487254958396101c6ad544790323afaa08c499263a170c37193aba3fe4eac22f8811102a08bc16d944724dd4eae0959410a63b1b8c24c929d82561dcc23490e09d7712649354d718b8e16fa371ccdd0dc52aae0958aab0ee51b8e6b886e30bae23c475d85c313813aee94e931c91e304ac9d546e38a2e23c42e18667263a117c2348ebb0dc608bc40890ae91e34c74478929d88d2438a478c51711e11b8e30e85c305b61b8a6b8c5171a6249b4478c2db199d20460958d708e3f4a24408881703621fa494e46e38cce3aec371822f0e3e08644788700a91b1cac31b546f8cba1842a33c5d52629518e0c78614a8bb070c3958630a89b027404b53b9a52e4a3c1cd93b90295511e334939ea8871274a1bc12b253e0fb43af46ff8eae1d6437f542f89361122a16c5170ebd50ae9cd8108a6974d2c98046e38cce1b8c34a541ba25612d482c49c18cce27025f3c26b17cd505ea7289c49677178459d42978cba0a5aa08c77323014ffe0948127227d4f8e1058064a7bf1cf4a9453dd8a2e222443993e307e94f3632e8614a77b117c96653b982be506a10bc22f02be085a9d7c2bb05314eb616d8814a7571874700529da89a18da24cc49f04d604ac97b875f0f5e4adc04480c727f90eee0958ec1102a4bac3b4875f02d605bc16a82cf0776126494e539f8e561a7262fc0f118bd4e260e58d5a810f027c0434e018b6e221c700535f8a4a013a700c9030a2e380259ad35f16694e0e11a9289103231f27d2c3fb1f494db630e91d2a6bf04ac3bb533181e2033a98ec12b0ee520560958814999f04ac95992f70ebe1f0495b8cce898f178c2635317845e2c4c34d530f8e3e18da700c48d1c020eaa983c3ad1c3d1efe1b085a706d20bcc3df52fb84a6103a977c61d215d0e5e1cb8b2aa5bf130426691349d9b03c476692f6a54f146416d84b581e212d497b52a58f7a243294ec46508c22102766c7af01110616a2981849d7f0b6c5494ebb8dc61a6a757c4071ca101d604f822f00e931f62348c7c8b4b1b8c36541fd8a360fca0c2d46f285606142d2815b028607f419e94a304ad3aae2ef80ec9d1b09340a24e6d8d3a1a54734c2c51d6d399e09487789caf0eb4a214e4f84ce4a9a719c5bb0b72133436849d1850227423dcc8770f71382e1668a929ae3099c97d4d478616094a6a1c26f2175205613388149a830ef43b44d3f875a053a431c863078134ee2e48fd28f530fec3d44d27813e01d2692c5c92085348e1de94549a43172481a4d178b9217048324d0b82ee2caa683c4c10c5133d622f84c108a933ce2e485c124c933c63f488711a8e0dfa4c5c98b0e2e15bc674c5490a492cde59b8a9299cb4c3ca6944c7898e10541d54ce38b9245fa670c27b04ad334e09481272339333e0678081152512d63e180ce87a712d41e983a899974cc42254c7d9112213c63e4cad8fd2221c63ed3dd07012ece2e58bb298f311a45ac4c73857e1bba632c16725492ed62068bb511ed31762e591b898b7123447b4c5990ee227a5dbc5c923e52ece2e4917496d70fb42264af98b962be25b4c49d12052666206876e868f266498883470e392d9e08c811b00e12d8e446846e96c317242e0927096b317242e090da95374a7454d4b578db6103443983f08f531ea49664b558b9a172c8a14b538b92172c8de4b3181e22cc25a8c5c90b823f5a4dbc407136d2d3e57881670fd64afc5954b4d969a49342e29270969b170c2e7924a969700743b68022969311a47c14b478b92) (q (ReplayFast.packedGroup 6 0xcb4354817b260620ac4864179816e05e4488896482f3049c094817912564ffc7ce81d181a242420dbc103016e00cc0859421051e15f4a734179816e00cc0938129062a53ac3399421126646942cc94df12e1042608180b7008e00cc487812702524ffc07880f721e6042413e825705ca2564060892b062a0c6418e92dd045625bc8d385bb0dea25c43208630821300cc9ff8127025238f471c810301d202dc023890f12a6042417282f1034e095c4a582a3040e208441b82ff060e0c144a8896f1256090c2aa873a8213254c09381291c7a38e4019890f02562564112932b0182469c49582d3062a095c15187ad04e1040e05b8033024e04a41ad82eb06860cf40ef834512b224fc9ff8971018224ac995894d2556469a074c0e9123607cc4a581a9016d03a605b80e912d607d40d4894a816f253c05b81ef03da25ac074891a816f253c08180470066243c0938129016e246c084893f006e074440487f7104a06dc17282eb04ae0a8c103895305760af44a38921000a05e2103c2a3006604ac094827104e6020403d86a112ca2484165896d0d4a25c42bb94b8836f253c0948103016e246c084893f006e0744403882f100a0474023890f0256256402c892b03ce25344b7875905fa20dc15181b704ad079e18c81ae836f04ac4a78103021224fc09480b7123600dc0e88807105e256402c892b10122094402811d06b6079c4a981b712b225344b7875905fa20dc15582a912da14d449041e7929e040c05b891b021224fc01b8033024e04a4143893b203104264a78103016e246c08e8047021204a40e9893312e21d5c4ac8033121e04ac4048807100a2094417817b03ce0cfc085811104ae022c147859905ea248441b82df056e0abc955896d0eaa25420f3c809104a05ec4058909126625c44a981b7021a4ea42be896512c61aa498141b792a600cc095812900f209c413c822d05560aa4350866d12da248428186ea82f700cc095812906ba0a8c085807904fa2192084c103008e00cc487812b02520b94175931104ae044403c82a304fa15f44a9896304e200ec413880b03a1040e198832f12e224cc49f40b7929e04a405b81d281d3011ca6140bd8066243c33b82f10e3a06bc38d822b045a0c6c15c834104ad02de02388051186018c20c84410cae25aa02cc0c105f60b72023c12903ce0d9c0ed894f008e246c10380b7127e24cc4b8833100b102de4a78129065e01660e9894b024e201c9a1805912560c140db40599296049c9b2855512de0c1c0db404783b6253c1b381e70252011c4a38205041a252c4b58059127e00dc19781d1101a040c0748027005624ac2a9895e808f0d7c084810b06da042405b815f03b6253c0f38127025224fc01b832f03a2203440481030fee011c80c805b02f605e40ac842b0bd20ad42f2895d1a1225b205bc005017a2482023c1db129e04a40f3893f006e0cbc0e8880502be04741b381bd129624546da804712a60a9ca7c8836808f252c0ed894f0252079c49f8037065e0744402810902be047402380331b6a02dc10e895105fe10461568836816f252c0ed894f127e0cbc4ac82f9016d04260af81db129e0d9c0f38033024e04a42088727203206f44a58059127e36d4084472783b6253c01b8059127d10461458154821353e4084405983b6253c1af8033292224cc08889710aae15f42bc841112c6259402c892a821301e408e8129006e0cbc0e887f5101a201449087dd106e0424153856512a6023c4b240b79236251c393892106da02da05ec003001202f44ae54f9860e0c14a7bc96f129a24aa3fac033024e04ac094800505661c9c0bc82ff05f21fd44a8895910420874432c27112a510462cb836726c9016621081e7024e04a401d833103a62034405810310ca242402c84112606009c24d894b037a4082231c46708c62292a73c9630b3204a42bf8e430af225c44b294df206e1034a7354f58ce64c2aa73c7f323fd537e01986a10d461aa44b68953279250a4a6ec5d518f9533e01982f1059a049c09494cf01de52444998e43233e19449ff91a729ba17742ef91a50936334aa67c12702523384a67901899c300cc17582e5121e1784a358ce127a1533e45d8912a987110403154b985d60bc43a94915837a076448a54758cd6116aa38c33d0406095aa37c4ff0dcd5046334869d0d2a13fc16286ec8e9b177c20a874ca7f702fc04953ad8b8251ba9d5c5c10cba4c76319862f0636153c39d4b6f87722dba548c545089e2a42953c173026d3aee2a284f10ada0de26f4cde9071d0fce1fd83f28dfb145430e86fc9be70ae415f86969bd30e4443c845a9a6f15bc1bc4d2182be1f92674c38f071a13c4a384ccf8762535263ec5c326f12d7e2f194e08eff158c3bf472783ee1c9a184c75906110f4e2f183d291a719c4469434d8b820d32453c5d9114d20ee2ec883a82a3178c0a84153823a054a555c16d02d24cda47ec10300b123c6234908481074c740414217828a085c0a0481f839624ea3b9c1e10bc205621ddc1db04ad020e1dd8083103e1dcc66782cd0bce01e410884430ea2078447e8159035e24ec12d815f057606c414d83410c0e183431284150e3214942d084d30a860eb4a088de91a6e0fec7c1481f8106179c4788773042201e447e81e102b20aec14d834102be390c2218303199e0b3428b81af1276) (ReplayFast.packedGroup 6 0x9f615c8a7a84e71984a20420f8e56536c38b85710a8a1492101c8d1251e4a5c24d8269267a4faa0efc1e5052105562ec85be80eb19e497e92f704b61e9403a8228825323fc4e141278a8a15c41bc410983c60eea023c047017b145c28d9250808f45e428a9170806700cc08480470a0e0bc405e812704060424023850700660bc433b871d121e0d141dd412782aa0424023803305e2077c093824125b9049e093812927fe145c8cf41df806604241788a7f10f505561018033021219dc178890f02aa077c0ec825704f608b2101c033021219dc023850705e21c6c18b94ea82ab00cc023850702120bc405ec0bd037e06ba084c1550212083c101815c841f17840aa41098066049c023810903e619e4283845d1cbe0554146828b050e09ec02984f1121e080c30682070aea095c1729487035d081e2f0946b0c95080e0f0815483e707048a78515228d070628d881c82f74a3424e91c882ab0424023812702524ffc28d91a6821300cc0848033121e05ec0aa82e505d6095c96381c10e76079e12486f88383011c28380330252153c1014155806605540e0824503e50556019817b03ce011c28381290e76070c2a781550407014c08141e7806609240e8c66d045505ee0e1803302f60b94122831f040e079a0bdc0470066243c09481550b9a4df40bd820328e2095c175852b020505ee019890f035e0bac12b820d02810556019890f258e095c17581df035d040e08192090a36455a081c5150a2e457a029c67908b5011e019805305d60b94487810304ae011c178830302aa090402c82bb035604f2081c1030066014c17880470a5200cc029810302aa06f402382f10a9205ea0dbc5490a5105ee2e686370a8e14a20aac033008e014c1788103041e0c0c33c82eb0222055409381292032469c9ff82e5059a243c0db852d02f609cc0ed825704fa07441144273a99e193a0bdc129024e469487980f1128a09cc12d829f057e05ea139c033045224d435486a5127a250416284f51d6e537437541b7806619e44878127025216d42ee80e521e603c406787c511de1c0c39e93770ca2080c12b827f036e08a2107c03300a6040c0aa82f1059a083c02340e5898a0392107c407024e04a480c93ff006616d4a1183030a5251242d183f5082e21bc26187c3266243ca0dbc2c50d9905560aa803300a6011c296817983c21784146815c82ab014c0d680530bc23384325412b8b4214a2081c0470ade15c43068053008e15bc2b885730ada040c095859b00660bac172890f02f20eec02980470ade15c42b9856d020604ac01993ff02aa016412d82cd024e04a413e827f057e43cc8d2901902f70dd407889450d4625020bcc1270252193c80c87b1122505560198103008e15b4029821d0ade15c40958127025205e412182c102f605548d1417b835a014a0bcc053008e15bc2b885730ada040c095803305d60b94487825702f2076c093812902aa193c1078913203105e60ff820d02f504ae01986790b320bac172890f02560904124825711e606f42e98179028104ae01986790b320bac172890f00b206ac09582bb04ae05e60ff820d0c9d04ae09f85d10ba623ca081c0470066014c178830281cb0a3c04d4053808e00cc4878179036e09cc16e805303b6078c081812b04ae03949ff828f060e03a42b885990252049c8d28033062a0c5c12382d305fa42443758f9d12621a8c068892e860f011c0bc81b704e60b74094812700a6040c01986f1203216d4183919f0cf251b424684c3176a334a183c6f108860c0a095c033008e05e40db82dd020609f4072410384e6049c094901921e604ac08142fd8ae215b44b389690dea255a081c1e303b600cc487812702524ffc07480e51f3a0ae412b8315020507d629594f10a1504ae078913e80a7011c0bc81b704e6049c09482dd203200cc8d3932b25ba0cf415c8127025200cc8d3890f00a63e749ff86770256076c12b82f5062a0c5c38b90910c8e19040688923124a249c496892901ee07d420f82df0cae39fc41842dd83c205e2169c943126d0a9e24f94ad011109ce0198207006609cc0724289a3e609e68558469240909ce0198241048a243c19e825700a607fc138c5cd0281074613e82c3012506de0bc80470ae650820bcc0470066243c0728179035e03a415c8313037e095a0bdc56f0ae2193a0bcc03301ca0cfc1ad893b0066049c0948d0501ca0a1c144901927fe3e7487980f10207074449140e98a164b7418140e58a5608b433b8302816f0bdc20840598cf208a2023c033020605e40bd817912a6040c07480b7008e00cc487812b025203944ac860f064206dc120825706860d1449f8971022e1d5c1398921055201ec02c827084e71d5c08b895312b20c84019812b025209e44b682ab0d4a09cc02cc823104220bc41b805905fa53da13cc50329e61baa0dbc179036e039608180b7008e00cc48782eb034e095c120813d03060b1c4908047121e00cc1758257020602dc0d38241027a06544a8894b0252017c48d80e51256009c0348f7682f302dc019810302f20914103c1ad035207ce96a822a836f0894019417b85ca09141124179816e0cf408180470066243c12b810984821be2081c0b7024e04a408181e12031040e05b81e1020602dc023890f021224fc0db895302f2095c4889421126625942be897112c6)))) (q (q (ReplayFast.packedGroup 6 0xfe624689aa81f323740a540c7818e36340638db7018e386c07c859f0b62169c2928529193e105c28380c7193e39d42068675292e39ec1fc885507360eb41dc95031ab90fe633a80c7292e327c73a840d0b5a0dbc09281210f8221b41f783fb1cde172c6ed930b01da03443bb8e810dda178443780cb131e2c1c3f88e590d4e00dc94540f9818e01e4092811f0246013c1668e1b138639640498295012a096c7408db7091a2b0464f8e790a2e240c440888311a21f0443692e1019a033c06c80f903c2217420383ef07f200a4357836312fd2b06091811f018e02542468db7125239d24e1c0c7028e386c1b08369009e0bcc166836f023e048c6ed88090a2e39e44e193a6957f36146ca8a9d8a2e26aa54dcda51b76369c6df4a859c4629ee6f080d11b2520ae53d882b1cc929fe395943494f705940b88e4a91bb1ddc3f8403d824a047c090803d11ba29ec5f78027157d29ee01b803b16b527ae96d88fe93ab4a5c45649ab930e11324b6caa713b601b45584809a5c21f0448943df8bc20784a6280ed0c4206ba10dc2352599031e10d80c7193e047c09183df01260a5404a848d04b63aa42cf85b1082e1b6c30688d9272518ae4b88a9287bf031c108836f023e0d8409189c30129086e2d885ad0c56031c64f821b07be540c404879289171ddc97c421b8436122c3d0c59f0b4e14a2245c48b189a031a245c21106de047c1b081230bb6175c3d0421b8c56031c108836f023e0da41b08123009e0bcc9d384c504361e84063867508b616b42d385db271e122a10dc0c70c56327c2d685b107be540c0638c9f0c5620241b083690422013c17993a7091a0b341ce8857256e047c091821b01250e5e11a83968f430a64049462b8c560eb43c9c11f0246000442d87a1073918ae063821106de049408f836102460254049801f091a131412d82990f2637243bb8001102e235c42d92890d5e0e744d586d70c5625b23c9c11f0246024c04a825b091a10343c982cd009e141c4dc838b07ee27123c9c48d0f262a4a4e2c40d11ee4abc1f749c38126131414c49ab9b4a08d46d7496f86de0da42e9885f08f64bea063c96f018e3aca4d1c165272925be08f81230126025412d848d0ebe1ddc28388171c16013a4b6cd4907723702063c0c707261f7c2e4811f024608443df8093012a1b249ae47df8b5a167c08f8123099e0252063c7df018e16b42cf811f0246024c04a84cf0d9253823efc0c704221f7c3a887be818f031c6f8418787924cba063ce31030e031c4b6896f1333145c4c4c44b130f0004444496f8b4e167c090812300da145c29289ea818f08441b4836f04a6047c090896d14fa25bc0638b3492df167c09085a70a4a2b4a4b6c0d11b39061e08f81231d42061c4b4c25b01251a660928121009203444c441879bca25bc4b689691d6625c4944822f0b4e16b4241859f06de4a245498235059a392402785d10286061c37686990d361c2c291496f92da0844759896f0f7d25c63bb881692df173c2f3935c8f7f167c3df496d84221f7a4acc00113890a3e08f8123051d00f6092811f12b225b44b7802d132a00f44d1496f824a047c0908987007a260a4b6c11f024200ac01c802914f125664b6802912b125b60928121135600b44c7496b8cde50e24b4c11f0246133404a495f893a129475c40759a9201d46d2480992be202474349678bc250e24b2c26704de3a02147c28f0125258e2d6836f024a04842d883730246068c1f18d63131a278c0028a9c92bf202474983b91abd25762cf85a706c2013c0fa852492b3047c0908ac1006e2a124abc39b0002216a4a9c5df26292176092811f10ba318a4a8c40d0735253e3bb87e68357167c2d381ab26bd252e11185be928f049409187690ece0eb495f8e8b004900ce019929a80eb00cc03a494580662dba45cc0331171250e0198e008ff700cc3fd49418066350249fc0331d9924f60198c3e926f00cc6324935806635ba499c033254524c60198998925f00cc54d448980661222223c033088d225e0198896925b00cc69a492b8066398a1f5c03307d51de60198778925300cc95a48b1806622c2493c033252924960198d388ee300cc3b8492380665062490c03327a5246e0198d1a922b00cc97e476b80661daa3b3c0330ecd244e01992b2921f00cc97b48b5806622d247fc033258123be0198d1c915f00cc45745b7806616da456c0331159000601980008edf00cc3b7486f80664a7a1b5c03306d512d601984b490cb0ecc3b4483191f236ba417c66f13a920ae0bb81711c75209e0198d889047002c4be482183ea20762f192ca8ed300cc3b4477780661dda406c03325d52026a558d6d07663a92403c507059a013a3ffc67304511fde10281a28feb153424247b187f64ab23d6c6f501751d66030830d02891d5627f93c88e4f13ec22c470983ba0564106948a8e07192c20a87528deb13dc27e84588d9b13dc04d46578c320f7a307c4f3250916d62e38bae8aa713c42a78378821b0cfc04c810c8a5b159c3ab81fb267511e638487528823120c9d88484877710bc1bac4050aa218c21a1c34324c6146c8bd43438a2e14548c1432f8872101218fc4450a390c662e98140862b145c06543079d623a642348dee85fb06f416ec191028106162f3818485a711e4a3a4291876253ba0dcc7ff037109fe0b883b90225) (ReplayFast.packedGroup 6 0x13c2cf85a70a4a19d44b3814703560b34027876b0eea1d9c95f859f0b4e14941b7811506d20dcc1b0850f1a7a36346bc8d8705aa03c41ef876f0082072c0f681af03a606c44028139016e04d21efc40707bd143e2cf85a7009e1494295825b051a06ac3b587ab0002213c2cf85a71af2368449f8b31091a364c9a88d3f0a850e7e3d0839f123e143a4b1c51b1b99247e0d58da30a3612d46bc450f9b0a0e7e1cf87a1123e143a364c6c9053d247e1fd836f06d20dcc1b0891f12c638dc71389738c3a14543b8496392c625a60d5896912963af24b4c1ab0a2e12d24b1cdcd1b7e1874244415389da054a48fc59f0b4e14a448f494b8a3612d248fc05308be20321cfc7a11c423a7c28d839e91b3127c4d54883824a047c0908b2d14f200a44ca47a1859a1e84027486b81e24a64489485d809e167c2d3852690ab261ca6947df8c3a507a3cac407124d1d9624e89aa8a1f167c1b485a706c20bcc294804e83571d941fb801d1c1a143c2e783910f2a00742878e0d08f606aa3cac01d0a1e36a470685cf0eca0fdca468e130c6e18743ca845f08f61a3c70387df10d51e5600e850f1c1a173c9eb87648a1f00743b2850f1c051e4e0e580f88ecb00743c98e130f2a1d943b847df803a10342ef8e048f2b007428d8df88f27007470685c90eca36a43c983f1081a38142ef935c8f2700743c98dfb0f2a380c706872b0cd217242d885a710d24afc954838308be1a7411781390362101431b4795803a38344b087931bf636a433487650b5a167c1b783690b620dcc1b086f72a4e17842ef8e091c1e1bb414f8dfd033a381420b8167081a4c7c5d486a717a11e4e00e8da91c1a17243b281c3028a09246b48dff16ae38123b2c01d1c1a16b41b7836906c2187470986690b921cac3b280ed1d36549c2f086ed053e1a5c34a80a308f61e541274765803a18747098e0d0e56381c3b28e030f2a37ec3c984691b9d1e562d885a7080a245a3c9c01d0eca380c30e8e130706211c451801d1c1a17241b7836906e60d849ae8e9b2a4e17842ef8e091c1e37f4702850982ce14223b2c01d1c0e18747098da91c1a1cac2e486690b5a0dbc4b086f72a4e177c70786ed1c0a126c34a840d08be51123b1d2e711691abe1fd880c8d331e44489450f87f636021f0c001109d0ede96687a5121d0ed61d6885e873f00747108dbb096a380a063c01d0b5a167c99280c6866719bc2f1828f8b9616fa138c1c304e105b62e8825282d3176400e85ad0b3e17149b086d9018f03b426940c384d639aa052c67705e208b2051c2f10a550076063828f018e0294178804f0186141c051801d075a167c08f85a70246025429289b91a8a35242468c9f01fe358c6af83fb1389029608f8123012a1234051801d075a0294a818d74818700741d69502814b047c091809304b6167c1b08753003a0eb4a8180a5014600746a88d770eee1dac00087f111ae4a5c444814d25161abca4e81cb0be2359c6b68c9f0baa0e7c6b140a5814600741d680c70ec6540c6ab40a3803a031c3b181250242048c05180a50012002c42e8972814b00741b980c70ec60dbc00180a50336030c051885c814b031c3b180a3000600741d68d8b1bae247c06180a51cc20ecc3b38e5d0f1e1e8c287885f07ee117c018800700e5028e00e85ad024a169c09180a302da38940b4815f0012002c0b28e151ba20ccc710848308d225f2199c0c7003a0eb42d685a700c2359442f416d800600740638679193e388ca5f83b90ec905a605180c71c4a047c09180950126123412d814d0fe2221c0b48507009e0bc428a8e3682d3113471240c3824a04840918985000e2762052c11f0246031c0498c9f0ec6167c1b785a706e6066c0d185d90b8e4c54293894b009d028e0528c9f0186028a06ac25b0065030e00e80c70b3e049408f81210b4e048c004800b12e625d406180c112fe513c4bc40a5803a031c2cf8125023e04842d38123014600240b6800b02e205a44b98975018603044bf897905e2149c07294b9130215ac1998a7b0eae007408a83b3076e0ed405288831bbd029606a80d31081028e46e811f024625a40a6403d8f121d9a00ec0c70ec6047c091803d193e0254246801d1b7e36ac6d994e5111226aca4e85071b9a00be178804e803b047c09180c7007a024c12d8095091a0a3c64f801d0ec600bc70b8e251c6a3744a7289ab11122364019850708921abc0b2804f08be11a436b8223043a38c45aa869a805f031c091811f007a02542468c9f005e37944d585070a32013c1788df6805f047c091803d012a123464f8abf003a047c09180c7012602541478c9f0b3e049409085a7009203444c18973131a1d9c05180a507421e243c7898f002200bc018841b03e2149402789912972087429989930d320bfc3ca403d8f26364c6f088550fbe031c3c98e2301a219e46de80c70ec60074001879312c616b409281210b6201241f0898c803b1e4c0638763024a047c091803d1cc2358c049825b003a057c0194a9b8a3226aa42ec91f1b1500f6091811f018e02542468c9f0b3e04942d885a70a4a06ac02782f1035a2b04a8180eb0742101401e8a9b1af100f61b7836906e60d8401e885d1b2e14546d14ac18246047c04a848d193e354454e8d669387117ca244883818e19e437b8dea87c31bdc1f04855851e031a3e0c165026d)) (q (ReplayFast.packedGroup 6 0x42222ac01d19d1114e00e8552824f00740934447803a3aea13ec01d04f90e9600e87588747007423e439f803a52121bcc01d10f10c3600e830c86e700744a4436f803a1c821b4c01d17c90d8600e8be285bf00743ce4285803a16aa12bc01d0da5088600e9372843b007444d41c7803a0de20d5c01d04ad069e00e85b9075615bca71845914aa210a0b4c68909f614fc3778285013104a630e851516d9048e3ab832d276d04860e3820d0631047e00e85e30a8a120c26094e31a6e0eaa075c09501a70af405f404f803a0f2c26183a5075216e42de804f071e4a4c680842f08e634da063c5cf138101d62f186ca809f16e41d1838c805f114c2df401d835600742d6859f06d2169c1b0839f005e135c03a8529009e0bcc0d080c71d520d0c46c8ea0818f06ac2cf85a700ea14a41cf85ad003a00bc26b836106d2013c17981a112be031c71b8e25019314544d540c78b3e169c03a8529073e16b400e802f09ae0d841b4804f05e606840d5895f059a25a4063802f0b3e169c03a8529073e16b400e84d706c20da402782f303420b344b48962818f0d841b480750b3e169c294804f05e60e7c2d6801d005e135c0d5811f0242048c5388b65161e01ec662821d193201a46d240c38f6620b416f4075805e0e7c0d580751c6a388c252886f081a36aa03ac01d01a603ac1cf81ab06de0d84061876b252e031c09d812900ea0eb44b7829f0145031e6d08dc91bea0344064407581a603ac0d580c30ed64a5c063845f094a04ec1d6812912de514c47b80748253030c0d584a5005e007406980eb0ed64a5c063847b073e16b42cf84d706de047c1b483610246096443d829b025223dc41840eb818e117c017839f035603ac7548ea11c46127c22340eb873e06ac4af876b121e4a5c96d844911ee36fa063c1ab073e16b400e859f005e135c06380eb009e0bc4061895f0ed6143c092d29711ed03ae33a8454818f00bc1cf85ad003a167c26b85a726a1030e0178e23150a03246de402f805e034c1b483610186013c179816906d200bc1b080c3009e0bcc09180d3024a03ac00e839f06de0a6c1b982210ba6134c0d185e728be0d3c06383ab034e190c386937c8a1f0e7c0d58db71b9236ac24c8dbe89a7034c2e992c88443177c09180d3024a03ac1b78373034a0da40178361009e0bcc00e839f0536056c36484d30b96031a061c361003a0e7c1b7802f0536048c069812501d6167c09083690b4e0dcc29485250cea08842ef89610b7e094c2e981a502b61b2473e80c3153227f45c980691be1030e0d589650185134e2d886208443143c069402f81a600bc2e984d30b7e00bc06985d30cee19e442e8221259d134e1cf801d0bce2574069802f0ba60dbc091812501d6179c1b985d903464b22017c12301a60494075839f003a16b42cf836f06e600bc269880703361efc3d085b18b6206aa403c59f003a16b41cf802f09a6048c069812501d60dcc2f3936103c22ba23dfc59f003a16b4269812301a60494075836f06e60d8414f819b0c421e869b086c9905635b46a981671aad18860d5811f024622aa2d8c5b1010201fc98c45b18356047c0918a0700f62c92017c02f0cf2034c2cf836f06d2169c2d8825908f6319a2d8c0d30cf2143c091812501d60e7c00e836f06e60d842858059053e179c0d68ae8805f00bc069839f06de0da42d8896104b221ea2d8c5ad06de034c33c850f0dda00741b483610b72179c410829f0e1e016496282588a1f17649a443df8b96366a1cfc3df29ea0e7a24bc5e525950e7e1cf83df8b96034a1cfd4bd1b361efa0f6c3b10ed1054e246886e81a7169c2d8840501a636ec6c781ab023e048471080f102a62a0c0688dde82a706ac069839f02a636ec71080f11b1e167c092811f0b4e1dac3ba80c9005200fc02081cb080e0f9c206899d1d0e1494a4585df0cea18842df40c98356243c3e180c882a7034c6c7815301a606ac6dd80f11c4105d624e886e81a7034c6c283fb02e9054e0a9888282eb034c6e881ab073e034c6d58777102e000443988890b5a0dbc08f83690b4e0dcc1b081231c6219a40ba804f059a0bc470d93fd1c6a07b4713848308d21124533807d16b907b6000884f1a6238ac9e2880d19ea388a0bac59f0b4e141c29283ef081a388c2e48eaa81a70e7c0d5801d06de047c09083610246034c1fd817503da36940688a8313ca371403e807b1a5e2bfc56f94b30d9107b60d580f102a6070c44140c981e20324403886a82eb1d9c3c781751b4a03446e28035036204520bac1ab023e048407881531506209c0688d4b128e37520a9c125023e04840a98a83004e266a0a9c125023e0484016802b130504562e4948c81a704540d5839f01a635e425a87770a0e145c40b804f1b2a0bc433a8d8d27fa36842ee943881a70e7c08a81ab06de049408f836906e60d840918d3d1af2361c00080f1096a1d9c3bb884f06d6141c289850d257e205c02782f11b1a4ff46ce8da11a6235f41278d9901a608d45958177254e05d44f88997092e054c1c04115873e0b3408a8d7903da013c3b5928f0b3e169c292867506de0da41b983611b0e362c28781cb035e06c449b83de8a1f19d447a83dfa92e36620f6c1ab009e1dac947859f0b4e149433a85ad06de362c49d81cb26de24c46d08d9328c213042ee87491ad21bbc3654115859a) (q (ReplayFast.packedGroup 6 0x1f545ba4017954e2ff400b8bf9180a03144d280291ee9005e4c280bf2522000c00b8b75134a00a421381f700b9138607080df005226144d28447802e02fa20fc4f90a022612025c31b062e012c0408bff06222fe4192831d154e03041b3852f0b0e14f429b8c01180a15bc22381c7180613f427c8a0d17f601f415b81050fb21edc4be82df8006001c03289a4814318042df404b86360c4418b8bf9064a0c7455380c10b3616a402585410a6e2ff460282df087610e42178bfb134a301c5ff85eb0072041ca8887da8097106418d8311062e2fe418e8aa701821d6c08c8365056a012c9cd883d09d613842778bfb1806283421b81f9132a2ff2025c4190b462fe419280c10eb60464083804b25fe20fc27584e117f6300c142843f17fe00e44d2404b97f20c940608107020a10643ad82f501c2037c01b8a0d0f2e13bc05086c90096238c4d28441087e301c5fd85eb0dc10ad65fc80c10eb6046417a8c0109ce20fc2ca92ff0f0e037c01b898481030c6c188831717f20c9418e8aa701821d6c08c82f506ce107c6018081056a1f2497f89012736041c01c89a500ca000c3eb8c0109ce22a441f8a0d083a005c5fd47d786360c4418b8bf9064a111c2298c050aee302c251c6fb0e89020618b831b083e300c18e8aa70a7a02042788c00856b0c5c18d841f18060c445fc8325063a2a9c060875b02320d9417a80df0fae30044c284e703f200dc03c82b5094626923ebc3170636107c601831117f20c9418e8aa701821d6c1b282f50a9e111c2788453180a15dc60587dd09de28340fc8079097e1f5a3eec31b06220c5c5fc86fb064a0c7455383670fba1d1220fc31b06220c5c5fc8325063a2a9c060875b02320d941b384e1123a4e6c4c6883d083e106c45b499b8c462ff24c6c36706ca0c5c18d831d154e0c445fc80c1064a24743ec889109c20d6c29e853718023014040859909fa13e45068bfb00fa0e5425686a10d46302c383875281030c6c18b831d154e14dc602852f0102071a48ec4e10eb604640838105007201e403e89a5141a019400a8003002e2dd45fd85f1083a0e541e0869f113e14f49f98c008fbb046448588a508422632040c31b06220c5c5fc8325063a2a9c060856d0ae2300c60586a32606242c3ee810500f2020403e8bf7123a28323ebc1050fae4bfc9cd875b02320384241899b107a13ac2778bfb141a0e1405f8bfd002e00a44d2499b883a106c5fd838517f9265e34286ea932b01e418d8311062e2fe419281050fae4bfc3c3939b0b5210642d1831d154e046417a854101c200a44d28441087e10d46038bfb17fe1d7436e883d180613ac2768c09141a1a144bf84c50909264e06080c51652516460242b585ea1e1c9cd831b062e01bc22f898506ca0d9c15a80bf002e2fec27289910b2a1d7445d8c0693230c6c18b8423085222de5fe85358c46301a15ac5a90a06140427b806518122fec60180150eb62dd436e82b517fe20dca5281eb17d500de5fc832501820d941b38105020e01e405d853503f216a426d85011812300c5fd808117ee26343ad8bf9064a030408b82f5006e10ac5f5883f25fe03840258841056a22dc5ba498f884620fc97f80e10052263603189a4930b260c506806b1801260e0378069142d26064c0898315fa14c458049838a6614e458549818a7a150429b8d0e8947045c21080390ad2128a045c08b292525fe28182cb0dd525e6354874280f725e403d8a07010227f203dc07b00fa2eb24bccb2513de01fc58f46c9823613bc45246bb8d7613d42bb897888f30cec23c442d885a1b223d0c2af0f4125f603e80ae92f353a475b49758ce212f422e496fa6421c2c06b433786160cdc0d5496987f64dfa4b2c65d0c91258e4ea93ea92bf50f447f495d8baa17049e64949889e1a724a3d09102e2426249bcf3707623ce248fc23504d23bda455c1671dd9226e78e8aeb1e35220ea39887987720ef490b486b84ce09a483c485da20e443c24d910885f70bec182830117f1210e5ea8539179120c64ea839a905b104c0e3482b888a3a3c236410d821a0442410d287239d201e845823522d11efe86d823524691e8603680b08f3b1974317475986b21f4406f4721a30e14548ca46d38ab2111426e8b6311390d8e26d85990b52046c24686d300d201ac6028c0117f6301c2ac84fb0eba165444e8c090f7a4d1443082b70bd604041b180af094a0f02369c5a90da6000c3ac80650e411d6600184db0b52046c2ac87590b2a1f4c03284511a3e269a3acc75d184203146e946d389b6046c36985590eb216543ae835518421c9606287248eb31f4c3de845101620abc5fc46d389b6166460f8c05055e1c94060811116351b260fd805a86c7046c00180650d921b4c39085370ab21d643ad883f25fe0d8c0348bfb000e26921b1c36300f201f406f810f16351d66618800713651c866168007135d1b4e3698c2f085a26a2369c007085226c2364cc2b000e26b2310c5e728b6538c2b781c684af15bc2a28473038e095c9b845b181a221aa069c095013613f4069436f8bb24dd4261836f0b4d06360c4818d035516b679f82351de90f5e21783d7071916ae2ba838d085e11522d3c459151e11722cfc66b08f600722a9c3d50041143e28a892689a710343ef401d803a116223ec22d045229ac18581aa803b00746f44109803a) (ReplayFast.packedGroup 6 0x10a4033831d154e0c445fc82f506ce0d6c0558c090bd61cbc15a8563180613dc506898521be1cfc02a82df9192195215ac119114a233432a40ab89b6046427a8503180628344c28563113a16543db87d301be0304594810f00f20b7c05542858b2a1f4c142407d8032019c18d8317002e2fec18e8aa706222fe417a83670aa2153c2a48bfd18023014272807c8563236c97f82859326037a110c31b062e005c5fd8039180e10a400c854f08a6071c60184fd0ac61a8c3798a0c820b0c6c18b80170072301c00c8067020a15240e384db0baa17a418d831717f610a418e8aa702320d6c39793ad0caa1b9427a88cd0ea6300c45285631815041608285d50bd200e400b831b062e0c4418e82f506ce0d6c6028057020e07dc28193ac80af0c6c18b801717f600e460384290032019c18e8aa706222fe41b282f506ce071c2a8854f17fa30041be84e500fa302c3238beb00ae23343e8883508a20f0c4c28003017d07de6008bf9154e30140628bfb180e10a4506898506c6114460187cf09ea39fc6048955115213bc4d2410786360c5c00b8bfb0072301c2148019063a2a9c18882f506ce0d6c2298106820b005c00c8104820f300c27e8363141904162ea835b0e5e2594a4b93ad0d661d4a040cc0109ca10a408c855b114a165446687d319aa25542288b75134a261400a93e280730c6c18b83110072302c32081ae809b02340fc403986360c5c4cd80190e72071c026831b062e00e4604801717f60c7455383f7010215ac2b18b291806114c27b8c01130a0df40488bf70d4a431430f838881030c6c18b801717f6108c00c831117f20c9c01c8c0909d6019c18e8aa7023220f448093010d461a946018bf708a60ad40488b2880fb0464062855d131d016e2ae9328809b0c6c18b801717f600e460484eb00320c74553811906222fe4350804d038e15442a7854900f901362d086a106360c4418b8bf9064e005c5fd8039181213ac00c8067063a2a9c08c872f0c46187c9858bfd0ce2108c9b1855d0a46301201cc01900ce0c6c18b801717f60c74553811906ca187c01c804d0e6a188c60586ef0a7e1ba45fe84db09f613d4506898526161adc2118c0317ee158c154807f056100e630f85fb0b7e0c6c18b80190072302c3058b7500ce005c5fd831d154e04641888bf90cfa016c35086e50d6a071c60185510a9e152426f807d97fa300460284230e25016e18d8317063a2a9c08c8365269a1bac4bf8c0309b613ec50689850ac6002c15980b10f6e264444e40398bf6187c1ad805b0071019e18b831b06b61d743ab875b180e302c60480390c3e01342fd805b8dca4b5c3a9404d8c3e0d9431c87350b7e1acc374403986ca0d6c0e387310e6e1d4c37785d50d6617fc2df401986360c5c00b8bfb063a2a9c1888bf905ea0d9c2cb859900322ff402680390eae302c110857117fe0f9c602404d8b32165c18d831706ca139427584df09da30046048c03141a1a144cb86ef099612f498986cf090100e621385570232263a00cc317063600644d2836700c5006618b831b06222fe418e8aa7084e005c5fd811906ca0bd42158019009a28342768039165215cc2bf857d0af230146058bff18061bec3ab83270dba20cc17140398b32155c2cb832500b600e45ff82210aea302c601875700fa019a02dc1070fb64e6c3c1883d06ae016a026c31d06360c5c553831117f2005c5fd8365003210ac2ab811901022ca401b804d020902062cc85570ae615fc2bc863f180a302c6018bf70df61d5c19384df1ac225e2026c42b0b32155c2cb8119007200dc5ff939b044215d46058c030eae137c41e40198b32001e0018007017e283200bc31d06360c5c553831117f20d9417a8017088e269420f81c7084e006406f80e100522ff40268003017e26141c2873513c1013617a831706360c445fc831d154e046400b8447134a107c0e38427003203840148bfd009a155c0408c0b0afe2ca41928107020b1f6c3c1810481030bd418b831b06222fe418e8aa70232005c22389a5083e071c213801901c200a45fe804d0aae1d5c0fb85730ade0de45948bff180652d404084210fb64e6c604883d0f061374271842d1802283460386850c1214fa0fbc31706360c445fc831d154e005c20f81c7084e301437d87350e5e4652082c42d0a6901360e38557009a041459485730afe15e46028c0b18060c9c37d81f7113221f4419890b05c225e42454105838e155c192803917fe0a14110856f1806302c60287570df607dc44c889510fa1e1c41e890b020a124c3a141f78a3a111467c8c0080332fe455381c7084e155c3e489012736225400c81f716520c9401c810517fe0a14110856f1806302c60286fb0e86127c28e41f78aae15cc2bf8c0518160c9c25140198f9222549cd89010fa62fe455384270aae04640fb8c0300322ca42b9857f0afa30146058bff0eae0c9c37d8743084214742478594883f0c5c18d831d154e0c445fc82f506b6166426d84ff09e6140420f8c091806283415b85879326037c3e687b7015a109403c810f165113be0018064888f0d9c3b64427818203145948573180907de2ab8bf90af215b459489cf00330c940834017863a0c6c18b8aa706222fe41b282f506ce16842a8854f0a922ff460280c509c21f343e787b70f06005c2238aa71802283403280030032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9417a835b17f22a9c08c8017083216a40038c010a7a006401789a5088210fc21a843b180e2fec5ff8bfd0eba0df401b8985017602fc0258003002a227c5ba869f0bde0f0a01bc31b062e005c01789a5000e30042208c070eba0d6c17a836506222fe418e8aa7003214f420c8119050a0c6c18b8017005e269421a8bff087e2fec2208c07063a2a9c0038c010a7a166c1888bf906ca0bd41ad85670ac2156c6058c03180a1c1c35d8e5f0ea630245fb86a105560ac4080402f800e005c18b831b063a2a9c1888bf906ca0bd41ad802f006e161401c8bfb086e10c421e8bfd17fe301c01485670ac2156c0fd8c0b1806301438386bb1cbe30245fb82ab13260c8406e403986b60bd41b2831d062e0c6c1888bf9002e001c0178037154e300429e899301be1f343e7934510ee0134603805517fe10bc01c4055802e166c18b831b06ca0d6c2b385610ab615a46058c03180a2ca438386bb01221d4c6048bf70d420aac080404d85ea0c7418d8317154e001c600853d0622005c017835b17f2264c06f87cf10ee10e401ccbfd0052134201bcaa700322a9c600853d0832046401b8c070eba0a1201bcc01154e10f421c8bfb07162ff41be80291ef500be1ad82f506ca2fe45538019180214f42d484190232261405d802f180e10f4219843917f60e2c5ff8bfd06fa012c0148d9100721652017c98506ca16a405f8003017601e41ad82f517f20064600853d083204643ae802f00522ff421b842f17f62ffc025883d113e4e6c447869f006e2ca40468c03072a0efc23484a8809715842b48c03011a2ca2017c1fb180214f420c805d0f324bfc0174019980214f42d4858309ca139c27484dd17f630245068c03086e10fc21e86bb17fa26946038c0b064e006427080c1009a2ca200cc7c90f9e240473f930112aa1a842f486ec800f005c2d4831b062e0d9400c8c07087a10e45fd800709d613b46048a0d0d0a265c391853e800f0c7418d8317154e005c00c8c0708722ff42a08441134a00a42198bff087a2fec2d484190b460c445fc836505ea0d6c00380390096219c1bd83bf07ce0e546028c03089e1042025c35b05ea0c5c18d831117f20c745538017083200646038441134a10e45fe80290a8216a421e8bfb007210cc5ff85a30232275c241868518121d6c2ca86dd0ab6300c2278c0480731f4c017c99301c1006600b85a908320c7418d8317154e04641b2875d0032301429b802f087610dc21789a517f62ffc2ad80391806137c1ca889d10c2001c1df83c106f617ac4eb8685181100e618d83170032301400b802f085e2ffc2ad843717f610ec4d2831d154e14dc3ae8419023200e460484eb0bd6239a01cc31b06220c5c5fc831d154e0064602803908a2005c017842f17fe156c21d89a50a6e1d742d484190b4604641b282f506b61a144cb86bb090a1a8435a8c0b098a0c9c3d6852d26c6029c506403986360c5c00c8c05002e00bc2178bff0ab610dc5fd831d154e14dc3ae85a9083204641888bf906ca0d6c3e492ff120220fc2758c09132e1aec350821f18150066397831b062e006460480170b3610642d1835b005e10ec21b842f134a2fec5ff81fb09d617ac32c85231186110c227888f18060e542b084a70d421a8c3a98c0a805f1cd418d8653002e18cc2e589d680331d7400b85a906ca1a144cb86ef0bae00642e0859b0b4600bc291401986ca005c2d489970d421a1437784190b460c7418d8317154e04641888bf90de21c1c38586d918165344301832709022fec221844f1806137c2b18743120e242c44888a5094e15041ca8bfd085e2ffa00bc31706360c74553831117f20d9400b85810b1214f42a08c0117fa00e460583270096302427d8685132e1bbc35085e90c46301c98080191211012e18d8317063a2a9c00b8537180a16041ad804b28b22ca201cc31b062e0c7455380170a6e30142a08bfd0a7a300409384f909f613f45fd8c09141a14d415b835b06360c5c18e8aa70a6e30142b887070ea61a842c485eb05be040200cce7f0ca9005e18e831b062e2a9c1888bf906ca005c5fd801900ce00e4603810500aa071c2a787370a921bbc6028c090bd6015c0408bfe80ab0c6c18b807d1816005c5fd8039180e10a400c831d154e0c445fc82f506ce0d6c26d80ab00aa13d42818c03141a26141b187070ea61af45fb82a90b0d015618d83170156300426d807d1816041400b8bfb0072301c214801900ce0c74553811906b630242f5808b114a165441e88e3119a1f4c44a80551806041c3a986a10cb20d4c36f4107863a0c6c18b8aa706222fe43788707180a031418f4055863a0c6c18b8aa706222fe417a835b09ee28344c2845100aa1c1c602408b86360c5c00b8bfb0072301c60485eb015601f4605810500320c74553831117f20bd41b3835b0116300c27b8a0d130a015438381f680ab1d4c72f90df0d421b0c02a822711b642dc97f82db01bd022e18d831717f630242f5831d154e046417a835b091a15842b2850517fe2ca43238beb03de4dac0458bf681570c6c18b807d1816005c5fd8039180e10a400c835b08a613ec08384fd180630243838a0d0bd61d4c35088e10de607bc2b08beb0c8e2ffa03ec31b062e00e46038019002e2fec03e81c7015613ec60485eb044102ae00c807d038e136c082831b062e005c5fd8039180e) (ReplayFast.packedGroup 6 0xb40dc80e101c60bcc2b481c1194201ac4868c950aba4c020e0ca3d018a28c20dcc1b90f9d048e0918c9d192e326c56c8a3f18ea13742228559060a00b4035807f1bce05ce08088ca824707c4097812316322c3458889ed088a01b484b412385fe00b40dd88010fa2038c037806914dd03ee09f80fb1a2a2f345818c8f18763464688812f05f503ee151813f01f62ff45578c3518722dec4c18c37181e046418084450efe425c0b990d281f703ec11d812315962bfc4f28adf05fe156a091c119060a07046468c6f191628d409184dd00d61edc15441c1860a04643ab812f06a232ec6868d13065a01bc0e0875886a304643bf8cbd19720bee0378445212d08ee5e48b97174e2a7c17f81190efd03ee1a881f117922e5c5d38bcb178e2a7c500807f00de137422280bb0a364362058cfa716863f0a054c36706da03ea053c61f0b7d016e30f805b0dd219f42df405b8c3e0d9415182cb058a0b2415f86230c4a16fc09f867d28de1b9c2d084db09ea13ec39d80a907121bc438286750cee1c2c058805b014e08ec63f8ba11912323c64e8c75192e326c17c832103e2108c299837d0ab211147478840847711b411d8cb7197e33246618a4b05f6331a236cbcd17be2f645e18bdd14120bee211837d00da20aa11dc12f05f633ac66c8cf719de337c222837d2371029e08d8a4b147e282452b812f0426390202dc23b00b6029c236856b0d523b222b5c11b13fa2914524812f088a391a236c2ff0ac61d5c2b581f10efe02dc6558ca5194e2904211837d00da11b205bc757064e2cbc05b456b8eae15ac3a2890b121a32840f4857f0b031604299853917ad16065e58531178d15fe3ab88a50032108c5e28643171115ae193832d1745029e2b187570ad21d14485856b014e2e7c5cb8533084622922b5c11b0b1a164c5178a3514720df42b940a783e2158c2b48745121a1d5c65082f91462002c0534569864e0cb463540a78ac61d5c3a28907121a1edc65080af05f201fc635405b8eae016c0f880a71932323451d8c7b0aba14cc211811b064e0be4420405b8eae2eb45e48843140e2f6c19684230236016a053c2ff03e204bc2b48ca9198a291c193855d0236029a2b4c757065a0bec6768cdb14a6157429984230236210217dc213236108ee3ab82fb1966321c67e8a5f19a22efc08d806d03e204bc11d42fb8eae158c17d8c6d18ee2e54519832d05f207c408d933885f70bec5d88ba5177a15a45e042fb85fe07c4097856b05f632c42ad8a5c8ad732d4530855b82361dfa17dc563088a474472386a919460c9c05340b18b0625344c0855b0b02261417d8119016228645c08c45183a002c39240b18eae158c2b584230afe227450b8b7f0f6e002c0584583982e302c6248c471876308c6198c43042611141be92188b0330346148bfb185630642b48c2c8aff108c3ab837d0a7215cc5078c15023611b22b9c5630eae0cb43548e9d26c515ae61a8c39181e306c5fe8569888a1aa410992308acb108c18384d10a7231622adcaa9155e2ab455c898115662ac41968423060e1d5c2b186a926c514de33c828b0a0a08a229ac4f309ea4eb2128d3c504a24cca296c5c7085914ae95883ee8a4751bc3738473071d147633485c9273d13c60b38b1686df184ca93930b09e218a212bce51099a178c3388e83024e4a4c12b836e8a1f0164282c3370a5513f623d947489e317042dd85b90a761c9c49c433782fe0574a51833689cf130c069944889c312ec23b81c689b3146c49344cb8cd61c3c4a444bd8b7216f434d40f589d203d2254c5bb094f0ec40fb933287af17141d483a707ae17141bc436fa9120dbc48c44a38b9e11ec1c743f587d222b21ccc3b329aa0e641fa848d0a0e0e0422f8456892712cc05a8098862b046408b8314891f1874287448182be0182227cb130da1111e20a882c88831874206850e810b1dac3d58084887f15b4294443b876220c221cc3b127d5064e0c98140885b19d4a024427876224b2210c5a9267d0c7e0c7831e854f09ac153441f80922ce43b544198bc61304208c45d07cf11641d594e30ade1514a4481c6878719c426088f2876b08d4917846924390e2e0f882ff06b10c3e187894c85530aa403f80ac84fb0c2c13e438589fe1baa1bcc57508a90d8e2e2883b271a312c2af84f10a9a15d41eb81c686af0f242ec84c107510d5619a814502860aec186435389f6184a1a2c5d70b490c964c38448863f176c0ac83db0d9e008421d93a085c7177457942e18ba605140a0822f02be349ca2a845f07690b7e30e851b0ee1082e2f3815a80bf082c02f42b784d24efa15ac5df074e0eac1e384c9038d0ac64488906850b52840a24227852a04cc110d4210135087e220843b0c6907ee134918883ef1234a03838083df10349bf41a78b9a476a093c4c3020d049630e892a820f16ec0d3845c81cb524407241058516517a080c58f0b1252da06fc7cb01c5037610682bb035502ee035853d1c9a037a055c30b066a33ea053c75705ee1bec99c409185da1c741a0822c811b0d143a9408b846a452a040c51b00fb1874493406782ca01761348b3280af09a424540558e661e72026c3350619012e09287e28073509c1aa835709b202c201bc2c9035500be17781aa8033159c20e88a4802f13941be9340802b17ac4318100800f0c6c18b8311063a)) (q (ReplayFast.packedGroup 6 0x143cf89ba800b07ac002940e8013194c03f879f007207c40044039985226a46198bed184e3094274806d000a00ec20d85670a7200e2004c12f00123c8c7908f1d0be622f442c93eb073a507478f4009823601ec00440a79e3646ec0b8919a80ff28945088a6314b62964198875700fe1e7c4bd407f883607ac156811d007600ac47e838a80f70ab4002806d139626d44d4875706620bfc097933680df3bcc4558eea80331d5c19893b6802f19842ee80bb01ae02a406f80a701f603142dc86530c76188c31286390c7a177c2f08389027e005c2d0859909ea01bc00c8bc717b228145c68b9b16fe2f5421187570662158c0f482af05fe328403f890d0b021d143788528803302ec06b806f01f6031436b8019172e2e245008bc516f62f345e482af00da07a420e82ff0eae0cc403f877f276e14f45d387b7153e0afc212831d16460cfc0d54019884614e403d80e117ba2e045c78b9d179e1d5c19885670031038629c842301c603841ca8b7d17a62e2c5cc82ff03d20abc03f40e186fa490c8db924723da3a242fa88bf25ce36e407040e38ac2158c5e940e18a720df4211805b113e04d434f813705fe06cc1df9367277d01ee29c837d084627ec50189f7141227e4503856703d20bfc3ab8331072a227442091b7111a08dc238406f8236280c5028a01140e0df41ca8e84802f02ec06b80fb018a1bb4373942906ca0a8c39981c701c2108c0378017022e046c2c689ef13fa2814504857906fa15cc503406f8eae162c5ec8ba114120df403680f51d120ee474a40178846155c07d807b0a72005c9b28d9f00da01bc4ec407b8aae01ec5ec8b8d17362dfc17f81e901c6210207dc4e509da2812071c5390b022eac2b6877f108503862ab807b178e2e5c5c48a01178a2dec5d38bcd09ca046c20e81e905fe1dfc3ab8841179215b42c040df8bba035c27f86230bbe195a054c5dd018a16e410686250bc202a2053c0a70c462ee2053c5dd017627fc06b8bbd09d2046c06285390c76189431c863d014d035e342888a818b0b1434386e88177140c16586ec81530b240a2819c814f2de45dd8bc3170e2e544ff856708361d5c198801983d20abc00c407f8eae0cc42b1884080f72e141968329172101ae21184e50a72005c11c884080d30bfc0978ec280b714e4272889f10ee134200cc2ff10810026004882313910026004800514b9001e02d80070cde029a003c05b0d4203f405385bb0cce19cc33886b50d661adc29f86230c4a01ec1ad82f506ca0c4418e87390dde166426d84fb09fe0e240348007003201ac037806d13d101ae85c806b042633440548cda80d732ec0548cb280330c1c035806f003201fc054c37d218501fe29e807f1866298c65b802d01be0aa203fc53d0ac601fc6068ca3005a0c9c9a580e280ff14f40918905120e4bfc3db80e301ae00b4508401980de01fc00c8a5901f632ba03fca69197e337c15782a900fe0c8410995010f6500660378019181e290c15786bf117626f200cc7570a7a01bc091877f120a241c48592ff0f6e006406b8a6514262934321852703d21144630406b815201ac58189e515be01b407d40a995f62b7457380c513c501ae29c842306fa01ac4f68ae515ee01b410990b080d71d5c2b19363064e0cb456d4007860e0c7418882f5000e01ac05d80e1191e28fc63a8c89005a035c3dc84d080d732345688a3b190e14e4016806b09a24c14071406980d202a4649406980d22b845848b0d13ce2bb4062c2a502460cb403f8213120e209413a4069820205cc034810f018905ce08c8a5d14de299c52884230eae158c2a0832726c5043e034810f1a2203ec65c410f80d20abc2a0802d01c61f343db868d0552109403c810f167d04066208d0d14da33f46608ce70a8200b4157806904264e6485b83bd216102ee56c8acb15921d5c2b185690175038629e87570ac615a49808905120e4bfc3db80e100d6035c071802d18dd038651a8a33005a159206bc06b055102a651c8c8b159e31c464b8c850236150419687570ac602a205dc5390153108c9b1407b8152189429f80fd0d421cec06b85a10a9e15542c886ef06ba0a8c03d81010176276c50c8a17143626140b940bb8176311c5598c03188231146098757065a0c044c284e90aba4c043be8907135a1edc27787d48177138c05d8c0b154e2fdc091898501c102ee05d8ab1156a25b40b9c44521a902ee2718301130a435405d80c5982203ec62140bb8176111460a40bb89c601fc15480bb0f662404179812318920314611410196ea2e0c5bb8b81152a27dc5bf898309ba03ee09180e1a54a0aa203dc6230c4a035c39d852f0a9e155407d82a306ba165c35080e100f62e8454b8b9d17262e6c6cf89fb0eae0c14016856309ba01fc0b9407b80f62a945518aa113b2111403690d480f70bfc016810100de038c3e487cd12021edc03d89fd140e2824091c32d0e8d01ee27480ad00f2043c03d410182322f5c5d58bd517b228142ae832d00fe138c3ab806902024d8a070c6230c4a035c39d852f0a9e155407d82a3027e07c4091875701c20bfc09781b9023200b40dd880126861f449a980e3065a01bc0348a44837304bc17f81f10722208457089e70ab62c22070c6a101c22b4c5688acf13be2b142ae84dd088a0cb403f9301056212aa070c75705460d743508119060a) (q (ReplayFast.packedGroup 6 0x56c0af80c5026d149e427885b199d113e12d85bb0b72059c13482671fba3e2c2778fcd0762539449688bf091a113a282c5c90a0a149c7e68127020e3e2c246852f8b923dbc49f8f988a4f1724293846e8a0b11bc2e485051f9a149e1d88f6f0a3b10344ab45058b923f4c28185b927063e0a281c5b90b7650e42e48fa689ff1ddc2dc88e889eb187473344efa8ca14fc71944ed859a06ba275c167006513a60b3826f162d138e2e485cb1f9113762e48ed289b70d6c1b382e7078d134672f84d0856316e40d582b103ba056406e870289a338fc1d544b9881a2f82044c0f1093a0222255c4c1020d124e1b78749299212c44e3865f06c1124624988f288fb17047e04471822e0464065446f96a22be41fd85bb0b7211bc6798769101a00041d6845f10e60e9c20383ef0a0e116c63c8b6088df2be41fd8d1715f21034494880d000211b44398b61088b11141f7446d8b7624a4a04880c88a3253c9c0444d851616ec2dc8321864208a2217c2bb05820162214c5c1199910960c68158808316ec15e82c3045100a60658029008110762e889be883706bc10e822a869743ec8a384b520410a362dc828d02ff05fc2dd834b08f90f1e33b822d0e3608ac18b82b9035502161e384af075100f6078809f0109004e01e801287af18743bc43bf858e529a1d2c5170a3648ca1c5c15d15ea2ba41af829a86f3096c690436581e20a9a1a8c167066e2caa1a4c5cd16a50d163b18b2a866f1b1c3f343318b76131c3a4881b0fc1070628a81c0865b179c49043278d2e1a7427d942886430cdc116431d885e0de4187c57528ad0c1e32f862e860b1514a4486208603179ca6c83cb05f60de41d342fb86924e1a17ac3fb12810b2e0bb8136841f083c037401789d2005a00ac42900290b1643c893682f701e40bd424384864b4a048c677012101562e080548567174c1d242b18bc21c2209fc2c1027d0abe2ea85348553199c1a242078bbe4f3a0ecc1d9040d0a8e218860e850717549d6404d8576013213ac549149d093e2ed946883bf17840ef424782ca2aaa121c5d30c321a4431b40638bb2018a11dd16704ce45620cfc1a5033e0aeca2f42398bbe0ea2104c5750aee19420e0c9eb089906ee2ba85770c9106e62198650802b13ac00a419b8246489a0c8c35f033505ce42e817323fe12749034173893e12948fc413d801241ca091d1c7046a433207ac361274d01be07a806f0b92147418986690e561a54162820903561d3c09140fd8e3615c438b406f8cd2525c39585c90c5e14743348695058a01bc3769411027a03f209fc205269d04f6178872b0b921474334869500de39a416286ed0b32168438d94490a4903f628e80f5062619a42e4872b0d2a0b1407e810e82573efc06890b480df1cac2e4851d01ea0c4c3348695058a01bc0d5874b02470bbc38b406f837e03d2016c06f005a251a08dc5310da5043e2d085a9080904062a385250b36101207ec85f049d03d62e486690b7e1cac33480fd01ea1c5a07ec51d0cd2172439586950c620c2c1628661005d03ee895840d200503d62e4872b0c7218c2079d39d0b6d038e469828d0bca1412070c56d0256135a06fc293050606aa06bc243048e06aa062c211016102a6338845c814f064409e407f877220c203dc3fb123501ae2f3815880d319dc42640658bb20f242e2861109f6061a031c3c907ad016e39587808077173c2cf40398972366a016c16502ee42a2015d077224611a4898401982ee1efa00bc06d055e11bc07980ac801707140d54009846a446a003c86b20e5001600385b90bba031406b80a901be005c330863b0c46189431c863d0bbe17841c4813f000a00ac08d84ed0016016c00c800917fa302c6008bff084614e401d87bd0faa4b445534009818a035c032800b09da0acc08d802d0eae0cc40048c35187a108c2b3806310820c0401c40638a8200e69688ab080131d5c08d8009274a0d6418082f700722abc1878c1a807301b41be853901e900b661d8c4306fa01b486090a302ce424a00cc05b018a035c032800b007213b4159811b01ae031400c8c8b192e324421187570662159c0318841060a00b2031c541005b4b445674019801613b4159811b018a01a43da87b710ea006464784d1005a018a00cc019060a018a034c00b09da046c06287d500c74b445668ad915960cc43ab85390846159c01d889d101e2184248840d03a9016e06280d70016046c031806918ae31546288c530eae108c2b3805b005a4b4455d4069801600e609780391135018e276811b00c5019600584ed023607c40f5806397e62fbc5f88beb17ea002421185390f7a00ea015c0bb005607c40f58a0a8057035c06280bb005628ac50f8a2d144e282c51484e5055a1d5c211837d0a72159c034806300b60cb4193802d1442288c4ee82bf0b6500ae06b80c5017600e40328d55005604bc509806b142d00ae51c802b14690196053889b077a0ecc8e2402b88460df4053806300d604bc51f8a370eae159c02d802b00ca25da035ca0d143a285415687570662159c03540639c8a396c0b38e90800b02a42dc85dd018a1984312813f01be035c31185df0c7a18e431d8017017616f436b8005007302ec01c403b8eae159c2ca403980c60092004c4e90f4100160048c851466313c6448c83190213a408d87570836159c29c859526f6) (ReplayFast.packedGroup 6 0x742316c50304e2070c139462582be09c22fec023016a0c4a192c49b0649154e11a8de2810f127c13780871d96502a0cbc1970bfa22ec2a94551846a11a46f144058aa21012310c8dd2819183e178820e8c17117ca0b46098b8e34b2301c09d013118060b2834488b707140d741b78cd639b422d806f036d17fe33c9348878b130425d84af0b9e11ec2ab83c5038d17ee97281aa8beb19ac1f388388be719e416045eb8cf217aa2f7c9e12845085e0e182168997173c23d84fd0d721a742b684cb036d0d5602c83550a1517ae2ec8d70889f19c422741558b8605522f2c45f0a0e161a2d9c283052e1b5c35545ad8ef218748a78d9b0b4b17248a5459f87ae453a2cac51f05a50f3e0e38447079e4fda2c9c06f2295164624686b88b1f17743a4861309f60af22c6c87b0d264c322c5cb6b0b6d162671789aa8b0f130c22b437786ee007a2c2c3b10a39001e4358d43000d160e409814c8b03103480a457f8a2a146c8b2410d821a02522bcc45f133111362bd844c8aef1784a2842bd8d9631cc36a40b9817e02e415e92ec8ae710543f9456b9e5a3d440b38f1e8ad3133404d456785b608622b2c6790609158608380ec8abb165c2cc84848487070c121455b821a0d7405f40eb81d6026a2a6c5470a9a115a2acd2d32906351a2abc5cf0cd639b42a484fc89930f2c07f42fb8992173c17d84548aab168c2d48485078b0f141c74541a22a40f407891628a7f0f24251453d8bbe258229dc5d9271d14e60b3805c8a67176462643d988020f6430d452f924a4d1c4b1450584d6122a281c1c325a513ce23d806e89c719d423b851f08b5137633a81c706c212fc22e44db95020c5c0de864529510c162f38459060a11721b8c5d929c60dc41d4444f8bca52ec260830508b109ce13993e6889b1b146bf441b88d2423a1ffc54d09050e16234880c803300642d64193832606aa1b8c3d1038d06060c0818303550afe29d82bf070a0ea2189c38f0fea0e3201bc205006d0b0609384c326ea03b42d3429f893623da03ac5bb0b7201d449c86d4843f16ec4ad41bd85ca06f2100c57b0ea506f618981ae814f06f405341f98b7624fc99184b4824b16ec172841a81ab129449f40c58a060096062812508de17240128fc30b920a347da816701aa17241468fb502ce16ec227417f99ae04da020c2e901bd009606280250b923f0a012c5c908de04942dc80250082059c2718fdd1f6a11340bf8f8b04b6127c5a4941525c622042f88d728083049401285c90b723f740208fb5089a05fc7c5825b093e14ba020c4e3024a17242dc804104b605343f88b49195901062dd822d04520c2c11781370fce1fa427185c908de049409685b9169209641c0836d00820b041d684dd06e20e9a012cd3b08de04941ff82010b76116c10f815f02ee12bc2e4802506c20a7a012c1270b923b4c2dc83cf074e10d4012804103f1087e10085bb08b6172410f851f053f0f5c7ef42758c3a135a10fc12509b6049c2e484f3043e3e2c1378fb4843f13cc09283ff097612bc0e3846f0402136c2dd845b024e17242718f8b1f6a502c27494310fe21fac11781b10fd24afc450805904560cd413a829f043e010415d84dd06fe0fdc29c44dd89c60eb41de802509b913ce09283ff097612bc0e384130b7204940bf825b07fe12ec25781c7091a049c2e493d5079e3e2c76989151f05136e2e48fdc89af23bc45a92bf1b7204dc0a683e1845e096c02c42018b9208047ee439d809a18d2100c46f024a0e741ff81270b92138c7c584d71f6a0f842dc817f04f6117c093838307020fdc1d683a70402057c03594a503f20092100c5b9074e17240bf8287024e18b425d85cb09b608044eb886908a64afc09a81b10c6a190c172842489b716ec115822f026e4b9c1868fdf0e36104c229430d8c3a22d2100c5b9074e05fc13d8287024e18b425d85cb0b9216ec4eb845309b63a5c18693f303561094100802489b7101c31a8643084a136c7ef89cd1f31135e22f81270b7616e40a38167281613a43f8822f0fd201641158381066a0eb414f83a706da010415d837100490e76092812708be17241ce846e87ff041c092439d89c63e2c76983ff1f050d6e46e940a84a316ec115822d03ea0ae41ad8258824b11bc29984e301c6141406285c907623f0c7e9844d125e3e2a071c505018a16ec2dc80e309c617242378fc31f9a3f741d8844d1f1612941ce82510ff21f9c45e83f708be116422d856d09ae16a437a84f30a72057c0bb84dd024a056229cc5bb026e04d42fb822f0362194c11582750c6914d62508840873b16ec42c87e903ee0e7223ec381091a270a092d3a10049038e282812501c603142e58fba824b1414062812501c611f47de842787622562092c45f0a0a109c0bc85bb08b21234062847d1f7a04947e344278b76116424680c50d1611f42138fbc8a0b14142e48fb48a0b1414299c5c91f991416282846f09c631a46dc85278a4e22d2282c46f04b614142dd80c51f5608b41788fb90a631874462450584b603140b385050a6614c41fac847278a0fd414845338b763ef4116822905e208bc7e78137257e18744774531a51e052c0e588a3252e16e41d8839b0bee101c6e1450584b603142e581670b763eec227c229045e4e52062c4e30ece4afc2e0846f0a0614142e4844f1f6a096c2dc85bb2872)))) (q (q (ReplayFast.packedGroup 6 0x45ec2db8871115a4a5c2e282a1201d0d8e34a861d06c617fc8c3436386c619b429f86fb1e191a562ff918a81b70c94026837b229e187434a80db22921c248a0870d1e061c3c8a28b550b551c3e24d8203110250ca386c26902e21fb2384c4972295036e8a7851522961c248a080db228a1c2e25c900681b70f249ec875e80cb533406d806527751c2633686f68d37126c4d54695809a452c8a385578b9e26fa27ec679051d10fe23d86b909fa155c21f43a78cd64d22045c08b09150c96026832512c2464a192c04d064a1a6c4b0828f0cee0e9c8c6916922fe080c3b543a7809a0a3c33b85cb0d2a25842d586de863b172c30d83a9063a0e9a2d5d4d9079616ac1d3469b809a1a6c1478675230d1a6e4b0804c864b0c949c79192864b013434a83250d351bee45a92e702ca05fc3424325a71e4da437d86df271a117c192917e8e0b25749da82828df70d8c36fd1691e221aae0b286208d3701ec34d43c591022daa136c675051d08961e286b880f71714076404d809a01ec8bc914322a609b411291730c3a23bc95f86ab22c2157c8ba46ab82ce2cac8414225a2f214548bb861d11de0c3447f92bf1b724b6c1128f090dbe1c048b7422582ca1a144638137281a096c0e5822f22c2089416693df12bd09b603d917722a601348bc861d228645c4136917302ce0c343f692e704b609a48b08aef00b109b68b886ab04da16fa355c5c322e909b6335917480f701ec355804d00f6110c136915f0206187447f92db29a641fa136c04d00f609b438286fa8e0f117c3fd47058a2a187447f92db29a64214381c61d03811c0624d94328df7423c370c4690d491b4e6ad8e3f2a5109b6369804d00f609b4370861d0a2a23fc96d94d311de228495492bf0dde0eb41bf83f72112059c09a85f70362194c84585c90c651bbe36e83a88dc346548c881670abe13aa31dc8dd056d157e3368cfe84db18ec30e88ff25b61b7c28a85b710e20fcca69830d1b7223bc95f855f1d9e059434287c127025034463826104da0bfc11e81e91c3a386499a46df90761b7624694328abf170430e85150b6e21c41f988ef257e123c4b9840707ee157c76788ff11da1a143e0938104b608bc0d88225059a4c3c380463ba32a31f48b687670ed64afc94786d50c76503236ac65d0b8205949c0814b0362072c21483bb1ab51b4e026807b08861b460f986d08383126c0e046d1a29e187447f92db29a641f203dc04d00f6465c27a915c8d8b059c2d2c8b525ce2cac846407b80f6455c2d285bf0b92456a2d2c66b22b513a60d880e392ba395c214407b809a01ec12d80e3228e462c30e86d30c3a0c3410acdb9115a234436240e3809a038c2d2825b09d2085430e91910da2460c3f886c98762200a10ac4e904b622b445a928f25ce206436482150a111b2633c8665018a16fa274c6c90c3a13a414e86dd05811b2612d86de8b4b013436440e38b4a1b542df407b809a1b8403d9147230a462c0b3830d25ce36e458280e3281a4592071c22f295e461a03dc59f00f6038c30e919102ce13a4275c4eb22d913a633c8cff2329038e45688b5251e4b9c40c80e30a1209a410ac6932516072c10a82352111038e33c85bf0cca038a03dc4e900f61bb630e919122da059c275c05d211d01ee274807b09d61b7e2db8cf10fda0fec0b38f9680f713a49ba84070dbe01ec3498f9689d3016433c85f3045e16fc376861d232213a487846ed8cca0312370c04d0dc2462c30e86ef0dd91bce1348ae3210d1bb68bd900f081a1bb2377c61d0b6e33c41fd8f948ddb01ec7ca4215842a04e4374c2cd0dcb06c40d746e18ef2187436e94968c773c540af863a8dbf09a42759375080e01ec7c946dd8cd6465236ac66b229519260e586488da71a4c8c246d198d24642284c8a322ce14248b146cf87f64f12364d497089a19ac33c833d275e0742362d28b029a1b0e0e5815f0c9354a41a6873d0dae1ab2275c26904de43a2026c04d0c923ab48ad86951d5a463412d84ea8d7f096c33b82f1045608bc27841ef87f607ba332c3fb0ee2504c4224615845e23022a8d145066b3e3c15fc3fb03d9064617880ed0cea0b0452a81f503c6024447d8360809b192419a8191009a45d20c8c191009a464a0c8c615271e064412d85c1262a45fc24d855122d106469c785c1262a0afc0e8828305760f540c882988c2b01348a543358c9231348c3804d8b823134334806f0e56083c19a8df305320b9c0d5866500b618bc0268cf90c291aee33b93208d571a94234908c8d4b1de41f5880c8d473ab48bf45518aa2422a34dd38f230d1926324869b1d5a464a34dc69b1d5a456a34dc695014a1a6c0b38ead0d3b45a413488070fc91a6e756918c8d2b3ab48a5469382ce1fb2324d38f23264e3c8ba938f0c911a460af895c8c93456c990867722d209a47cc83fb00661da40af86488d1b19742e087110e1a4ba4a94468784d21fb2342c1650fd919f61178b20815724ec05581448603172c180465983c21132180c1e10bc20c04268806b033f07640cf444daa5211346ad46578af6105a32ac45f00dd19261d6895c8c8f113467f45698126244404c42279ca213342b4857d044d14be24d852e892f173c9bc428d851a125a321c8b511de50ec97388a108be4c5c09b463f831e18ee1ea895c8c73101c54641d192ba1d541a640d781ae) (ReplayFast.packedGroup 6 0x183227fd16d27a2548c12d815f0d29041614a813f0046157c8c9855f03c2041427f4695872e423a345c3fb1241167e2478639286513fe221872111b243ba09fc0230ea2002c09f916927a2548c12d815f072e422a09fc2f1265a4b740f0806b035e06f40c6813e89470fec0d888268813201c2514359852a450c8a2802308861b443a8914a85634c84005804c852b0ac41ac9171228e167c8c284ff0811089e14a822689ff0d6427f82b08b3f1444298918a89ff2d7c8c3435986b213fc1eb917889ff0d6415884ff0b3e1a2c33886950b7d1a2e338826d19c616fa27fc3630561112e11a84a286b3008c15883590d1645848a193b3089613fc8a1435986c6008c9d9844f06b2338c34ac4bf0a1f0ec4462895707d21da21acc36306b10ac6158850f0d1b0f5c8c5450f9d5a461a25fc5c9231906de2e48459097e06da158c0230d1a1de430e85772329049628785bf050e09ec0f09523024a0ac2346c18b00463ab48ba8ead02c21a348c6437986f24f42346d17f0b0a404a0b0c68d03c20582346c2f110f64cb4182c1e102b2087610e81ae82c319d42df830509762954160945f071623ec57a83cf06c20a6c39681608cb30f5c8cb44a391de23fc95f92b711c9112e11a908283df1b1c40b40a183c2548c050864a82ab19ac0aa418b8046036c011800ba64219740c581e10d1a181c57a800b035d0586535871a81b74c84026c65927a1008e0b080db004619bc14781ef02c20134011915b22a62d7c8aa83b100de1cac22f838110964b6c251844a83df0584011866f22ae0a3c0b0804d004607bc8a9468988b21696344861283df07bc07644938762147480441ef895640247c881ef22a901360b09159004601348ad42cb8b9e2cf20b0c49302c2008c2d286950d7e0b2c8c685ad02ce1b1430e916d129e2cac84746c5a31a059c362834521151b162db8871115a4a5c8b183a78b960a8480542cb874e1afc34a85a50926058401186c5059617fe30e91948597463445688ff251e4b6c16585ff29b245b42668af121e10b2e0b39169068a3ba447792bf100e0b2a362c69522951afe0b0867d00451a7694792970e9205340a5825b039618a44db86508d2b058433980228d0f1bec788460184b60292277c2250982180431d43a78926058401185a509de451c8c2916502ce19f48c5861d074d19f6337828e89df008c27781608ce7199c147463b844a130433894bb08b211cc30b94228c3f130404294e306c252ea30bc57105791806339858f2891170e052887b04b619f22d2c02302c219cc147449382c2008c2498d310b270f5c8ca4591881a401a2a8d433211d13be338828e89271714992416182c2185ca70802287cf101c24743a791de4afc595908686c719c4990426d898219c41f394ba82c3008c0b094e122e90586136802302c2124c1d384a9231a059c8bf836307f63e62254c06f08be1a921d3c66f0b7e5384254918d02ce0e9c3b593ed09dd12a605286bf2319128e283882e8927450c352823b88be164a0b0c02302c208ea204d17b07621474807436387624f149bf8847080e228c9f794c8847753848c3416184da008c1b1816122e6102c8b0835121050586011826d06c6058433780ed29c21d241b7848d09621314231840709260b8c0e5840922fa43b453a825b014a08ea204c40911e9124e30f843306c21c52231c66f0925102e35f80a488131fc442c87e9095245fa1d3d1691d822d1a1b1d14306b3452433785bf09561542136c51100450586011807b895603b2026c5c32649008e026802300f605848ab826d22be456c8ae861d11fe4b6c1ac870122a90d6689f91590c3a23fc96d830d25ce17fc78282cb092e454411a907e84db008c026896122b50586011807b009a09b41ac915502c2456a1acc22522b50c962e585aa80f7008c026807b22ae4574031915505af126c168c929201105868af861d09460eb42c880f280f7008c03d80db87ae457a03dc07b0099008e02683250046465c8a6861d0d3a45ac06d86c5231d036e8cb916b0c3a036c8c4851502c23c4c9c6845f116105868b5919702ca18742d240dba326465c30e847b271a42343008f1281931274a194023864a013406d80230d3a0324221867b051d03262e780c906c60e9c30e81610a5e1a520b0c51502ce058c0b08e291c5a459c844917d04d222cc11a8be109360b4416b8de30812102c2318358874f45b48c1919104d2126c10181670b0622045b588ac86c7173c2d583631e1e3c541d38f068aa71874343436382ca0d8c30e855311de23fc34288a125b61bbca1983ad2785154e8b3805d21110d8e8b6863b2321032603185530192126c36f83631e151b7e0b287030d2b458c02e90848aa745b48c1826909361a5478a938d08be154c847469d864a013424b861789ea46522ffc3cb0ddd10be4b9935b0ff50d8e383938c8047036c192804d00460d8c21786ed0aaf22b4947916904d205340b3918c885f01341b184fd230d0b0e33c825b00b2526412c836d085e0b0c5a54363809a0c9406d8023092e0d8c8c5918522ca0e9e30e81670d0d0d8e2ab804c80470d8c1d3802307b61b7a011c5ff0d3a0c346dc85c50dbe45a4134814d02be185c4bf80228d3b45b478a826907b6423c3488b32874f0e9c8c591650c3a1bca34ac16509d517fe0b2869c86c71a5430e83630bfe)) (q (ReplayFast.packedGroup 6 0x19dc178820f219916ce46a85b28d0f099c49f467d80920ee40b88659a3321d9a308c5d90d75182e283834a8bff4934698924e8b0709bc25285828b5b0d74088459184ce062a2abc06f045e4ef204bc0ef012d154e0a3802d096e4372284c3ad0bf113f627987be89e350bc9a393ea89d72034a01886e89af48c488b826f166112de2ee869c892f12dc05a810c8927117c4c443f584de24fa150c0230812012c0a784930542451c38583f489270a848c585dd232e126c494901685430a84249861d092e059c47792bf078a22b494785bd0fda503412d843f15de08a224bc5df22f9124e2ef918288f317742f0915c87eb17748a643c58bba177c8c042d78bbe45ba150c5df228908ee2ef917a829f012c011814f0b26080c2ee85e105ae4572101c5e122ad053e1fa80230096053c11d82a108f2124c24b85dd02ce13c424d820304d20f142c1449782ce22b41a282030bba4232249c04b0046053c1fa823b054211e40b385bd0bba4624134940d0fde4adc54982cd041e461a23cd1650bba11e48b542a187ea008c025814f0476059c2de843f09b617748c0917f281a1fbc95b82a1258510fe2ef91628477451c8a085dd0bc2177c8a6913f228a080c440823b285d0fd60a784090046452404591670bba463c134818b21110b0e372813485430b34107414f89b6053c02580230bc2455c8aa90090bba0a548ae414f89b6012c20480230542102c8c2917d0bba463c24d82f1014a096c808829f029e215a150c04b004616f4178820f2295053e2de92db11bd012e02585dd0045012e011804b029e1de430e85e122bd053e025865900960e5c150814f02ce0b0c30e84ea8587102402583970542053c26d8493058613d48cb42c382ce0b0c8bc855322c10b0e0b383f500ba09a424b8692829f0a841cb804b0812008c2de814f087e465430e830d0d0e36e41618c68829f136c1cb82a102ce012c20480230b7a135c30e9197230645e41d884fd02264aec8788847232a053c0db44d782ce135a150c4db228a012c8a7861d072e008c2dc8509228622bc2db886d10b20a8480345098c3a164226dc5df0045124e21f8556872f012c20483d72321012e011804b066a0e5c2f0915309e6456a1cbc5e10926164a19ac0230bba012c0118409066a136c1cb81670a1213c402e8269029a1fbc95b9289210613cc4034509a2c200ec8b4439780461024025833509b6177c1fa850902ce0e5c349814d0b5a1fc436491808b5b059ca0687f110b21fa466790848a1309a4278c35121190fd68b591630a120fd226dc87b045e028c12d84f106690e0e117825b09e1012e01184090116008c2048335009645cc2ee9089231e031c1a79166818f21ec01d84da8097012c045c5e122b1012e2ee85df22fa0cd42dc918f0096459c13480c701164222063c72b00de117c063908880970bc4051887b04b608bc8088f97081a0fec025848d2892068422f8507157a0e0a19ac335228600ec8a543358bba452419a91410bbe45142d685e1227d16b68a683b104d216b4045907c8b5b182c03745918b2210ea19ac5bd05e221ec2ef9145066a450c01d8a81037a0c5c32287168b2717842ef915489fb0ec40b384d70bf2200c45e44098baa008a1d3c16528190d3e134818b846a122a063c2350e3d012e2068a750096072c3728138808327545614023804601041a7818b074e031c2ff88c4874f16b40c5c409074e0d3c011818b0c22548c9e8815f04b60e5c3bc84978c3a423a0c5c40903160d3c02083010045055e0d281568813008c020834f074e062c21f914b081218749e8825b0116423a204c211081108060f081df15d251ac0ec820129890e9e1a7804109fa125c8b691630c3a22b4457929710da0e9a24bc34f0082125c2c944fd83160d3c27e91410a6245b227ec02300820d3c27e830186024f4227ec4fd0081194e1eb916c8c730a2c9e84611a29e45348a290070972451a269c4a512510d3e020867d069d12fe1dc851c869f0d3c02084bf12c2134a2c0c85910e20a82269d193230e45fc14a9012897f01041bd8bb301d911e624d892920150d3e020867d0082008c031837b176607842d58ae9037e19840ec81af0e9a11e43184295893624a2099c677051d04160bb8344819319d4160404180460a542218105008203240239179026645bc30290eb093a134c806413389fe45e2064c041020a0a5401180c922de1814875849d0b0103263378bb3069d010614a84bf0082041401181e10266243c96d86110192149e00085268c23078430893d08193464406490ec8c231704a94865d1ab61af430884070d2912fe0118105097e01022a8c4070c1912fe288874903c2548c30682e302be101c32993b327f212fa020c023052a0414020855129c245fa2a8c44316be465439084ff8c3a13fa020c6a30046041414a844327661d2419893d103b20102082c295020a15448bb849b0b0324a480645518c7215448cb85150c3a16044934551893624a42a8861d202d154624d85b71172221c23485508c73008c31c8f9b00160fec0f6918e8d2b0eb44ab4639893624a400590110c722212182c2f1265a0c1496e463988be01bc809435985d21092082c29506b204148b786a3230623c43fd44ff924e18e44d543e78c3a04fe24785b7080e221c36e945a820b0a5409f8023020a13fc9e884d107ce) (q (ReplayFast.packedGroup 6 0x73c494848d08ba148428f845908be243c3d2810d0dea137410d819d06a20f64862421ba1ba086c7ec41f58cea24a4246845d0a0e10343b5928f042209a4634848b046a1efc01d8f8103ea43020e7c76b251e19d40e681cf05a6047c1fe8af106a241d208fc11f0982178ca6c43fd8cea44a434387490bba366c24694c124c90b4e3b5928f05a60dae578835120f10b4e93391370bbe1a1c130c48d0821073e0e6816904c20d440e790ce84c3073c93341cd8ed64a3c1088269281a122c0b382350f7e0b3c86541699b36131474181690c25009e012802705220e24206867529ca243c3b587771252147443987c30fce123426f83ad08ba141c1f7847107ee108c169861b251e486c858842b1f7639c40b38c6911ea4b8490f83fd026a0ca413081cd05f214d2169c3b107f63f02148c385004907d61fd852b07de1234434845925524f020cec40d0521009e012838f004e06740e7876b251e19d40fa8167272a0b4c2f1861f023d0b4e33a930d14aa041c25d83cf0a3e0b4c09e940b247507d688c81f5007648d20fac11f246e0fd424681072619073e2ef80c8833b009433a814710f60bc405282b9016702cc0ce81f506be1eb4093419d89562072093c19d169502ce0938952804f0e3c0128385244a059c73b8e730cea1bc43b58777272a4a3c3f388f5029a04d47de81cb039e073412d82a5036206d441b81af12020b34a4780b3222a1504137836b24521d04013874905c622ec4cf40b3845e19d4049809b033602cc2628eb714fd0e1643d80a505e21dac9478384823f52ec26083d3023e11621dac95314aa041c25d83ce871f00941c4c675292d0e0e20692f0862b178c4a140738bbe250a012c025062a01cc1da903f121e1dac95b838320c2177434e816719ba41721c1d2c3059a00a482f407380e600941c9876b12524a3c2468cdd0bba1d24314861304b64a2c0e582e30ca210cc00284170ade20ba095c5810b6d01ce1da8025062a1dac9478383071204ac0398669281a059c9384389a4e648c41a890d68257009418a876b251e0e0c48792b700e64b0ca0682cd02ce083c9384073804a0c541da876b251e0e0c28e83ad1252123448787af0f4a135c9168c690762096c90c80990b960e3c85a812b013a117c03943838a3a0eb43b5840d292e16ec33485d507262574141865d05921bac9dc842127110c56012838307120c543b5899908be01bc235c5dd0d3a0fae0b39064862b243c3e183150eee1fc43f394e51112145c34d90671b96059c2058c6911ea4e5409a904504ba098c0f482330426225c4818837019e1254a15438999ba145c34d899908be01bc8354383804a00043b5885b10e60e0c206829f0a3a145c06583ad07de0fdc1f5845f06fa11ac03783890bba1a740b39252885710ac90d446b80de49641c4c5cb071110ae0b384b687070094000887310b6103414f851d0a2e032c1d683ef07ee0fac22f837d19ba0e0a1d3c5c507110e0e2e0806f07124962065c5171279030e2ef828e804b030c01280cb08560ccc16783830b961ddc3f8922f0bbe16ac1d3940d24ed0e9e0a381650ad50e0e199831d8bb2197403240cb9f96032c91187670f464984037845f04364322065c5cb0cee519c065925e830f102c82a40c3804a172c3bb87f107060ccc215818701860c744cc845f27160e9c0b38351281a43821d3d27d074e3d5a18ec1870a2e1ddc45e87f1246a48ec2ef81671356053435385090639061e4cc845f030d10ae2e589528783059c300814c87071ddc3f885cb07060ed4061922724ca366c0b3940d24d50ed63bb87f10cee0bc4052822b070b096c117928b1266072c37243838eee1fc42e586d90706266422f938d00de489c93583a71e990e0e2e59466805319a41074025804a00a492082cf249900a6012802901863f22014c02500524124167904e805300941c18385018600a4861925306a24872014c00110e6030c28b876b0eea243c96d87c30b821b644cc8903091a00a401585b111b24312014c83b0bb2229c1d580eb080e03bc01483ee870b1844057840b24a50e0e4cc845f00de491207bd4770f1a51fa065c2f1014a0e0c11540af8cee183a012c0af0eee1d9c3f392a901ee00940658f7f1f7e08d41a88b2b12663f440dfc15f09d1032e1fd8769075a000443980cb0d460fba065c3fb101a117c3b487670f1e1ddc3f385130a1a06fc0688031023a10ac03784e51d6a0ed444f869f019506fe03790d4804b02bc108802501220bc407483c682c7180401940f7921e4b6c057851701ee534c1678f8281ef0004439890f25b61ddc2c540e985e206fc0ed81ae8197268c58283c0818715e403740af8186145c7e583fb015e4982061c7670f460e14061823501961b847e540cba59a117c234806f24c1030e7be83fb219a02be32a880c804b1a5433b8025015e0bc41078f6e815f1d9c3d186770a0e202416680e9045e4b34107879a804b19dc37880af004a4c32057c90f0f861d9c3d185070b62034440480cb059a03dc074822f134624cc9ca92cd00e206d40b1846b018602ba34ac00110e6141c34a8f7f07f61da41f783ad0d47101c9fb46958cee1a54178820f1f051a560008873121e4b6c3bb85070b170fec3b483ef075a101c9f2858a870b1a547de922321660fec1c24695921e4b6c34a94d30cee0bc410792608d2b) (ReplayFast.packedGroup 6 0xb042f5815485830b0403191de878f0b040aa85c70bb22dcc8f5861d0d163eaa160c15527d205542e385d901da0b041e3800110e617642058a8926ea0f242039153139a47da205c06322090f1e16081550002213c43985d903860f1c20591111f722a241fd8dec881707f41f5c3f708510b061f5806323ee40b4160915287d70d8c48792b7000221cc3b581550bb20f1c1f590391ece0ff61fd81fc87d70fac160921487d709ac9fe8c5f07bf0b3440f43c7a2be3e441e1c61d0d1505562f4853302a90f062e985588017176c00540a18bb602821cbc66f0b1d01d62e08074871f02441e342d38b2e0b4a1c4c5db0a210e1623984e086df1724a2e436b8ce210621b1c5d706c50c3e218830e83fb18740fe4007825a001a1abc5730bbe0ea4a91820100360432183c5df27a2134430642c584b6089616d8d2b139905560aa822500cb0d5c2ec853f00c908961e485c50cc64d8425d845482ab055426185d90756101c2fa82c5072e02049094155844a0b140aa9034844b0b141128155242508961628225072e0b6c4a581552219062e135818a844b187411282c523be0e5c28d800110e60fcc7d542c58bb207849e8844f09a254a2160c2db1295089633c8307024a0e5c1b591f10bbe0b0431d82250b7e0b14166825086d7483c30e867900ba3eca092c6790bce113c09243538cf2525a183c5d917d10b4e2a4845300a50b1688590331296483a148c23521c5095e2ef93dc841f001c10782cf239d083e003820f2372470c810840d26fe08f61fd8fa2841f001c10791ad2386001c72386f1047a4744810840d04d2243c02b89570eee24a495b88d50fe21284961940d02d617c405bc0b70d5908f61bd800718ba366a107c37b000e317400391c307be474411e90fb0cee001c05282f12042096c28e83ad077200cc78f815f041e17f211ec007094a24a481041f988be11fa016c02d0fd907d604f800c839f118ca5e41cd88be532a0dfc8b126b61dc20dcc48926b626620dbc23d1bba376499a419d8a2e053a0c3cd4d03a9058e4bf834c81cb42e4234922e816700044278933037e4e5202ec00110e60fec1f994131019011624d849d224900f628b8854804f12744944025839623749454015881a1a94000851d125221cc1be8444800f053c003803d002a0094148838f0eee1dac3f8805d008a00ec2358026808b01147fe405d8eee1fc405987e700ba23e4582906480bb000442787770fce01bc22f8381101a0ec41fb9041022a08d4a58403d800e0394012838f007a05a402e803b11f2058c0c3906706a241120c3c0572085058e7f480571fe5053633a85cb07b2138c00e847309b901767f5903b069e414201ec0250cea00f4262836e807b009400387770fce00f447c8b0500b9039601280e5000e0e3c33a840b00ba413408fc0c7051d0176832803d8cea16542e481b70e56117c23a880d09ba0fdc1834015800e009401e8014808b40ec578904c807b00f40b28003008a01742e187770fce1fc40598b2b02ca1dac3c59043029a3fec82084c11a461ae481d40b39fc63fa45788fee80bb19d494984c30a42116408680d31ad60d74a2c40458a6600f67f687770fe2011482a83c106a240f200ac007004a005476f8ed5007a3b742998a871dc62d3c76b825700ba3b9201ec40b0a663b8a013d001029a0fac7604015800e009433a8147004e00f40598163023e013c1e5829d029a00ec12a88f9099211dc23980e70dce0ddc45d8ff1030e03445648ac515ae2b54134825d0029058e81e8fed20aa059c5a78fff00ba05a482c40b38b8a10b2013c03d000e009433a80b302c6047c0ce88f9004e4004408814c833b001c1678162830f3db45a78f6282c740f47f6835120a9053682290411ff604de0b3835a8167001c0128533008b3a6c82b403d800e00940a3838f030e029443d82b905e219d405940278cea4a4c2618521092e23ca003c38f004e009433a814700021dac3bb885b251e1f9c003803d081a07d447b8951091a116422f8045005a154c0a681370772096c314891e807b1dac9478675039a00f40b2816315e20d440ce85df05820b3c83b419da19a549c86741638eee1f9c33a81630bbe16fc5958b5882c72cac865403d839a1dac947803d15e20d447788ee704ae3bda01ec6751e963d642f184c10b7e002622c85a50b1d001e3b5928f0002216c1c78027004a001c1c9840d12a200240b2894513460534117825b1d8e13f44414009800221cc206867510b623dc246845d0a0e0fbc1fb8951075a0e4c1c28f3d0c360b12003c76b251e0e3c0128675033a058c0dc93bf04b6073c68386750bbe0b043b5928f277e2b1c0038411091a00f41678008839f1ddc3f38ea703621dac94788f503962b1c117878b033606bc265921728ee3ef20dcd2250bbe11bc076416382ca058a0cec76b251e0e3c01380250cea067479c8f3d0bbe059c07682c1029a3bec13784ab1e8106761c78027004a52442058f4b12a6139c0dc89530bbe19d427784c10d1206720dcceff0cea051c7ac826f07ea07e424682cd08b21634128419d8cea13041e1835308b103063a485dd03720b8a013c027004a0e240e78929091a07d410d819c808b1ddc3f3876b0eea243c95b87a5046a2cac03b848b043203040a48044843719d41b7419d8ed64a3c0ce836b21ba164489b419d8cea))))) (q (q (q (ReplayFast.packedGroup 6 0x9e4208944a8583177c14d8272855b177c1568ead23790ab600382ad059e47ca13dc27300120b048e6820f233e179c4e881df065a0024107827b233d08f611e891a858309cc167800700124814156c5df053727440ef832d04f70784174845a84eb21c41f74273859e09d4139827b2236145c46c923a84f7020c28b90fd0bbe001c88693d103c21dcc12d8af502be3e2c14d821507f61d3c438855107dd09ce1678009245e00248988009239e0024003927704d609cc9024275859e487413a91230a2e413c1b2925884eb002492642738eee07843b9826f82be0852136d111122a42ba082c105215902366ad808d052d09868558235234509461fd8d7b07e508fe1fd82de847325c496142158fce205c09a86e91525055640c8a92826f112c7f5410785b62cd2064c93f1d461dba042c1a10bde5122032c61d00c901ee43881fc80cb0b6c95c404f81e20b6c28d8b368013177c032807b028e173498680ed0cd604dc02780090bbe01942e680ed261a19ac80084c30472538c04285730219002603280090bbe0322004c21500ca002403d804f00ca041c0aa9044845b0b3449d4215809e01ec03287790c3a041c82340098cea1824004418784d2050e2e682168187050c3fb8144809f013c33a80c300c9013e2ef8065009e032633c9438809f0dac032823f030e177c064806500f6085426194e3151202142b9804f021b0434280827100360f9210ac147223a085409b9112842b1874457886d21d207f41fd8f888323070c1dd9478830f177c064807b00ca06442e687790c3a061c2618573009e05bc92e41eb80ae503411784808323177c3bc861d030e2a241d6876907f6173410b82691fc1061e30e85cd227a05be134821681930dac03d80650192041c2ef8147083a04dc90f815591ba055209bc1c30b9a177c28185ab00c609cc18c41078b9a04da064c36b00ca032403d8107000221cc3bb816f247e0ff47e2416f8fe20556312940a820f194c064c07b00ca0324343848d020e04de408822f081d032603d80650bbe1734408822f0eee1fc4064919707863e6a064cb712815019603285df00f603240a3853300120642064c0650bbe032403d8007026e3fdc076901b02aa12ac8134155800e36c46d68e4f00ae3b0440a81eb06460bdc1568186826f01942ef807b028e0554004819102aa019409b80098bbe03b433a84c1001104de03d80650bbe032400381371d5a43f209bc07b00ca001c19a8137091a1a1c1fa91b282ab14cc03241378bbe1582032c36b00ca177c2af8137204a04dc83580650bbe19e4147813700f6055403285df0be605bc7fe9053209a09bc0eec61d0d2505be09b807b02aa01942ef85f30cf205bc802861d0cca3d8a0b7c26f00020c343bb90690fe231a209bc13700ca05662ef855e826f04dc0ac83d723b9056609b80650bbe17cc03d816f07ae440209bc0650bbe17cc0aa807b026e056489b913d02ce09d20acc6790096056412d8229045a08bc16693951296059c940413780ca04dc03d416f84de05662ef86790096098449f41378bbe17cc33c930d08de059c09b8275227505561a98065878e0192092c46f0b7d01962ef826d00ca049403d8155098615cc0278445058248720aac15507ae46d20aac15502ce1de430e911d06b648fa0aac3d724710496032807b024a130c2b9804f15120eb40aa87790c3a47047d483fb0ed105563bc861d24fe0d44871412580f604940ac8778824b1ddc3f887790c3a476c578927e80cb0d8c0328085a6ea229c26185c10cba111c2a68429275618bc18d896f0b0d019603d865d00ca02140aa90f5223a18740b78efb07aa0494382416f916a36e497386d482ab021403d913904d205540acc61d2275055610a88b48173057c324928a810b021403d87790c3a48fc3bb87f111ae09bc9b786c32815021603d87770fe2099c760928b02be072c4ae834d2a52356c1e886eb082a0d743a9404f8986013c042810d017216b405f41258b421664257837080f701ec12881250bce157a092c25100f619e42f3832104f60a1c2b284af0be6113c0aa8125262a0da41c2815906ce0b9c74b872f071e147c1da816e82b319e42f3832104f60a1c2b284af03560964326866103ba142c209844702b20b4c680839c870b4b1c2fd412584a2049403d416fa9da05ba196c1ab03ba1092128c36b0816177c756807b0816177c2f993150cf20bc4a1c825082df150c9ea84af088d05861fd832c80f701ec0b7816109564eca0b0c07b02de05842f3841886d303b41038107070a0da222ec26b127d05860b7807b0bce05540b0416f80f6179c136816e86f30de43b9416f80f602ac0b7442b87f651fa055c5cd0386078405593d082df01ec0aa842b0cd605ba215c42b08ab1de4222c61d247910ae3bc861d085644ec261835688574a0c282829123b50e5e338839708b1030e2ef943880f7030c03d85df083319d4a1c40c3818601ea160c5b70fd22a249ba83ad080e0e042f28926847f17442ef89be8187177c20e82c080f7102c06185e300f5030e20582cf081608fc33a80c323e508fe20584190cea08fa211c2cf2345106620c82cf081510668f3840b083212342619211221a09ac49f814e883319d422c845f101a10461fd8fb488170b041e3c66b0b924c32160c3d7242505560aa93e902aa171c2ec80ed078e) (ReplayFast.packedGroup 6 0x36c1c98103002e467c7968fb120620fec00486db01ee209c3bc8769109e480c0d8861d075a1764990920907520a0c3348cdd26ae038a00bc009003e005c78f8fa307f6002436d8873109e07f4a3f91d30016473200bc5e70012005c0648f6b05ea0ac482e40c980123b8200bc5e7001205bc36386db0fce205c3b58767109e23943c5878f046a061c23785bf032e0fec024854b257a203401883ad025e03642a193d5001a005c24684070191065e2f380091fa23f4c756804c830f1dac3c594771efd05be2f3800902de0ac47a8416f8bce00242f493d103c223ec5748f5328fa0764756864681b7007c0048f4523de46e40b780092496179c9268b4d26ba036a0b7c1770d8e4f440f0825b0429007e0b781870ba616ac067801f072610fa0b7c01f019e061c0b79161019e007c1c98f9307f625cc8b6843f1a5e45a20b7c00922c9043621f8022819f033c0c3810d003e174c2d5839302de0f120c3c01f09b5061600483930476008a086c0cf003e04342e985ab0726164a086c393003e040e2c98022819f033c081801f021a05563bc86a50c3a106a086c009003e1a32067c10302aa043400f80cf0d4a11a46b4908a819f00241c9823b019e4c940fd821682ab0434003801f0541040e086801f072605540968b5504e2085c12d826704d243ac8bb810302a1055616b8022821b05540c2810d003e3e441fd800922ae0e4c4b9915f0b264d748ad418582aa007c8a9416188d21fea094c51507f609449ed812882ab179c00f810d030a008a086c01f019d040e00d9464819f16e42e68022819b08bc281401f803e177c1924073841e001c8e6404f88d21ec200fc01f009e01cc06685df0012250c30e80cf01cb3f0c07286ae819f145c6b480ce819b013c00f80730bbe250c30e92211a5e4872039c04f00121de430e9233059e48ba027c01f032e03340818083009e178c1e9896b062a187453984c7079e168c89d8151099a0432027c01f02061be4066804f00e605540b0814304d24a720b0c5cd0df24c342ef822f0a2e092c126868105fa042448b81ab12760fdc19d82cd0ca208642038275102d055628b815500123ed41fd82892895055630e822f1ad242bc23487a91f71041e03781cd0051040e00f804f019a040c2f1896b020e1874539925a820f007c02780cd062a040e08180730c3a041c6b4818724b9041e0c392588207177c039861d23ee34bc8f940cd803e002402780cd0bc60f4c26383cf0b4625ac37c822f0206041c831410380121be411785e312d6065c08187790c3a050c133913525be04340a841038012482408182db0ace205c3e28871266227347579108819b007c004804f0bbe1de430e8155019a09a493d8d2f24ed05562e68217019b0024047d20900eb0b3c902404f803e17340c2401f801201d4047804f074a007c06682a7019f000444494d32179033600491e309ea48ca00fc075009e023c066801f0bce0b04a93923c803f01d4047804f019a179c16080cd0bce411c91f8307003e101c88e849f0191033600492330c3a05847df404f811e01d4066804f019e178c16085e30dc2538487140cf80ea033402782a7011e01d4066804f019e2664234909e819f013c28b80cf07f220ea067c0cf0eee1fc437090e5281a059c86f40cf9f720feca25806588d242ba027c009019e07cc8cf902123a64db402790fb00ca09ec8e840cf819e14c42f1800929c249e2067c5310012482493d8057046a4362066c08f00ea179c12b8517010603340678227220218741698f84819f01d40478257019a020c2f38155003e4402066c0830a2e179c0a382930d42089c187861d05b6387c9ee83ad0f8e206412880cd019e159c5498233046a08c4195830904ee23ac414846529350c3e5af913a85a74c1c12842938bce0b040418517003e4f440f08773060e3e3412d815f080e0fec13a821484af002412b827387ae418a12bc009017a07cc8e982db04ae089c1a542578012474c8e88273003e43ea05ed3d103c21dcc12d815f0eee0852047c00900ea02f4047829304ae4884153c61d00e5095e14982a72382466c30e8257237e178c36d93dc84af0b6c30e92c31032095a153c293054e0c5430e91f705a6495c41d83d5292e1ad414142d386a2431a153c293054e187492e91f704d226ac019848d02ce20ec92b42a780e60a4e0049251209648648f7861d00ca493c027912104f71e54728404f84ce013a047c00900ea02f413d808f052613fc91042938bce0a4c8298155a7a2187416d825b02aa4f72149c2270bce00049ee861d224e4f440f080f104b60a4c2128b37038a13b2047c07504f6179c04782c12441023e2f38009017a007c16982a720a22f9c829401f8bce18fc9e881e1061e134432588bb06ae023c00f430f860e0c3c1ab42d3a24e0b0630e8942854f03c4153925d1676013a13dc00907ae4942139c26b009d01d6139827b1b360f4c3a4851707f201d213cc2ef04f10ab6a93910c84f709cc33785e3264209cc1e9800904f64734107919f044e366c2638331079e0b34396860b105d09ee13983d30012001c6cd84c70e920cc41e782cd0e5a20bc283827b206212d488484cd00e909ee2f18a6b04f307841ac427384f20f5413988a71d361c1213cc27304f609e42ef82ad1d5a3e9c94386ae84f309ec13982c1000e0ab428b82cf0012)) (q (ReplayFast.packedGroup 6 0x458c911922b1f7a187428c9227009e187428c818680bf017c05e803d208e1874004813f207d017e02f81250476002405e861d0bce3efc031868b04f50366444884f1515017e092823b003e002405e8f3b245a00f47df804901b248641808e430ee60c0c08682270afe017c4ce80f1222d08ee1f38125807a08ec2f485e7009a049211dc03d017a48e400f8f431f8e42f40248177001248cc487808f158e1dac96d83ad0f16150c006848d25b108160f093d10ee6096c13740ad888e0ad2050c18f03a2506a047c0490cb100f601e808f014202b2067c1c501bd02b690b922700de117c3578fbc814300f40478185244d023e01e808f0142179c8218d2526b90286005801f0012028490c8265245a3cec06c8fbe8143007c050810d003e179c72181e1071602b42f3854304762462056c48d1539023e00f808e80330cdc00c4055893e117201ec055015a033c2f0803d238651448e3403da28a00f484a419f8cea048e2f0828e819f02b42f08961238d02b605685e70012099406781e127a21dcc133825b0c560b340d7820515d214ec083c8211331015608380cf028e028402a41078246041a0c2c5e112c1048e2f0837912c2048a083c107030a3df2083c19f05ae0b4c85f814f046a490428b810685a7053c16983fb2192145c32a944a85af066c866924524c211a43d4814e833f15dc0cf42d3846a19543d4419f83360de2050c66f0e9207843b980a1033d087e0048a770c0e27cc10f93c68583149c8d742b187f64e8a153c665242d0a4e2f080ec84f7005c90c4277866e04d207ec66900de1cac07e83a2803304d400c813884eb511c9ee42678bc2008a132c0172359013e02792168407080c01140f3877203ca131c5a30b52121212fc5e70609097600087ba807b00f48db42578336015a128c06f238d092e28b88088477140404a423389f61b2a118c9292646249a075c5990aea15f4075421790b621cc4278398842b176c626405380a651ec0d042138a2e1a6a054c4c50151083e2e593b2841701243c2876a83df14643b240f588e603d20ebc88909e1073628c869a832f0ee4496416f8ece24b4954847c820b14540cb402d805a018c08241318002222443983c926c24e14246840702dd041602a80070ef21874082928106a24392082c61d0d56001c10880cf1eb6059c3104055805a018c0988055020a18743714105839a04c402a8105241901562f3802d0422033c004805506010736098802d0422033c79985e7039a187402a8f60839b04c410880cf1e66179c2258ef6826300b403181d7039a04c400b81ef046a2b1c907861d03f714542ef819683e3187481c41ef8002075c0e6830d215d075e0e6802d00120c020e6c1d7039a04c401681ef0a760c720f7c235158e14f490541d7839a00b429e90aa839b00b403185e7005a08440678054830f173c0df416f88920fc422f83f7074d04c60168211019e00240b781310c3a3cd40318300826305bc00b8211019e16dc47f88ef0f4e221c95b88ed257e061c11a834516ce16bc10c813902be096c12f826503e20be41058d591e6a4d4c3fd94330262119c35487290df9061e00b8211019e16dc4438eed0b3e3be20b7c02d02de08440678185059e3cc20c2c23506f105be10880cf1dda0844056c0cf011f179c03180558b9616fc0f0877315d208140ec8711035d00b60478007002e0e4c0b7802d00aa1b8487286a508c21b840b2861d0a2a23bc34285b711fe231c3c492bf04c6099c12e888711da1f049c094330466084c0f4895f0dfe158c25688930f7a3284056811d0019015610880cf0dc23bda016c6ab002e00b40038211019e231430e8f5f00aa1022016c6ab04d2001c0a380170422033c3708ef90c3a00b20b7c08f000e05bc92e861d0422033c7a38165068a43120b7c08f0d56023c10880cf000e0f5c7a4408f82de02f40478017030e061430e86e1215d061e0b78211019e02f4047853b1e6240d42f4846f1f6a0f3425180f682df02f40478017030e05bc8fb41978b12249a0b7c61d02dd061e29d91f280ab00044398517285a12343f9857306e2101c02a83f707dd061600b816f8bb2250c20440b984d6248a047c0bd017205bc0478001061a483c167920a82df02f42ef8001061a47cc75691f68173084406780bd002e3ca43708eec811f1b1c56380010ece1f9c45e8233109e1e240bb83bd1d4e51fc00885f703ae1ff436040178012023c00b91d1017234c48e740b98012023c00b91d10422033c78f80b9239a01cc0b891d326da16dc3f6887104ce43ec7288407139a061200bc0090422033c0478f1f0172005c0318269239a01cc0b8936d0fd902e6004808f233e002404780170bce1de49b68961239d005e004808f01920024047801701b61ddc3f888d719ba002404791d104d202e4a0640db80e603269b68778811f05bc06d808f000e17642f480090eee1f9c3f880c902ca50340c381350362065c30e812524f6199c93c41978bb20fac4904187801217fa064c1470422033c0048531019105be031808e81ef19741ba842881b7023c0318016811f002406d808f000e038e1eb927481b7023c00380090ef20d4430e90d8811f036c00486db061a023a06dc211019e179c0f0877327a22ba412d8205035e0b340f78a9281b30fec07b40178422005a064cf2d000e3d5200bc009003e) (q (ReplayFast.packedGroup 6 0x43d201cc07b00fa001401c803d03c23d9413383fb0142093c81183b106fe212443681fd019e40a2050c07d000a00e41fd803d10ca3b6203dc005007201ec810407d800a00e480e807b204200e4002819f0eee0284814407b800a00e401e8267112e145c7fb869b119d00e61338039007a001403e867101be01ec36d8873031204fc1b180bf23ad01f603e81e101be1b4c9e8407d84ce037c03d803d000a1ddc36d881710e6062403e8fa9057e475a0c4c0bf238100e601e800501be06248e9840d007106260c786050312037c002803d04ce020c2209100831f037c01e800504ce07cc36d869b10e602fc8ee4189800a037c03d803d237204de22091c081bf04dc10a807b026e00f400280df0cea1b6c42d8873109e04fc2068399019e3c8209fc84f10b6129a06fc03d000a033c06f4137827e00f4002807b026e46e436d885b0b82197420685e10a3a2b0c1d694631e3d04fe09f8015007904fe01e800500f604dc000885b053e0e248df4137827e01ec01e800504ce1b6c44481370bc246e45b4829b21ed04fe01e807b000a037c09bc0150a4e473206fd1bb097e3c6a03dc00500f6063c01d813723b501ee002818f027e00f49e8877304ce07cc12d818900f61814206822523a64bcc8ee407b83e6172c9e8825b03c207dc06f81c5035e0b341888b37152618dc078881707ee01ec88041f783c217849e8825b03e629dc1a0860d080e08948e983832201063e0c7803d0bc2172c0768d9b07b206141c981e104f24f4414d8a77035e0d04303860d0c4e105c2ae8618831f063c0fb81230b9604fca5e85e1009a08020fbc18f027e172c09194bd0bc20784026838a831f067c09f4187a3ba08c487f413f800a04fc0c78f1f1f4600f420680050bc2082c4a281cb239a061c091418f807a103400285e1091e3ea4792820b128a475c09181cb030f11340ae413f807a10340028393027e3c7c7d1820b128a072c8e689a11ab654a42008656827f00f43b59297053e00140c2820f23b104de3bb80a1902e01f69e8826704b63afa01cd3d1058a099a005c40d13a5001609f800b000a411c03e903b0c3a16dc43882670c3a146c1f98f68800b00f4002800b007204fc03e81370bc2514405082050fd2061a09bd0530bc2187409b413f8bc200143b981e104f2057c05ec1af036209da01cc13f0016001401e80bd007217843b981e104f2057c0c781af208206c41588f6883af187480241879ede1b3c832413f801601f4002803d207640340c3905305b604fc9e84187a096178414d88971ff904f621d8fc0801704f405e8005007a15dc05081870016099a067c5e101da1dcc0f093d1053609e40c4821f019e06ba005c00110e61ddc3f385e10ee607840af800a830f001409e807d017a00f48b0857701421784000892910e6123405f9221072e487c252829b222504f605e803d00fa00141338001027a000443987770fce17843b981e102be063c005c135036206bc13c850f001504f642d92190442145c1c1823a8143525c0c7941b01421adc1a640d58002213c23783b103ee24b203ec07d017a172c06a903f0bc203b401c40d5807a001405e807d04ce1de444b861d1ff6411c2f0829a811300040eb407d817a01f42e585770526115203ec03d017a099c04481852a4e0e9406a9233081a01f206ac69b000221cc0c34089800a178414785cb017a00f404480d5246604ae30e812a81ab4f4412d85e10536083c88b80d5246102263b9815f27a2096c0f085e10eee1dac9ca87e70f5604d404481b1035e09e433d8605027908ee302911283af216c0eb4231893a1f7a113c40d0461085ea4b9068830f02fc91f400b817e48e2002c267000a00f405e800b27e240ec3b483fb1ed1002e05e803d001640fc0cf803987ae411a005c517112e1a6c7fd86052089001605e803d001600e4002800110b621cc20680bf030e251456192211d36486a0c3c00110e602fc0c340058726000442d8873017e085c1138605000a447491983a50ec900160f085e10cd21d24171860d0866105c2b78209105e0aa400286ca844f10345618221a4320a7c90f4217881a00044398f3b1e6e145c4ab83ef06fa1a9201cc03b0002216c439840d017e00e44a28185246648e414f85db29c248fa01cc1851e85002e01e80bd001600e40008873081a02fc0c38221042e4882110c40d128a0004427887310b60e6410a921a830f3cdc7a1829308da0fec7684039801602f401e800110e600e420680bf128a17841478675009a48e201cc00110e602fc0cf8f42801702f401e800110e600e40c3840d017e2514919800b2459061e01e80bd000200e4000887310b6103414f80bf128a48ec91e8cdd246900e6439885b1e760a7c05f88971e823d0c01c8efa827f1ddca1f412587d2255a07dc40d000221cc4cc851708be0fbc55b851c817f10344e6405f872644dc78080fb1289013e0ae8569077e02fc2cc84f7044100f602f804f007a472c8a2851b23560b6c84a88091f4104361e680f680db100c056405f809e002402f91ad007a0f9c8da405f803e017c30e80170bce4f4412d827504cd017e01e804f20523ea484f8f2500921ddc3b588170f16005c3b993d102be096c133800d251201b44cc404f80be02f4027803d1f7a48ac30e877302be0434335803b054d04360cd9394809f017c05e90b3007a) (ReplayFast.packedGroup 6 0x14e02f8053081a07cc979405f802a0b2c09b403f803a473c01f8015237900fe00e91cf00be03ec0a7401187b61a42006c48d04b61d9c3c489132612012400683950022003c0a4809d012e00fa006c25b0ece1e24024820b083e0524077944d0019017e00e805f081a01e400a813680f346e49b6823c80bf017c206848f000a469c07d82a080d71ddc3f8806b080e0a5c6ad86b303964fd41a6406b8ed619742ee8957075a4ee414181cb0d6654a202fc01d004b4db4012405388824772012c1f312790076012803b003a00140298675004a01ac004919d2392017c33a811e80d71774147405f84ae46aa00ec02500a619d42e589290a3a12341d6801d274e0e34239840106c1014e01287790c3a00ec8ed403d8a0e0fba012c009004a00f48db80091f420fec406845f04a100f6004802507ae472a012c03d004a10340a9821a804b00f433a86f1004a014c8df9497237600148cd82691c8a1ddc28e89290472015c01988d70be212840b580b680a7009401e840d0cea525c36d852710de21cc24693a70a0e3e941f74025807a19d401291a905e203a402691bc804b00f40028675292e103402982c10cea028c178887b01d2096c15c804d04b200940de4053a34225a47ce404d8e561c5c3a780d6808b18748d3403d8ef200f430e91c0807b1de401e866b0c3a476a01ec779292e00f2020c001027d00f630e91d70762254442892a90a963ea2013c61d044d0016002802700a605e40264027804e001401e80bd008201148104041808202f401e8027000a014c8e1825f060e451c8e984070101014e05e8052808302f401e8027000a010402291b88083009c05e803d000a0104022863921f5010605e8005008a009c05e803d23a212948a3892d127e0ecc1d8825b1e3e506c8e6403d800a05e4002803d004e0104813900700be3fdc24f8a9b2051017e31c80048083009c002804100be453431c90ff007a07bc8ee405fa39200f41f391dc8083110c0208027000a017c2f08639220201ac87b861d02523e1202fc027008207cc46c404d804e0134020804f87ae40a2026c027000a01f402691c323a200f49b6863921f607cc2528bb4809b009c03e804d23920014206803d0c72061a026c05f0bc2001402685c5262a0c7c03e8027009e4a348738a9b2201017e2f08005009a171498a807d004e01e40bd84d504ce07cc18180f11c862d92026c05f000a009c03e804d007a1784035828b05b2056c0ae81a5058e15a2035d0f909724402026c005019e010403e807909aa009c0bd85e1000a099c0f9830301e22d94085835d06be0a1c0264053800a011601e8044809b07940ab4027800a05e40028027008201162f085370cf200240f0804d01c20114a24404d801206841048052808b169c2a285290ae21832013c027008a01041394045804e0014035804d000a05e4002802700d601ec022807f081a051c93d84d9040501fe30e817924f501ee022800505e2099c498877703961f9c0348387035d01ae022802700d6010420680050c7244d4040826680d7134c022404d82f218e48994045804e011402080a0808b010401380050ef2179c30e802b8abe49e2013c045000a009c015806b0082013403d817902c23fca026c703009901ae015889704cd00e63bc88d907da05d2015c0270056011401c905b02c23fb2015c00502f2179c013806b0056400c14583210cda41aa015c00500d600ac022403980d6009c002803900fe3ffa035c00502f2009c02280410bc201ac052905920de04a47b840a5828e0294081406b8bc2001430e855f20d9009e0028179017e009c0358005008218e489e861d0196099a05fc06b000a05e401e85e101ba0f9c2af926a80d70a540228005028e00f431c8103014a00ac1eb912c805718e401e81e10bc21a841bd806b28be134457a815f050e07640d582e5035e035c0d8813525ce00ac06c40a58a2e236203dc17920dd013631c9004808b001403d804d008a412c0bc80a50c724482052c4d3249d01fe14580a4808b0134022804107ae414a022c0bd00f60134022804704ce000434d8873017e4972022c00505e2360c0228928809b013402fc0cf0009013602f807b000a051c01e820304e618e401e81790246013406f8efd226a44bc206861d00fd037e000885b10e6103405f8b1d24f5017e002805f019f4f443b981e1050e0634172845a80bf00140bc807b000a18e413380df00be225c801405f8c7200f40f087770fce017c37b93d10ee6088c0af82c280bf0004444885b019e017c993949d2501037e31c803d052a1de444b81d681bb157c94140cf88823d8202fc49d00bd02f60bc800480fb0014146806300820c0203dc04100f601f4050c3d724c501f6002817900f60104002807d248e49240508639223d028624f8a9b22dd01f60028639068601f430e85cb037d01f693788d9225901ee2f08041000a05e40f0877327a2057c14384d10c96037417280bc809f0a2c0274041800a00f699681e105e21dcc10e80688073097c002c005007201f480d803d00f646d405091af0c3a10340f0824f00823c62050d1b50c3a103421d407b807a001401c901b00fa01ec2068215235e25a47cf407d807a001401c901b00f6244c436807d236a02fc8a0407d833e46a203dc005007246b401e80050072406c133840d0a2e4bcc8d986050706)))) (q (q (ReplayFast.packedGroup 6 0x1a0c33f83ad02be0e6ca4a80f8813b059c0bf8692811b19742ea82af0376133a042c4a52816044c2c187ef075a101c2d9407d8812463a03dc9a307c200ca020c09d0ba20212013c07d0082051c013801f00f617647568097011901ee020807b004f033c01340c385de03f2013c02700fa01047bc90b30386030c858808107f642f430e80d526fe214c85b83b30b6a3bba06ac40d1fd1030e2e8803b216a420428b8fe9081a4bcc59e90ba812f018c02d4027804e01f404b85d91d5a018c04640a1aa4e48fa04bc041004e01ee00f807d028e016e0e185d104e205149f3820d049a0d7c0ff805b05e624ea02ec6610345009e067807b004e01f40208fbd242e0174040922a810b0e7c746808480bb0fec0208973244601f4335805c804f01f42e880a1004e010403d807d010202340618f691f8e110404b40c387f60304061408d8386174432e842901ee06442cd84370d060232061d23905be459a060c3fb26fe24d420680bd8c3a411a04bcfbf1ed23f1c335840d0c3a525c09e4081838601bc04080c0804f01ec013804129ca216c90c807d2076110414f9221243e19a405e402780fa19ac020807b2076009c040c1c306de16541978114804f009c910407b80fa174406180810386140ca41824d012e01047de91630a2e01ec40440818186140c117808104e2057c03e85d10082035404480f9039624ec166824b167a45aa06acf931ed2145c20692f32a4e3f12061c09700fa0104061803b2445030e020807d01861744281803b045e459481f83b7268e1472061c03b1f7d02760ca93e080c3070c2e6801f001202742818061063102de34c92a080fb02dc03e80cf0082030a067c5cd0143070c05040c381ca487204bc503045e020203ec0c30012033c03e85cd0286366c134926a80fb01f40678675025a037404b80d50691025e0e1814304d2025c1fd81ed10ca366c7ae85b524f9037633a8fc90002031409f842d1fad033e09694e5116a18740d38143297a09a4941407d8082174c03e8675019d01f62e98e6700fa1874a5e928280db01b41fb8242819f16fc064c5d30386140c1e09483035e094c18b863d0c610206138815f0101030e0048041016e3f0c913921d07f645a416f81ed247a14b491a40b78082070c13883c102be033a030d3e706da50040614041808219dc2e682f101ba070c49d932b02820aec08440378cee0924395939700de00a417682e700c202dc08a80372721018603082c9056502462e680c90cee4b9404282ed0e9e0244995871726aa0cf4292855d0ade0e44311864e81bb0914a7540cb8b6e221c0dc8903217e126c862404183ce035c02080cb01b205544cc8469169208fc87140d98ef2187493c40d78b9a070c0648145048a021417581e31275032e06580d90386173428180d70631032e0a380cb01b31de430e925a81af520c122815f00f20bac067c7931275032e2e6862c81930904a40409d8ba60f2418990a1050502162e680ca80a702744ba40418082174c1aa8241048a014c17880d680a701042e98355048209140f38679038650e4a2081210c7a06ac175893a8083014c004804103ce45fa029c0d90082079c067805302de0ec48c640538cf245e4013900c8083036400480410cf2079c029926d1f9a017630e805c80a70f5c924404181b219e406781e700a6037402986790082032400083b1010a216c62d9064808301047eb4053a09e014c92d40dd8082436a06cd2e505e221ec12080d7821224ea067c6790b8e5012065c1ab073e0b72064c90f125a01de3d2848d01a251240d0845f0a0e01dc30a8808817f1cac05f806e817b1cac05e806e818302dc08a40bfa97a02f62ee882f0e9215145488233090502de08783fe815318747e340a58c3a44b2051c0a91d060274a1140a184e205140af822f010102762cc856d0c2d02063b5890f251e4adc04040979b36496201ec3fb000213ac439803c8103052c1ef821880ff1d2433780c10ca2108420b8575057901f63b5928f03d501ee084822c80f30e7c0c9406d83fa34a42b34053881a0202027c08f1f8d01166ad857b2a5100fe2ef8207015a5224a6b402d825a00b2012c005233d007600e803f2042002480f8045004a3a6c81184f300de407422f8426808b0074027403f803a011480e8025007e01bc22f86af1ec90116012801d008a407c01f82cb033a1a6c8134045804a007401f804509524072022c03f0a7a009201fc01d1fca00fc370901c807f0074814803f0c3a009416581c1204d00fe00e90290c3a07ec80f4025a04a0076002801d004a00fc8cf91c30bbe09940228677264201ca022c03f003a032201fc025000a00fc8ce8423000a00fc012919d234e01140fd403f804a00fc029806d239642548a2861d04ba11a48db85cf037101b6037845f13324512029c03f059e00fc0ac801f00a61de430e95271caa394c8e08f25236a477411c80570eee1a9417b87f108d20a84a0682d5048d014e0ac801f0bbe0b2c3bb87f100da187479291b523ba0adc029406d826204148eb91dd236a0adc792403f804a471c036803f003a041c0a7406d86f600fc00e80790002222419985cb0aaa46c40a7876108be476424c90fd29ae01b41c8407996a6254a029c06323ad00fe1eb91da804b0074002803f00a6467c0128e9b00e5014e01f801d00a6017e0ce849300dd) (ReplayFast.packedGroup 6 0x3b0483d4013899a05441d68603002500de3bc83510c3a00dc0038047a1ca431c16590e2806f18740038ff521a2005486c40258baa1774012800b00da01cc023803706a20d3c0038088808f002c013801d008e002c012806d0bba175400380270002222403e85170d360226940844120cd01f603e87012321011e005802500da011c2ee85bd0b7203840038e670112187491f4073804a01b4039800b004e0074003849b0e062a7484740738bba002c013909d000e13d4872406d8bbe01b48428047001601b42ef80250bba16e40139095000e43441bd861d019501b600585df0bba17542de8037000e01b4933926f02ce187445a834525ce0274914406d869e001c2ef85d50ef2017c0b380070b7a187406e922a80bf187493440378116002e2f085dd004a00dc005805f1252126c908405f8bc217740369036805305d41f68764801700a4012800b00bd01b601280370936002c014819d135500de012800b005217842ef819d0de203dc4c44029804a011c2ef85e10b7200a42179200805300942ee85e10052485422090368053009402385e10b72126c0148929207100a630e852e8017011c2ef85e1001600dc01483d90a0608bc8aa91fd0082030c0369200805317842ee8047004a00a48ae80fb206d00a63bc802509361784168861d004a126c481888111124a5c40c829f001608442f080470a0608bc81c94c700520322034c49b12523b6a01bc00b0422178402385d500b60322005c5e10bba177c02380250baa002c01b806923c2140c13880e927cd01a600585e10bba011c01285d500d217842ea920b1e6217742f083b92422126c9f5885725b6240c8ad40698b7201a4044920c80d3079c8f48f270936065a01bc06923c247948f491eb006e3c9a034c1e723fa484c90592111e6200de24d861d01e5002e2ef85e1001647840f391fc801717843bc8065004a177401b91e922a2002c8154037808e00dc04840658c3a035c8f540258bc2019403991e300ca17840238069004a1754000830d2412140c0748271006e090404881a280e717840329157042217840328069004a011c8538fb100021d9c18687a32412140c2ab80c880d3178403285df23f240c47d885b9008e04ac90491570a3a0eb407f90a708be0edc117823500d2478a032c0270bba1754032927323a2435c003927b0c3a02bc0399230815f009c1a891d080cb175403280af000e038c00382690a72077486c40af804e036a032c027003a001c2ea806501c616f407040738b7a037a032c02700e60f5c91940478bba16f40328027015e039402391b9249e001c928861d061a1a4c9738269013a4862023c0af00ca009c2ee8047237e001c1eb925c808f02bc03285df07ae011c01391b7000e4922023c065011602bc03280070936011c4d540e5815e019401385df0bba175492a92432376001c92b9173039a492a057c0650baa02bc072800701c6039403285df015e03f407780070b7a16e407882bf020b187493140f182ce001c32185b7076221c41a183f281df3f2c0b380070b7a16e41d886430c3a3f52057c065004e007407780af0bba175428786e121b903be05780650bbe177401391c9000e0f5c93740af80ca009c05d85df015e1de4370861d21a102be03280fd093602bc1d884392636214422f92bf114203945828167045e17e436b84bc81cb022c03240af80ca009c05780bb800e0072057c5d509360f5c54e91908117009c00e40658bbe1784032902f020a177c2f0806523da03f42c985e10bbe17742ea85bd0b72145c045920101ca1cac014845f059a0bc466591e101de03c42ce8081045e0c9c34b80bb0125022e2ef85e1047e3eba032c1050bba178403291f50936454c4818881252e23dc816406581fa0414032810b0baa02bc04580af08f2126c2f083b1021e1c0c8af40af815e041a087c06f08be4b8a083c5dd0baa178408383b107ae485424d890310fe4aa42a5812080cb041408780fd00ca126c23c406582260194234844910fe4aa4358811480cb044c2ee85e1022a047c03241219f6e1c0c7dc411f8bc23ddc1fd86551a6504562ea808a822717848a9410f8bba178408280fd0baa043c8fa849b1206220494b829f2059043e2de85b9021e041c032c7790c3a48540328884820f041c906410f821e0ec4906849b00de3ecc22f83fb1a65043e28b808300de00a4395845f059a1d84665859d110203bc11792970d2e0c9c4a880bb20662214049910e821717742ea85e123be47948f483b10e0647ac0fc806e820f1c0c90741058bc247bc2f085df23f2175490183b10a3a40c2081c02723aa001c93f40fd8bc217542ee85df01fa040c013828924164844902888523f9040e01391f281fb177c07e8103248903f607e81050bba17542de86e1239e49dc938853902ce037491741058bbe17742ea90db219a438486a909b0762001c4b1861d21c5040e07e85dd24b249348de800724b607348ba40fd8bbe17848fe85e1051217542ee91f3012f482c1d8838110964b6c908942f2409020607e8081220e084400f809700c102060409111220a441c00491090c3a14547c383f319ca41c2040c0fd0102443207ed0f3220e0ab401640f98bc619ca07bc45f01cb47f4037920081c3059c06e40df91de4afc04e40dd8066335c9ca40bf8b9202fa06ad4971eb5033e000885b0cba)) (q (ReplayFast.packedGroup 6 0x77c0c0815a80a71874910404f804a4c52025c61d2411010e30e9200808348e40339280803f0ecc09288648037007c30e801b008600447a180410cda3d7a020c01f0c3a006c02180111e86010400e80e101a9007e30e801e808f17741b195270ce2028a00fc0470082008c00d801100a6007c7e390472456012c919803ba47a3f1c01d94512442175406092388097013c10980a08047012c012802280a7006c02b8053005700940154053808e010400e801b0cf2525c02980e11fb5014e02d8041003a011c02f8679292e006c02980e121bd017e33c801b01c2085a02dc041003a006c02b804700b6041433c949701c2017a02dc0090bbe157c06c4057808e006c22180250abe41b402b8fdf0a2e26ac000848d10e6016c1fd83ef279649b202dd25b002649b202bc047088600942af851700361034979804f018a53d47f0404f8a2e1034a72851d133221cc1d6845f07de03fc1fd925a808f011c00d861d009e015c012855f2425015e00d80471f72457c81c800924024bbc029c90f00ee24a2027c041003a006c023861d1f72457c81c801f23d6480428e87770ece0eb43f387a325de08d40688b2b162a01c2020c0270086013c49d81e300821874023801b2425013e01380430df208bc023801b059a2cd40324043808e006c0214047803602ac00240438c3a3cd200dc0430036070c2e694828087010c00d804f008e070c2e6893b0282076c08481a30e5e3842023c0270386173449d81451b36078c08482450e5e007c14c891726fa18f432f864108321c64a2c81010a8e0dcc04d8173008e4784817915523fe2d04883404f80360ba401782f1009e0bf40b680a6809f006c02182e905e20bbc01385cd00f2016c79840438036010c026c18304e1010e00d803da58e00bc01bc1e1127500be174802e803702ec00d80370086007c002803d0b96366c026804f233a42948ff818b010205340128ead23f9013e0a7803d009e00947568005240a03ec81a404f8036001401b8043029e00f402685cb1b3619d40a684f309c603b42918fb504c2039c02790ad0a0a41c2027c00504c209540688ad723460a740688ac505561d6c1a3894f14fa04e45958117065606d40d9877b02fa202c2f681d315aa18f455d404d809a13cc8f3404d804a3ab48f3403d800a006c01b8043029e007c027806f08be014c02b8043029e0014026801f009e01bc22f80530cea007401e90a5046a1ea47d7403d807a08d47f38585215100f601e8fe70f523d9a029c00523be466c8518235076e3eb2027c043003e01340278675000a0074031902d23da477c85191f51252014c245818b091a096c248910480c7007433a91fd206a00f6206850f007a3eca02bd1e523c216148154053803a09843df850f23bd013e33a85dd02d2073c10d94e100a60a8c2588417086a0dda026c04d0cde02fc0268043003e1d243378025261601fc0d6898b0fc1013601280050086053c00f8ead23fa0a2404b899923dd011e494902b2062510c7fc404385e24cac33b822b05720014074812705e203a41c794250cee0134995822b0572096432d81c5037a1cbca5486450c820a3c31a88f3020100de0028f17000a006c7978043059e00dc794896109e6002a021c0051e6100de2878f2a8037001400d85d501763c5c2e08cdd189a4c547998f2d1e4e00b40348f2a8037337474d8037008617546268cdd011a170498a8005008e013c05a801b0e09013e04a8099067e07440cc82988037006c0b14047803a001c2ea8c4d090e0a2412a801d000e17546268043011a05cc649819b125223e2022c67501ea1162021c611003d00de9c683db050613ec3824035804e02ea008c0270176004200ac49b286d00460088015008d008602287532a510056013801d004208d430e8043057e0fec35794e50eee244c3b4845f10e61f9c3f88791075a0ebc01a812f281a3fd4a7288730c3a0054206892907de1234283845724f600dc93a40358c3a04d401a815f023225747629069081a24a408d83ee808718742878f731fb63f7c00a85d528a23f52010c027003a18742879395134602cca72876b0916057c0a48f5b10b6213c3ba94d5075a41a4010840d0085011e02780110c3a009c8e590d1046a0d44059805e8023013c30e8027008e472c92490d1046a0d444d1939500be00447a740478c3a009c02b80470ece4afc03191c1046a0d4459589a31266495c0af8f49036217044ae8e1108520f7420240638ece4afc30e802700c6477411a83511656268c940815f1ec20f6c4ae4063804e00742ee802706a2008c30e85cb297a018c93a80fb20d1018e2ee828f0b9601aa023c61d008d015e013801d29ca216c02b861d046a3fd414f90d9218e00ec871404f804e005c30e8013011600b4a93925b2a4e187437090e28027177c031808b00da0f2c03e8013005a0eb403985cf0b7e19b47a1804f208d01f60b381651eb501ce0818f5f20da059c0478fde8027172c96580f90d42018c93f8009002648f2036c5cb00da03e40a886a10b564b2c004808b00c644ec91e829100262c9c7ad406d8012172c2d585bf00da49e401380011112008c9ec890280db022c0168063001219b491f9233217a3d0c91c8171010e447417d83a8806f001c013801724c6033c93c401386a200dc3bc8211003e18740168167000e3be4019825b0026) (q (ReplayFast.packedGroup 6 0x3c00e85cd0386013c08680111f560bd48f240118012001c00d801124060bd47d840118006001c00580810106456a007c00d059e0024003800f240a001c3708b44801f00341678009000e366c027802d23cd00360038019003618740f88fb9009242bc0038019001a007400d861d000644443b38789013e07d4007815f02ee0eb44ae805e801b006400d861d0006001c88887670f12243c3d281c3001a47dc17092ee801b001c00c861d1f72070c2e6800b0086006c1bd82f5021a017a004c00b0c3a001c004800d00324802006c0090016001c00d86750032525c8fd800d233a2b1c363822f0fce21ec8f08d0b2149003600480070016006433a949723f6000c883801b03863ebc17a890f0ece47b43d2878905c24292005c00d00150016002804d0079002e00c861d000e000c0058443002244448fb80250072510c2e59215259647aa008c00b000e000c0088029220900462e58443000e000c0278d9b0022440c00a910e8023001c01c944323d1002e30e80070006006c005911123ee48242e594bd242a1294008835323d609ac13640118c3a000c00391110b9652f490a84a50036065c02f400b800e000c0059109220a13cc886400b8036001c00591ef0cea525c8f880010772251442d84070276073c8fa400b800e00440058ead240900462e5801b000e13cc6cd842d002212940cb920a80234844003c08b002218740038013217a022c00d801f02ca268c117803304b60d6c30e8007295e008a00fc61d0116001c009800320f5004e013801d003e006c0b280070c3a0044009802b246648f4370808700a60b2c91f402b8026187400f801b02ca001c01289a300660d6c117825b0abe008e3ff92828027004430e8013003e001c0138003226a029488e86e1004a449c01185cb04264b2c89e4013800e004c00f80070c3a004401586e1244200942af925a8057004430e801f000e00ac919401f805e007c00d816500f500be00d82351345007e004802f003e172c00d8165000e000ca5e861d223a48fc13f8085008100be003861d2455007e00384452a4e187400d8165000e000c910911d293e48fa001c01b003e00240018027006a00740b2861d002201ec01d922a8007006400f8009000618740179201001a47da017c019003e19d4a4b800300360024000884f005e47b481684bf23e100be00c801b003e002400691fb08563eba00fc0190006007c01a802f23de003403a91f8805f007c00c80030042006400189990d4a454a010c45f00de0a2200fc0250032000c00f861d004242bc37091f68043000c30e80270046266428b877713561fc42468021213e11a48e04021803605942288033029606c412d81cb013606bc6a78d02803f006400d804b004e4db430e801102ca48cc06e866d24f1006600292c727a200dc13e86f8801b007c00d40038032100c2008003004200fc1fb85cb001a00c4023802f008a429c00292c727a2140c13e8036805f42942f08e4303c200144fa893b258e00ba023d07f029e015c1748036808b145c489821310da0fbc20680451b3642b2022d3b31fe500c602280310032100c20080030042172c02b804f030a07241e080368063003400c84030802000c01083f7004a3ab4018915a808b003400c84030802000c01083f7029e009475680050063006c7da87670f1e034401880492069008626e84b30089003601a800380ba006c013802300a201640b2803f0b96000c02394f52a4e243c4d1803325b64354871819b0162527400688f88007017400d80270046014402c8165000600fc2288033004206c412d835d03c606bc19c805b27f5008600d802700b205943bb8451134600cc3f882ff045e096c152814b065207a401094af002206da010c0270042016630e909e8043006c3bb87f102ca052c0e580211fe23e0c86d867d2199014602e801907ee014400d805d004e00fc2e5801d02ca268ca728033045e08d442d888904b602a4a57822900b23f4c7e684f125e9014600d802701a21ddc05b87670fce1fc43c78031003a0474024805102ca268c0da80331656052c117823704b602f419481d5295e20146e3883680bb017400c83f700c64bbc032861d22bd019600d80d10ece1e3c018804903e1018e30e8fb880bf1874907405d800a172c02b81c9028a0c2c01b403f8032100c2e5803e8027187400940198b960e4402e80190485017630e801900c6117c011800500ba2664025405d8032018c23d92128033019402e80250b964c5402f8ead0c3613e400c405f885206a44d040198c36017c0d8801b0006006400e405f8b96006c00186330c6e197c39680ad07c501762e5801b0006017c0e1947904e2520c214805c80cb11cc27184dd0b96197c31981b100ca04b400d8675051e17542798003018e0062032c1c30039018e01380bb00c600942e5847b263a11cc00480630036000c2ea865f07c6186a031c5cb004e006c031868f0c6e06c4228801c80c7186c2e585bf00c610f413186752639018e30d84f90b9616fc00d800300c60f8c0328675275501969ac854f0f39018e03180270b9600241d5855d08a618dc0d8801d08a2006a031c61b09f2172c00d8003086203ac0e3854f0c5e018c1d080d30ab60442031c4310036000c32e83e280bf173402b896703920a1202bd2c703be06ac140805680b71b3404940578bc2) (ReplayFast.packedGroup 3 0x779001a0014000800f00120094006800b000e000c04091050266440a000c011001e00340048007000247bc2e58333009e481c8f18505019a005a000c00f000e004c4cc91530022004c4cc800d000e0ccc0008889282a4572009c011001a0b3c0048007002600542e5804f23cd0056004800d000e0082009c011001e0024012800d000e004c9928333176d004e1088011001a0b3c016801d00c2003c003902d23ea01548a94011801e0034004800b000e000c00d910723f247b42e58d9b009e47fc8f080b92149003e004800b0c3a001c00791f901ee1a92007c37b001a0024003801b059e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37493 : (runProg 6 (evenMask 217) (s37493,get4 s37493 0) p37493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h58 h69 h74 h85 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s37493 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z3533,(R (R Z7065 u58 58) u71 71),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,⟨(R u96 Z1235 96),Z4943,Z7604,(R u96 Z1235 96)⟩,⟨(R u118 Z1962 118),Z5436,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2667,Z6252,Z2667,Z2667⟩⟩,⟨⟨Z531,Z3699,(R (R Z7191 u74 74) u77 77),Z531⟩,⟨Z1394,Z5063,Z7842,Z1394⟩,⟨Z2183,Z5608,Z2183,Z2183⟩,⟨Z2979,Z6526,Z2979,Z2979⟩⟩,⟨⟨Z745,Z3880,Z7319,Z745⟩,⟨(R u32 Z1531 32),Z5160,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),Z5782,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3130 u57 57),Z6777,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1016,Z4750,(R Z7459 u77 77),Z1016⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5321,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z6038 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3333,(R (R Z6911 u70 70) u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3572,(R Z7088 u71 71),(R (R Z190 u66 66) u67 67)⟩,⟨Z1287,Z4967,Z7696,Z1287⟩,⟨(R u48 Z2039 48),Z5460,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2773 118),(R Z6310 u77 77),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z568,Z3760,(R Z7216 u74 74),Z568⟩,⟨Z1412,Z5081,Z1412,Z1412⟩,⟨Z2206,Z5652,Z2206,Z2206⟩,⟨Z2999,Z6574,Z2999,Z2999⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4101,Z7355,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1573 32),Z5197,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2333,Z5830,Z2333,Z2333⟩,⟨(R (R Z3179 u54 54) u58 58),Z6800,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z1039,Z4791,Z7495,Z1039⟩,⟨Z1796,Z5351,Z1796,Z1796⟩,⟨(R u112 Z2477 112),(R Z6094 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3399,(R Z6950 u70 70),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3619,(R Z7122 u71 71),(R (R Z322 u3 3) u5 5)⟩,⟨Z1335,Z4991,Z7734,Z1335⟩,⟨(R u112 Z2076 112),Z5488,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2822 119),Z6357,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z621,Z3823,(R Z7251 u74 74),Z621⟩,⟨(R u96 Z1450 96),Z5107,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,Z5687,Z2229,Z2229⟩,⟨Z3035,(R Z6664 u58 58),Z3035,Z3035⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4241,(R Z7400 u77 77),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1605 96),Z5252,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),(R Z5943 u58 58),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3233 u55 55),Z6837,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u85 Z1126 85),Z4851,Z7530,(R u85 Z1126 85)⟩,⟨Z1843,Z5377,Z1843,Z1843⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6146 u71 71),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3445,(R Z6986 u70 70),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z3654,(R Z7156 u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1369,Z5016,(R Z7779 u58 58),Z1369⟩,⟨Z2138,Z5554,Z2138,Z2138⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6414,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z695,Z3862,(R (R Z7290 u58 58) u74 74),Z695⟩,⟨Z1489,Z5131,Z1489,Z1489⟩,⟨(R u48 Z2248 48),Z5727,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3078 u58 58),(R Z6741 u71 71),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z990,Z4617,(R Z7434 u77 77),Z990⟩,⟨(R u96 Z1646 96),Z5287,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),Z5992,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6883,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z4910,Z7579,(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1866,Z5413,Z1866,Z1866⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6198 u74 74),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3488,(R Z7036 u70 70),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3539,(R (R Z7069 u71 71) u77 77),Z160⟩,⟨(R u96 Z1242 96),Z4951,Z7617,(R u96 Z1242 96)⟩,⟨(R u37 Z1978 37),Z5440,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2671,Z6270,Z2671,Z2671⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3706,(R (R Z7196 u74 74) u77 77),(R (R Z538 u3 3) u9 9)⟩,⟨Z1398,Z5067,Z1398,Z1398⟩,⟨(R Z2187 u74 74),Z5616,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2986,Z6535,Z2986,Z2986⟩⟩,⟨⟨Z749,Z3884,Z7325,Z749⟩,⟨(R u32 Z1535 32),Z5172,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2302,Z5788,Z2302,Z2302⟩,⟨Z3135,(R Z6783 u77 77),Z3135,Z3135⟩⟩,⟨⟨Z1021,Z4755,(R Z7472 u77 77),Z1021⟩,⟨(R Z1759 u97 97),Z5331,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2462 48),(R Z6048 u70 70),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3351,(R Z6921 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z262,Z3578,(R Z7094 u71 71),Z262⟩,⟨(R (R Z1304 u73 73) u81 81),Z4971,Z7703,(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2047 48),Z5466,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2777 118),(R Z6325 u77 77),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z586,Z3764,(R Z7221 u74 74),Z586⟩,⟨(R u32 Z1419 32),Z5090,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2211,Z5657,Z2211,Z2211⟩,⟨Z3018,Z6594,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4157,Z7364,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1577 32),Z5209,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z5849,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R (R Z3184 u54 54) u58 58),Z6808,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z4803,Z7512,(R u85 (R u69 Z1071 69) 85)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5355,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2481 112),(R Z6106 u71 71),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3420,(R Z6958 u70 70),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z354,Z3635,(R Z7128 u71 71),Z354⟩,⟨Z1342,Z4997,Z7740,Z1342⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5502,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6374,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3829,(R Z7258 u74 74),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1457 96),Z5117,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2233,Z5701,Z2233,Z2233⟩,⟨Z3045,(R Z6701 u58 58),Z3045,Z3045⟩⟩,⟨⟨Z941,Z4337,(R Z7405 u77 77),Z941⟩,⟨(R u32 Z1627 32),Z5260,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),(R Z5958 u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u119 Z3248 119),Z6847,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u118 Z1139 118),Z4861,Z7537,(R u118 Z1139 118)⟩,⟨Z1847,Z5384,Z1847,Z1847⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6162 u71 71),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3451,(R (R Z6998 u58 58) u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z471,Z3661,(R Z7162 u71 71),Z471⟩,⟨Z1375,Z5028,Z7786,Z1375⟩,⟨Z2145,Z5586,Z2145,Z2145⟩,⟨(R u113 Z2924 113),(R Z6440 u58 58),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z3868,(R Z7296 u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u85 Z1501 85),Z5139,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2255 48),Z5733,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3100,(R (R Z6749 u74 74) u77 77),Z3100,Z3100⟩⟩,⟨⟨Z995,Z4689,(R (R Z7441 u58 58) u77 77),Z995⟩,⟨(R u96 Z1650 96),Z5304,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z6004,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3318,(R (R Z6890 u70 70) u71 71),Z3318,Z3318⟩⟩,⟨⟨(R u32 Z1203 32),Z4915,Z7586,(R u32 Z1203 32)⟩,⟨(R u37 Z1874 37),Z5417,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2628,(R Z6208 u74 74),Z2628,Z2628⟩,⟨Z3496,(R (R Z7042 u71 71) u74 74),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3553,(R (R Z7076 u71 71) u77 77),(R (R Z164 u2 2) u3 3)⟩,⟨Z1254,Z4956,(R Z7630 u58 58),Z1254⟩,⟨(R Z2002 u55 55),Z5447,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2675,Z6288,Z2675,Z2675⟩⟩,⟨⟨Z557,Z3719,(R Z7202 u74 74),Z557⟩,⟨Z1403,Z5071,Z1403,Z1403⟩,⟨Z2193,Z5625,Z2193,Z2193⟩,⟨Z2991,Z6545,Z2991,Z2991⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z3977,Z7331,(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1549 96),Z5182,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u37 Z2309 37),Z5801,(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨Z3144,(R (R Z6790 u58 58) u77 77),Z3144,Z3144⟩⟩,⟨⟨Z1027,Z4763,(R Z7478 u77 77),Z1027⟩,⟨(R (R Z1763 u66 66) u97 97),Z5339,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2468 48),(R Z6063 u70 70),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3375,(R (R Z6933 u70 70) u77 77),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3594,(R Z7100 u71 71),(R (R Z269 u2 2) u5 5)⟩,⟨Z1309,Z4980,Z7716,Z1309⟩,⟨(R u112 Z2061 112),Z5470,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z6338 u58 58) u77 77),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z591,Z3771,(R Z7238 u74 74),Z591⟩,⟨(R u32 Z1426 32),Z5095,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,Z5665,Z2218,Z2218⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6641 u58 58),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z904 u2 2),Z4185,(R Z7380 u58 58),(R Z904 u2 2)⟩,⟨(R u32 Z1581 32),Z5224,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),Z5865,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3194,(R Z6815 u58 58),Z3194,Z3194⟩⟩,⟨⟨Z1095,Z4809,(R Z7519 u58 58),Z1095⟩,⟨Z1821,Z5363,Z1821,Z1821⟩,⟨(R u112 Z2485 112),(R Z6115 u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3428,(R Z6964 u70 70),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z365,Z3642,(R Z7135 u71 71),Z365⟩,⟨Z1355,Z5005,Z7753,Z1355⟩,⟨Z2112,Z5512,Z2112,Z2112⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z6392 u58 58),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z676,Z3852,(R Z7264 u74 74),Z676⟩,⟨Z1473,Z5121,Z1473,Z1473⟩,⟨Z2237,Z5711,Z2237,Z2237⟩,⟨Z3049,(R Z6720 u70 70),Z3049,Z3049⟩⟩,⟨⟨Z967,Z4449,(R Z7412 u77 77),Z967⟩,⟨(R u32 Z1633 32),Z5264,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2388 112),(R Z5970 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u119 Z3254 119),Z6863,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z1169 u21 21),Z4882,Z7550,(R Z1169 u21 21)⟩,⟨Z1852,Z5394,Z1852,Z1852⟩,⟨(R u113 Z2557 113),(R (R Z6174 u74 74) u77 77),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,(R Z7016 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z3668,(R Z7175 u74 74),(R (R Z480 u2 2) u9 9)⟩,⟨Z1381,Z5042,(R Z7820 u58 58),Z1381⟩,⟨(R Z2162 u58 58),Z5591,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u113 Z2933 113),Z6495,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z735,Z3872,(R Z7306 u77 77),Z735⟩,⟨(R u85 Z1510 85),Z5144,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2269 112),Z5743,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3105,(R Z6755 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z999,Z4705,(R Z7446 u77 77),Z999⟩,⟨(R u96 Z1654 96),Z5311,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),(R Z6018 u58 58),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3322,(R (R Z6899 u70 70) u71 71),Z3322,Z3322⟩⟩,⟨⟨(R u32 Z1212 32),Z4924,Z7591,(R u32 Z1212 32)⟩,⟨(R u37 (R (R Z1894 u5 5) u33 33) 37),Z5423,(R u37 (R (R Z1894 u5 5) u33 33) 37),(R u37 (R (R Z1894 u5 5) u33 33) 37)⟩,⟨Z2648,(R (R Z6222 u58 58) u74 74),Z2648,Z2648⟩,⟨Z3505,(R (R (R Z7050 u58 58) u71 71) u74 74),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3561,(R Z7082 u71 71),Z186⟩,⟨(R (R Z1279 u9 9) u57 57),Z4960,Z7690,(R (R Z1279 u9 9) u57 57)⟩,⟨Z2030,Z5454,Z2030,Z2030⟩,⟨Z2679,(R Z6305 u77 77),Z2679,Z2679⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3741,(R Z7209 u74 74),(R (R Z562 u67 67) u73 73)⟩,⟨Z1408,Z5076,Z1408,Z1408⟩,⟨Z2202,Z5638,Z2202,Z2202⟩,⟨Z2995,(R Z6557 u58 58),Z2995,Z2995⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4017,Z7347,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1559 96),Z5186,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2314,Z5810,Z2314,Z2314⟩,⟨(R Z3155 u117 117),Z6795,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1035,Z4773,Z7490,Z1035⟩,⟨(R (R Z1787 u3 3) u33 33),Z5344,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2473 112),(R Z6078 u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3393,(R (R (R Z6943 u58 58) u70 70) u77 77),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z309,Z3615,(R Z7106 u71 71),Z309⟩,⟨Z1324,Z4984,Z7722,Z1324⟩,⟨(R u112 Z2070 112),Z5476,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2818 119),Z6349,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R Z613 u74 74),Z3794,(R (R Z7245 u58 58) u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1440 96),Z5101,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2225,Z5673,Z2225,Z2225⟩,⟨Z3030,Z6646,Z3030,Z3030⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4217,(R Z7395 u58 58),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1601 96),Z5241,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z5872,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u118 Z3204 118),Z6830,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4821,Z7524,(R (R Z1119 u21 21) u54 54)⟩,⟨Z1828,Z5373,Z1828,Z1828⟩,⟨(R u113 Z2506 113),(R Z6128 u71 71),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3436,(R Z6970 u70 70),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z377,Z3649,(R Z7143 u71 71),Z377⟩,⟨(R Z1359 u74 74),Z5012,(R Z7766 u58 58),(R Z1359 u74 74)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5534,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z2865 u55 55),Z6406,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z680,Z3857,(R Z7277 u74 74),Z680⟩,⟨Z1482,Z5126,Z1482,Z1482⟩,⟨Z2241,Z5716,Z2241,Z2241⟩,⟨(R Z3073 u58 58),(R Z6734 u71 71),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4533,(R Z7417 u77 77),(R (R Z985 u67 67) u81 81)⟩,⟨(R u32 Z1642 32),Z5272,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z5979,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6872,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u85 Z1175 85),Z4905,(R Z7564 u58 58),(R u85 Z1175 85)⟩,⟨Z1857,Z5402,Z1857,Z1857⟩,⟨(R u113 Z2604 113),(R Z6189 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3463,(R Z7025 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z512,Z3677,(R Z7186 u74 74),Z512⟩,⟨Z1386,Z5058,(R Z7831 u58 58),Z1386⟩,⟨Z2168,Z5601,Z2168,Z2168⟩,⟨(R u113 Z2939 113),Z6506,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z739,Z3876,Z7311,Z739⟩,⟨(R u32 Z1521 32),Z5152,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),Z5747,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3120,(R Z6763 u74 74),Z3120,Z3120⟩⟩,⟨⟨Z1010,Z4740,(R Z7452 u77 77),Z1010⟩,⟨(R u96 Z1658 96),Z5317,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),(R (R Z6030 u70 70) u71 71),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3326,(R (R Z6906 u70 70) u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u32 Z1219 32),Z4938,Z7598,(R u32 Z1219 32)⟩,⟨(R u37 Z1928 37),Z5432,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6234 u77 77),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3512,(R Z7055 u71 71),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3534,(R Z7066 u71 71),Z141⟩,⟨(R u96 Z1236 96),Z4944,Z7612,(R u96 Z1236 96)⟩,⟨(R u118 Z1967 118),Z5437,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2668,Z6254,Z2668,Z2668⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3701,(R (R Z7192 u74 74) u77 77),(R (R Z533 u3 3) u9 9)⟩,⟨Z1395,Z5064,(R Z7852 u58 58),Z1395⟩,⟨(R Z2184 u74 74),Z5609,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2982,Z6528,Z2982,Z2982⟩⟩,⟨⟨Z746,Z3881,Z7321,Z746⟩,⟨(R u32 Z1532 32),Z5164,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),Z5784,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3131 u57 57),(R Z6779 u77 77),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1017,Z4751,(R Z7460 u77 77),Z1017⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5326,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R Z6040 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3335,(R (R (R Z6914 u58 58) u70 70) u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3574,(R Z7089 u71 71),(R (R Z191 u66 66) u67 67)⟩,⟨Z1293,Z4968,Z7698,Z1293⟩,⟨(R u48 Z2041 48),Z5463,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2774 118),(R Z6314 u77 77),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z579,Z3761,(R Z7217 u74 74),Z579⟩,⟨Z1413,Z5082,Z1413,Z1413⟩,⟨Z2208,Z5653,Z2208,Z2208⟩,⟨Z3005,Z6576,Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4121,(R Z7359 u58 58),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1574 32),Z5199,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2342 u101 101),Z5831,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R (R Z3180 u54 54) u58 58),Z6804,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z1040,Z4799,(R Z7498 u58 58),Z1040⟩,⟨Z1797,Z5352,Z1797,Z1797⟩,⟨(R u112 Z2478 112),(R Z6098 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3412,(R Z6952 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3620,(R (R Z7125 u58 58) u71 71),(R (R Z323 u3 3) u5 5)⟩,⟨Z1337,Z4993,Z7735,Z1337⟩,⟨Z2083,Z5493,Z2083,Z2083⟩,⟨(R u119 Z2823 119),Z6358,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z622,Z3826,(R (R Z7254 u58 58) u74 74),Z622⟩,⟨(R u96 Z1451 96),Z5110,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2230,Z5692,Z2230,Z2230⟩,⟨Z3037,Z6668,Z3037,Z3037⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4245,(R Z7401 u77 77),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1606 96),Z5253,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z5951,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3234,Z6838,Z3234,Z3234⟩⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z4854,Z7532,(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1844,Z5381,Z1844,Z1844⟩,⟨(R u113 Z2550 113),(R Z6148 u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3446,(R (R Z6989 u58 58) u70 70),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z3656,(R Z7157 u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1371,Z5020,Z7781,Z1371⟩,⟨Z2140,Z5561,Z2140,Z2140⟩,⟨(R u119 Z2872 119),Z6425,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z697,Z3863,(R (R Z7291 u58 58) u74 74),Z697⟩,⟨(R Z1490 u21 21),Z5133,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2249 48),Z5728,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3080,(R Z6742 u71 71),Z3080,Z3080⟩⟩,⟨⟨Z991,Z4629,(R Z7435 u77 77),Z991⟩,⟨(R u96 Z1647 96),Z5293,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),Z5994,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6885 u70 70) u71 71),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z4911,Z7581,(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1869,Z5414,Z1869,Z1869⟩,⟨(R u113 Z2615 113),(R Z6200 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3489,(R (R Z7037 u71 71) u74 74),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3540,(R (R Z7071 u71 71) u77 77),Z161⟩,⟨(R u96 Z1244 96),Z4952,(R Z7620 u58 58),(R u96 Z1244 96)⟩,⟨(R u37 Z1988 37),Z5442,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2672,Z6272,Z2672,Z2672⟩⟩,⟨⟨Z544,Z3708,(R (R (R Z7199 u58 58) u74 74) u77 77),Z544⟩,⟨Z1400,Z5068,Z1400,Z1400⟩,⟨(R Z2188 u74 74),Z5618,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2987,Z6536,Z2987,Z2987⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z3885,Z7326,(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1546 96),Z5173,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u37 Z2303 37),Z5791,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨Z3137,(R Z6784 u77 77),Z3137,Z3137⟩⟩,⟨⟨Z1022,Z4757,(R Z7473 u77 77),Z1022⟩,⟨(R (R Z1760 u66 66) u97 97),Z5332,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2463 48),(R Z6050 u70 70),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3352,(R (R Z6929 u58 58) u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z263,Z3579,(R Z7096 u71 71),Z263⟩,⟨(R (R Z1305 u73 73) u81 81),Z4972,Z7704,(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2048 48),Z5467,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z2778 118),(R Z6326 u77 77),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z587,Z3765,(R (R Z7224 u58 58) u74 74),Z587⟩,⟨(R u32 Z1420 32),Z5091,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2212,Z5658,Z2212,Z2212⟩,⟨(R (R Z3020 u51 51) u57 57),Z6598,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4169,Z7368,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1578 32),Z5211,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2346 u77 77) u101 101),Z5852,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u118 Z3189 118),Z6809,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z4805,Z7513,(R u85 (R u69 Z1076 69) 85)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5356,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2482 112),(R (R Z6110 u71 71) u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3424,(R Z6960 u70 70),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z356,Z3637,(R Z7130 u71 71),Z356⟩,⟨Z1348,Z5001,Z7748,Z1348⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5505,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6378,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3830,(R Z7259 u74 74),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z5118,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2234,Z5704,Z2234,Z2234⟩,⟨Z3046,(R Z6704 u58 58),Z3046,Z3046⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4349,(R (R Z7408 u58 58) u77 77),(R (R Z959 u3 3) u51 51)⟩,⟨(R u32 Z1628 32),Z5261,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),(R Z5962 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3250,Z6850,Z3250,Z3250⟩⟩,⟨⟨Z1148,Z4867,Z7538,Z1148⟩,⟨Z1848,Z5385,Z1848,Z1848⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6163 u71 71),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3452,(R Z7002 u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z472,Z3663,(R (R Z7170 u58 58) u71 71),Z472⟩,⟨Z1376,Z5035,(R Z7794 u58 58),Z1376⟩,⟨Z2151,Z5587,Z2151,Z2151⟩,⟨(R u113 Z2927 113),Z6442,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z3869,(R Z7297 u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u85 Z1503 85),Z5140,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2259 48),Z5737,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3101,(R Z6750 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z996,Z4693,(R Z7442 u77 77),Z996⟩,⟨(R u96 Z1651 96),Z5305,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),Z6005,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3319,(R (R Z6894 u70 70) u71 71),Z3319,Z3319⟩⟩,⟨⟨(R u32 Z1206 32),Z4916,Z7587,(R u32 Z1206 32)⟩,⟨(R u37 Z1879 37),Z5418,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2645,(R Z6210 u74 74),Z2645,Z2645⟩,⟨Z3498,(R (R Z7043 u71 71) u74 74),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3555,(R (R (R Z7079 u58 58) u71 71) u77 77),(R (R Z165 u2 2) u3 3)⟩,⟨Z1255,Z4957,(R Z7631 u58 58),Z1255⟩,⟨(R u119 Z2009 119),Z5448,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2676,Z6290,Z2676,Z2676⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3724,(R Z7205 u74 74),(R (R Z559 u67 67) u73 73)⟩,⟨Z1404,Z5072,Z1404,Z1404⟩,⟨Z2199,Z5632,Z2199,Z2199⟩,⟨Z2992,Z6546,Z2992,Z2992⟩⟩,⟨⟨(R Z775 u71 71),Z3981,Z7343,(R Z775 u71 71)⟩,⟨(R u96 Z1556 96),Z5183,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2310 37),Z5802,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3147,(R Z6791 u77 77),Z3147,Z3147⟩⟩,⟨⟨Z1028,Z4767,(R (R Z7486 u58 58) u77 77),Z1028⟩,⟨Z1765,Z5340,Z1765,Z1765⟩,⟨(R u48 Z2469 48),(R Z6066 u70 70),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3384,(R (R Z6935 u70 70) u77 77),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3596,(R Z7101 u71 71),(R (R Z270 u2 2) u5 5)⟩,⟨Z1312,Z4981,Z7717,Z1312⟩,⟨(R u112 Z2064 112),Z5472,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z6340 u58 58) u77 77),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z599,Z3773,(R Z7239 u74 74),Z599⟩,⟨(R u32 Z1430 32),Z5096,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2219,Z5666,Z2219,Z2219⟩,⟨Z3026,(R Z6642 u58 58),Z3026,Z3026⟩⟩,⟨⟨(R Z905 u50 50),Z4197,Z7381,(R Z905 u50 50)⟩,⟨(R u32 Z1582 32),Z5230,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),Z5869,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u118 Z3201 118),Z6816,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z1107,Z4810,Z7520,Z1107⟩,⟨Z1822,Z5368,Z1822,Z1822⟩,⟨(R u112 Z2487 112),(R Z6118 u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3432,(R Z6965 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z366,Z3644,(R Z7136 u71 71),Z366⟩,⟨(R Z1356 u74 74),Z5006,(R Z7756 u58 58),(R Z1356 u74 74)⟩,⟨Z2115,Z5513,Z2115,Z2115⟩,⟨Z2840,Z6397,Z2840,Z2840⟩⟩,⟨⟨Z677,Z3854,(R Z7272 u74 74),Z677⟩,⟨Z1476,Z5122,Z1476,Z1476⟩,⟨Z2238,Z5712,Z2238,Z2238⟩,⟨Z3050,(R (R Z6728 u58 58) u70 70),Z3050,Z3050⟩⟩,⟨⟨Z971,Z4493,(R Z7413 u77 77),Z971⟩,⟨(R u32 Z1636 32),Z5265,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),Z5974,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3260,(R Z6866 u58 58),Z3260,Z3260⟩⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z4900,Z7551,(R (R Z1170 u21 21) u55 55)⟩,⟨Z1853,Z5396,Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R (R Z6175 u74 74) u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,(R (R Z7019 u58 58) u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z3670,(R Z7177 u74 74),(R (R Z481 u2 2) u9 9)⟩,⟨Z1382,Z5053,Z7821,Z1382⟩,⟨Z2164,Z5592,Z2164,Z2164⟩,⟨(R u113 Z2934 113),Z6497,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z736,Z3873,Z7307,Z736⟩,⟨(R Z1515 u77 77),Z5145,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2273 112),Z5744,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3108,(R Z6758 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z1002,Z4733,(R Z7447 u77 77),Z1002⟩,⟨(R u96 Z1655 96),Z5312,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),(R Z6020 u58 58),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3323,(R (R Z6900 u70 70) u71 71),Z3323,Z3323⟩⟩,⟨⟨(R u32 Z1215 32),Z4926,(R Z7594 u58 58),(R u32 Z1215 32)⟩,⟨(R u37 (R (R Z1896 u5 5) u33 33) 37),Z5424,(R u37 (R (R Z1896 u5 5) u33 33) 37),(R u37 (R (R Z1896 u5 5) u33 33) 37)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6224 u58 58) u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3506,(R (R Z7051 u71 71) u74 74),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3563,(R Z7084 u71 71),Z187⟩,⟨(R (R Z1280 u9 9) u57 57),Z4961,Z7691,(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2032 48),Z5455,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2680,(R Z6306 u77 77),Z2680,Z2680⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3756,(R (R Z7212 u58 58) u74 74),(R (R Z564 u67 67) u73 73)⟩,⟨Z1409,Z5077,Z1409,Z1409⟩,⟨Z2203,Z5642,Z2203,Z2203⟩,⟨Z2996,(R Z6560 u58 58),Z2996,Z2996⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4029,(R Z7350 u58 58),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1560 96),Z5189,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u37 Z2315 37),Z5813,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R Z3156 u117 117),Z6796,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z1036,Z4775,Z7491,Z1036⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5345,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R Z6080 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3394,(R (R Z6944 u70 70) u77 77),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z310,Z3616,(R Z7118 u71 71),Z310⟩,⟨Z1328,Z4985,(R Z7730 u58 58),Z1328⟩,⟨(R u112 Z2071 112),Z5480,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2819 119),Z6350,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R Z614 u74 74),Z3797,(R Z7246 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1444 96),Z5102,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z5674,Z2226,Z2226⟩,⟨Z3031,Z6648,Z3031,Z3031⟩⟩,⟨⟨Z920,Z4221,(R Z7396 u58 58),Z920⟩,⟨(R u96 Z1602 96),Z5242,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z5875,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3207,Z6832,Z3207,Z3207⟩⟩,⟨⟨(R Z1121 u54 54),Z4828,Z7525,(R Z1121 u54 54)⟩,⟨Z1830,Z5374,Z1830,Z1830⟩,⟨(R u113 Z2508 113),(R Z6130 u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,(R Z6982 u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z378,Z3651,(R Z7144 u71 71),Z378⟩,⟨Z1360,Z5013,(R Z7767 u58 58),Z1360⟩,⟨(R (R Z2134 u73 73) u97 97),Z5537,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z2866 u54 54),Z6409,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z690,Z3859,(R (R Z7280 u58 58) u74 74),Z690⟩,⟨Z1485,Z5127,Z1485,Z1485⟩,⟨Z2242,Z5719,Z2242,Z2242⟩,⟨(R Z3074 u58 58),(R Z6735 u71 71),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4549,(R (R Z7420 u58 58) u77 77),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1643 96),Z5277,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z5980,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6873,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z4906,(R Z7565 u58 58),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1860,Z5403,Z1860,Z1860⟩,⟨(R u113 Z2605 113),(R Z6190 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3464,(R Z7026 u70 70),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z518,Z3680,(R Z7187 u74 74),Z518⟩,⟨Z1388,Z5059,Z7832,Z1388⟩,⟨Z2170,Z5602,Z2170,Z2170⟩,⟨Z2942,Z6510,Z2942,Z2942⟩⟩,⟨⟨Z740,Z3877,Z7313,Z740⟩,⟨(R u32 Z1522 32),Z5156,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),Z5749,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3121,Z6768,Z3121,Z3121⟩⟩,⟨⟨Z1012,Z4741,(R Z7454 u77 77),Z1012⟩,⟨Z1712,Z5318,Z1712,Z1712⟩,⟨(R u112 Z2435 112),(R (R Z6032 u70 70) u71 71),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3327,(R (R Z6907 u70 70) u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u32 Z1221 32),Z4939,Z7599,(R u32 Z1221 32)⟩,⟨(R u37 Z1931 37),Z5433,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2659,Z6238,Z2659,Z2659⟩,⟨Z3515,(R Z7057 u71 71),Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3536,(R Z7067 u71 71),Z158⟩,⟨(R u96 Z1238 96),Z4945,(R Z7615 u58 58),(R u96 Z1238 96)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5438,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2669,Z6258,Z2669,Z2669⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3703,(R (R Z7193 u74 74) u77 77),(R (R Z534 u3 3) u9 9)⟩,⟨Z1396,Z5065,Z1396,Z1396⟩,⟨(R Z2185 u74 74),Z5610,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2984,Z6533,Z2984,Z2984⟩⟩,⟨⟨Z747,Z3882,Z7322,Z747⟩,⟨(R u32 Z1533 32),Z5167,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2292,Z5785,Z2292,Z2292⟩,⟨Z3132,(R Z6780 u77 77),Z3132,Z3132⟩⟩,⟨⟨Z1018,Z4752,(R Z7468 u77 77),Z1018⟩,⟨Z1749,Z5328,Z1749,Z1749⟩,⟨(R u48 Z2459 48),(R (R Z6042 u70 70) u77 77),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3337,(R Z6918 u70 70),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3575,(R (R Z7092 u58 58) u71 71),(R Z193 u66 66)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4969,Z7699,(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2044 48),Z5464,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2775 118),(R Z6322 u77 77),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z580,Z3762,(R Z7218 u74 74),Z580⟩,⟨(R u32 Z1414 32),Z5083,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2209,Z5654,Z2209,Z2209⟩,⟨Z3006,Z6578,Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4129,Z7360,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1575 32),Z5202,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z5834,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨(R Z3181 u58 58),Z6805,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z1041,Z4800,Z7499,Z1041⟩,⟨(R (R Z1813 u67 67) u97 97),Z5353,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2479 112),(R (R Z6102 u71 71) u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3417,(R Z6953 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3632,(R Z7126 u71 71),(R (R Z326 u3 3) u5 5)⟩,⟨Z1338,Z4995,(R Z7738 u58 58),Z1338⟩,⟨Z2084,Z5494,Z2084,Z2084⟩,⟨(R u119 Z2831 119),Z6361,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z628,Z3827,(R Z7255 u74 74),Z628⟩,⟨(R u96 Z1452 96),Z5115,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2231,Z5693,Z2231,Z2231⟩,⟨Z3038,Z6671,Z3038,Z3038⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4249,(R Z7402 u77 77),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1607 96),Z5258,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),(R Z5954 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3235 u55 55),Z6841,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z4857,Z7533,(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1845,Z5382,Z1845,Z1845⟩,⟨(R u113 Z2551 113),(R (R Z6158 u58 58) u71 71),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3447,(R Z6990 u70 70),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z404 u71 71),Z3658,(R (R Z7160 u58 58) u71 71),(R Z404 u71 71)⟩,⟨Z1373,Z5021,(R Z7784 u58 58),Z1373⟩,⟨Z2141,Z5565,Z2141,Z2141⟩,⟨(R u118 Z2879 118),Z6426,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u77 77),Z3864,(R Z7292 u74 74),(R (R (R Z718 u70 70) u74 74) u77 77)⟩,⟨(R u85 Z1497 85),Z5137,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2253 48),Z5729,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3086,(R Z6746 u71 71),Z3086,Z3086⟩⟩,⟨⟨Z992,Z4673,(R Z7437 u77 77),Z992⟩,⟨(R u96 Z1648 96),Z5298,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),Z5996,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6887 u70 70) u71 71),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u119 Z1192 119),Z4912,Z7582,(R u119 Z1192 119)⟩,⟨Z1870,Z5415,Z1870,Z1870⟩,⟨(R u113 Z2616 113),(R Z6206 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3493,(R (R Z7039 u71 71) u74 74),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3542,(R (R Z7072 u71 71) u77 77),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),Z4953,Z7621,(R u96 Z1245 96)⟩,⟨(R u37 Z1990 37),Z5444,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2673,(R Z6282 u58 58),Z2673,Z2673⟩⟩,⟨⟨Z545,Z3710,(R (R Z7200 u74 74) u77 77),Z545⟩,⟨Z1401,Z5069,Z1401,Z1401⟩,⟨Z2189,Z5619,Z2189,Z2189⟩,⟨Z2988,Z6542,Z2988,Z2988⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z3886,(R Z7329 u58 58),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1547 96),Z5177,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u37 Z2304 37),Z5796,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3138,(R Z6786 u77 77),Z3138,Z3138⟩⟩,⟨⟨Z1023,Z4758,(R (R Z7476 u58 58) u77 77),Z1023⟩,⟨(R (R Z1761 u66 66) u97 97),Z5333,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2464 48),(R Z6058 u70 70),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3359,(R Z6931 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z267,Z3589,(R Z7097 u71 71),Z267⟩,⟨(R (R Z1306 u73 73) u81 81),Z4978,Z7712,(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z5468,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z2780 118),(R Z6327 u77 77),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z588,Z3767,(R Z7225 u74 74),Z588⟩,⟨(R u32 Z1424 32),Z5092,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2214,Z5662,Z2214,Z2214⟩,⟨(R (R Z3021 u51 51) u57 57),Z6599,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z883,Z4173,Z7369,Z883⟩,⟨(R u32 Z1579 32),Z5213,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5859,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u118 Z3192 118),Z6811,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z4807,Z7515,(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1818,Z5357,Z1818,Z1818⟩,⟨(R u112 Z2483 112),(R Z6113 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3425,(R Z6961 u70 70),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z357,Z3639,(R Z7131 u71 71),Z357⟩,⟨Z1351,Z5003,(R Z7751 u58 58),Z1351⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5508,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6380,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3831,(R (R Z7262 u58 58) u74 74),(R (R Z643 u5 5) u9 9)⟩,⟨Z1466,Z5119,Z1466,Z1466⟩,⟨Z2235,Z5706,Z2235,Z2235⟩,⟨Z3047,(R Z6708 u58 58),Z3047,Z3047⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4389,(R Z7409 u77 77),(R (R Z960 u3 3) u51 51)⟩,⟨(R u32 Z1629 32),Z5262,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),(R Z5964 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u119 Z3251 119),(R Z6853 u58 58),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z1154,Z4868,Z7546,Z1154⟩,⟨Z1850,Z5389,Z1850,Z1850⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6166 u71 71),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3454,(R (R Z7006 u58 58) u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z475,Z3665,(R (R Z7171 u58 58) u71 71),Z475⟩,⟨Z1378,Z5036,(R Z7795 u58 58),Z1378⟩,⟨Z2158,Z5588,Z2158,Z2158⟩,⟨(R u113 Z2928 113),Z6448,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3870,(R Z7301 u77 77),(R (R Z723 u70 70) u74 74)⟩,⟨Z1505,Z5141,Z1505,Z1505⟩,⟨(R u48 Z2260 48),Z5738,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3103,(R Z6751 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z997,Z4697,(R Z7443 u77 77),Z997⟩,⟨(R u96 Z1652 96),Z5306,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),Z6006,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3320,(R (R Z6895 u70 70) u71 71),Z3320,Z3320⟩⟩,⟨⟨(R u32 Z1209 32),Z4920,Z7588,(R u32 Z1209 32)⟩,⟨(R u37 Z1885 37),Z5421,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2646,(R Z6212 u74 74),Z2646,Z2646⟩,⟨Z3500,(R (R Z7044 u71 71) u74 74),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3559,(R (R Z7080 u71 71) u77 77),Z184⟩,⟨(R Z1275 u9 9),Z4958,Z7632,(R Z1275 u9 9)⟩,⟨(R u119 Z2020 119),Z5449,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2677,(R Z6294 u77 77),Z2677,Z2677⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3733,(R Z7206 u74 74),(R (R Z560 u67 67) u73 73)⟩,⟨Z1406,Z5073,Z1406,Z1406⟩,⟨Z2200,Z5633,Z2200,Z2200⟩,⟨Z2993,Z6547,Z2993,Z2993⟩⟩,⟨⟨Z777,Z3993,Z7344,Z777⟩,⟨(R u96 Z1557 96),Z5184,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u37 Z2312 37),Z5806,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R Z3152 u117 117),(R Z6792 u77 77),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z1029,Z4769,(R (R Z7487 u58 58) u77 77),Z1029⟩,⟨Z1770,Z5342,Z1770,Z1770⟩,⟨(R u48 Z2471 48),(R Z6074 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3385,(R (R Z6939 u70 70) u77 77),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3613,(R (R Z7104 u58 58) u71 71),(R (R Z272 u2 2) u5 5)⟩,⟨Z1315,Z4982,(R Z7720 u58 58),Z1315⟩,⟨(R u112 Z2065 112),Z5474,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6342 u77 77),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z600,Z3774,(R Z7241 u74 74),Z600⟩,⟨(R u32 Z1431 32),Z5097,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2223,Z5667,Z2223,Z2223⟩,⟨Z3028,(R Z6643 u58 58),Z3028,Z3028⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4205,Z7382,(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1599 96),Z5235,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z5870,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u118 Z3202 118),Z6817,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z1112,Z4816,Z7521,Z1112⟩,⟨Z1825,Z5369,Z1825,Z1825⟩,⟨(R u49 Z2501 49),(R Z6119 u71 71),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3433,(R (R Z6968 u58 58) u70 70),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z372,Z3645,(R Z7139 u71 71),Z372⟩,⟨(R Z1357 u74 74),Z5007,Z7757,(R Z1357 u74 74)⟩,⟨(R Z2130 u97 97),Z5514,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2861 u54 54) u55 55),Z6399,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨Z678,Z3855,(R (R Z7275 u58 58) u74 74),Z678⟩,⟨Z1478,Z5123,Z1478,Z1478⟩,⟨Z2239,Z5713,Z2239,Z2239⟩,⟨Z3051,(R (R Z6731 u71 71) u74 74),Z3051,Z3051⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4509,(R Z7414 u77 77),(R (R Z983 u67 67) u81 81)⟩,⟨(R u32 Z1638 32),Z5266,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),Z5977,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3264,Z6868,Z3264,Z3264⟩⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z4903,(R Z7554 u58 58),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1854,Z5397,Z1854,Z1854⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6178 u74 74),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3460,(R Z7021 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z3672,(R Z7179 u74 74),(R (R Z483 u2 2) u9 9)⟩,⟨Z1383,Z5056,Z7822,Z1383⟩,⟨Z2165,Z5597,Z2165,Z2165⟩,⟨(R u113 Z2936 113),Z6498,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z737,Z3874,Z7309,Z737⟩,⟨Z1519,Z5146,Z1519,Z1519⟩,⟨(R u112 Z2274 112),Z5745,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3109,(R (R Z6761 u58 58) u74 74),Z3109,Z3109⟩⟩,⟨⟨Z1004,Z4734,(R (R Z7450 u58 58) u77 77),Z1004⟩,⟨(R u96 Z1656 96),Z5314,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),Z6022,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3324,(R (R (R Z6902 u70 70) u74 74) u77 77),Z3324,Z3324⟩⟩,⟨⟨(R u32 Z1216 32),Z4932,Z7595,(R u32 Z1216 32)⟩,⟨(R u37 (R (R Z1897 u5 5) u33 33) 37),Z5430,(R u37 (R (R Z1897 u5 5) u33 33) 37),(R u37 (R (R Z1897 u5 5) u33 33) 37)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6226 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3508,(R (R Z7052 u71 71) u74 74),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3564,(R Z7085 u71 71),(R (R Z188 u66 66) u67 67)⟩,⟨Z1281,Z4965,(R Z7694 u58 58),Z1281⟩,⟨(R u48 Z2035 48),Z5458,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u49 (R u37 Z2698 37) 49),(R Z6307 u77 77),(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩⟩,⟨⟨Z565,Z3758,(R Z7213 u74 74),Z565⟩,⟨Z1410,Z5078,Z1410,Z1410⟩,⟨Z2204,Z5646,Z2204,Z2204⟩,⟨Z2997,Z6561,Z2997,Z2997⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4049,Z7352,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1561 96),Z5192,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2318,Z5815,Z2318,Z2318⟩,⟨(R Z3157 u117 117),Z6797,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z1037,Z4779,Z7492,Z1037⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5346,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R (R Z6090 u58 58) u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3395,(R Z6946 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z320,Z3617,(R Z7119 u71 71),Z320⟩,⟨(R Z1330 u58 58),Z4986,(R Z7731 u58 58),(R Z1330 u58 58)⟩,⟨(R u112 Z2073 112),Z5481,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2820 119),Z6351,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z616,Z3799,(R Z7247 u74 74),Z616⟩,⟨(R u96 Z1445 96),Z5104,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,Z5675,Z2227,Z2227⟩,⟨Z3032,Z6650,Z3032,Z3032⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4229,Z7397,(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1603 96),Z5247,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),(R Z5879 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3211,Z6833,Z3211,Z3211⟩⟩,⟨⟨(R u85 Z1122 85),Z4840,(R Z7528 u58 58),(R u85 Z1122 85)⟩,⟨Z1834,Z5375,Z1834,Z1834⟩,⟨(R u113 Z2512 113),(R Z6134 u71 71),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3439,(R Z6983 u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z379,Z3652,(R Z7152 u71 71),Z379⟩,⟨Z1362,Z5014,Z7768,Z1362⟩,⟨(R (R Z2135 u73 73) u97 97),Z5540,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u119 (R u118 Z2867 118) 119),Z6410,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨Z692,Z3860,(R Z7281 u74 74),Z692⟩,⟨(R Z1487 u21 21),Z5128,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2243 48),Z5720,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3075 u58 58),(R Z6737 u71 71),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4569,(R Z7421 u77 77),(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1644 96),Z5278,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z5986,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6881 u58 58),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u119 Z1181 119),Z4907,Z7566,(R u119 Z1181 119)⟩,⟨Z1863,Z5407,Z1863,Z1863⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6191 u74 74),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3465,(R (R Z7034 u58 58) u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z519,Z3686,(R (R Z7188 u74 74) u77 77),Z519⟩,⟨Z1389,Z5060,(R Z7840 u58 58),Z1389⟩,⟨Z2176,Z5603,Z2176,Z2176⟩,⟨Z2973,(R Z6522 u58 58),Z2973,Z2973⟩⟩,⟨⟨Z741,Z3878,(R Z7317 u58 58),Z741⟩,⟨(R u32 Z1523 32),Z5158,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),Z5768,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3126 u57 57),Z6772,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z1014,Z4744,(R Z7455 u77 77),Z1014⟩,⟨Z1723,Z5319,Z1723,Z1723⟩,⟨(R u112 Z2436 112),(R (R Z6034 u70 70) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3328,(R (R Z6908 u70 70) u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u96 Z1229 96),Z4940,(R Z7602 u58 58),(R u96 Z1229 96)⟩,⟨(R u37 Z1933 37),Z5434,(R u37 Z1933 37),(R u37 Z1933 37)⟩,⟨Z2664,Z6242,Z2664,Z2664⟩,⟨Z3528,(R Z7058 u71 71),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3538,(R (R Z7068 u71 71) u77 77),Z159⟩,⟨(R u96 Z1241 96),Z4946,Z7616,(R u96 Z1241 96)⟩,⟨Z1977,Z5439,Z1977,Z1977⟩,⟨Z2670,Z6266,Z2670,Z2670⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3704,(R (R Z7195 u74 74) u77 77),(R (R Z536 u3 3) u9 9)⟩,⟨Z1397,Z5066,Z1397,Z1397⟩,⟨(R Z2186 u74 74),Z5611,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2985,Z6534,Z2985,Z2985⟩⟩,⟨⟨Z748,Z3883,Z7323,Z748⟩,⟨(R u32 Z1534 32),Z5169,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z5787,Z2295,Z2295⟩,⟨Z3134,(R Z6782 u77 77),Z3134,Z3134⟩⟩,⟨⟨Z1019,Z4754,(R (R Z7471 u58 58) u77 77),Z1019⟩,⟨Z1750,Z5330,Z1750,Z1750⟩,⟨(R u48 Z2461 48),(R Z6046 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3339,(R Z6919 u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z261,Z3577,(R Z7093 u71 71),Z261⟩,⟨(R Z1302 u81 81),Z4970,(R Z7702 u58 58),(R Z1302 u81 81)⟩,⟨(R u48 Z2045 48),Z5465,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2776 118),(R Z6324 u77 77),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z581,Z3763,(R Z7220 u74 74),Z581⟩,⟨(R u32 Z1418 32),Z5089,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2210,Z5656,Z2210,Z2210⟩,⟨Z3009,Z6580,Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4145,Z7361,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1576 32),Z5203,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2344 u77 77),Z5836,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3182 u54 54),Z6807,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u85 Z1070 85),Z4802,Z7500,(R u85 Z1070 85)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5354,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2480 112),(R (R Z6104 u71 71) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3418,(R (R Z6956 u58 58) u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z353,Z3633,(R Z7127 u71 71),Z353⟩,⟨Z1340,Z4996,Z7739,Z1340⟩,⟨(R (R Z2105 u9 9) u33 33),Z5498,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z2833 119),Z6373,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z634,Z3828,(R Z7256 u74 74),Z634⟩,⟨(R u96 Z1456 96),Z5116,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,Z5697,Z2232,Z2232⟩,⟨Z3044,Z6672,Z3044,Z3044⟩⟩,⟨⟨Z936,Z4293,(R Z7404 u77 77),Z936⟩,⟨(R u96 Z1608 96),Z5259,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),(R Z5956 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3236 u55 55),Z6846,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u118 Z1134 118),Z4858,(R Z7536 u58 58),(R u118 Z1134 118)⟩,⟨Z1846,Z5383,Z1846,Z1846⟩,⟨(R u113 Z2552 113),(R (R Z6159 u58 58) u71 71),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3449,(R Z6991 u70 70),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z405 u70 70),Z3660,(R Z7161 u71 71),(R Z405 u70 70)⟩,⟨Z1374,Z5022,Z7785,Z1374⟩,⟨Z2143,Z5583,Z2143,Z2143⟩,⟨(R u113 Z2921 113),Z6428,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u77 77),Z3866,(R Z7293 u77 77),(R (R (R Z719 u70 70) u74 74) u77 77)⟩,⟨Z1499,Z5138,Z1499,Z1499⟩,⟨(R u48 Z2254 48),Z5732,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3099,(R Z6748 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z993,Z4685,(R Z7438 u77 77),Z993⟩,⟨(R u96 Z1649 96),Z5303,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),Z6002,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3317,(R (R Z6888 u70 70) u71 71),Z3317,Z3317⟩⟩,⟨⟨Z1201,Z4914,(R Z7585 u58 58),Z1201⟩,⟨(R u37 Z1873 37),Z5416,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u113 Z2617 113),(R Z6207 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3495,(R (R Z7040 u71 71) u74 74),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3543,(R (R Z7075 u71 71) u77 77),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z4954,Z7622,(R u96 Z1247 96)⟩,⟨(R u37 Z1992 37),Z5445,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z2674,Z6286,Z2674,Z2674⟩⟩,⟨⟨Z548,Z3716,(R (R Z7201 u74 74) u77 77),Z548⟩,⟨Z1402,Z5070,Z1402,Z1402⟩,⟨Z2192,Z5624,Z2192,Z2192⟩,⟨Z2989,Z6543,Z2989,Z2989⟩⟩,⟨⟨(R Z773 u77 77),Z3973,Z7330,(R Z773 u77 77)⟩,⟨(R u96 Z1548 96),Z5178,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2305,Z5797,Z2305,Z2305⟩,⟨Z3141,(R Z6787 u77 77),Z3141,Z3141⟩⟩,⟨⟨Z1025,Z4760,(R Z7477 u77 77),Z1025⟩,⟨(R (R Z1762 u66 66) u97 97),Z5334,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2465 48),(R Z6062 u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3372,(R (R Z6932 u70 70) u77 77),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3591,(R Z7098 u71 71),(R (R Z268 u2 2) u5 5)⟩,⟨Z1307,Z4979,(R Z7715 u58 58),Z1307⟩,⟨(R u112 Z2058 112),Z5469,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6328 u77 77),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z590,Z3769,(R Z7226 u74 74),Z590⟩,⟨(R u32 Z1425 32),Z5093,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2217,Z5663,Z2217,Z2217⟩,⟨(R (R Z3023 u51 51) u57 57),Z6632,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z894,Z4177,Z7377,Z894⟩,⟨(R u32 Z1580 32),Z5217,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,Z5862,Z2348,Z2348⟩,⟨(R u118 Z3193 118),Z6812,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4808,Z7516,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1819,Z5362,Z1819,Z1819⟩,⟨(R u112 Z2484 112),(R Z6114 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3427,(R Z6962 u70 70),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z359,Z3641,(R (R Z7134 u58 58) u71 71),Z359⟩,⟨(R Z1354 u74 74),Z5004,Z7752,(R Z1354 u74 74)⟩,⟨Z2110,Z5511,Z2110,Z2110⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6390 u58 58),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3832,(R Z7263 u74 74),(R (R Z644 u5 5) u9 9)⟩,⟨Z1472,Z5120,Z1472,Z1472⟩,⟨Z2236,Z5707,Z2236,Z2236⟩,⟨Z3048,(R (R Z6716 u70 70) u77 77),Z3048,Z3048⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4401,(R Z7410 u77 77),(R (R Z962 u3 3) u51 51)⟩,⟨(R u32 Z1632 32),Z5263,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),Z5966,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u119 Z3252 119),Z6855,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z1165,Z4878,(R Z7549 u58 58),Z1165⟩,⟨Z1851,Z5391,Z1851,Z1851⟩,⟨(R u113 Z2556 113),(R Z6170 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,(R Z7008 u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z478,Z3666,(R Z7172 u71 71),Z478⟩,⟨Z1380,Z5041,Z7796,Z1380⟩,⟨(R Z2159 u58 58),Z5589,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u113 Z2930 113),Z6494,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z724,Z3871,(R (R Z7304 u58 58) u77 77),Z724⟩,⟨(R u85 Z1507 85),Z5143,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2261 48),Z5742,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3104,(R Z6753 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z998,Z4701,(R Z7444 u77 77),Z998⟩,⟨(R u96 Z1653 96),Z5309,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),Z6008,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3321,(R (R (R Z6898 u58 58) u70 70) u71 71),Z3321,Z3321⟩⟩,⟨⟨(R u32 Z1210 32),Z4921,Z7590,(R u32 Z1210 32)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z5422,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨Z2647,(R (R Z6221 u58 58) u74 74),Z2647,Z2647⟩,⟨Z3503,(R (R Z7047 u71 71) u74 74),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3560,(R (R Z7081 u71 71) u77 77),Z185⟩,⟨(R (R Z1278 u9 9) u57 57),Z4959,Z7688,(R (R Z1278 u9 9) u57 57)⟩,⟨(R (R Z2025 u71 71) u101 101),Z5453,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2678,(R Z6298 u77 77),Z2678,Z2678⟩⟩,⟨⟨(R Z561 u73 73),Z3739,(R Z7208 u74 74),(R Z561 u73 73)⟩,⟨Z1407,Z5075,Z1407,Z1407⟩,⟨Z2201,Z5637,Z2201,Z2201⟩,⟨Z2994,Z6548,Z2994,Z2994⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4005,Z7346,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1558 96),Z5185,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u37 Z2313 37),Z5809,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R Z3153 u117 117),Z6793,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z1031,Z4771,(R Z7488 u77 77),Z1031⟩,⟨(R (R Z1786 u33 33) u51 51),Z5343,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R Z6076 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3392,(R (R Z6940 u70 70) u77 77),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z308,Z3614,(R Z7105 u71 71),Z308⟩,⟨Z1321,Z4983,Z7721,Z1321⟩,⟨(R u112 Z2067 112),Z5475,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6346 u77 77),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R Z612 u74 74),Z3793,(R Z7242 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1432 32),Z5100,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2224,Z5671,Z2224,Z2224⟩,⟨Z3029,(R Z6644 u58 58),Z3029,Z3029⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4209,Z7386,(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1600 96),Z5236,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z5871,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3203,Z6829,Z3203,Z3203⟩⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z4817,Z7522,(R (R Z1117 u21 21) u54 54)⟩,⟨Z1827,Z5370,Z1827,Z1827⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z6126 u71 71),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3434,(R Z6969 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z374,Z3647,(R (R Z7142 u58 58) u71 71),Z374⟩,⟨(R Z1358 u74 74),Z5011,Z7758,(R Z1358 u74 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5520,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6400,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z679,Z3856,(R Z7276 u74 74),Z679⟩,⟨Z1479,Z5124,Z1479,Z1479⟩,⟨Z2240,Z5715,Z2240,Z2240⟩,⟨Z3052,(R Z6732 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R Z984 u81 81),Z4529,(R Z7416 u77 77),(R Z984 u81 81)⟩,⟨(R u32 Z1640 32),Z5267,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2401,Z5978,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6871 u58 58),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1173 u55 55),Z4904,Z7556,(R Z1173 u55 55)⟩,⟨Z1856,Z5398,Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R Z6182 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3462,(R (R Z7024 u58 58) u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z3675,(R (R Z7185 u58 58) u74 74),(R (R Z484 u2 2) u9 9)⟩,⟨Z1385,Z5057,(R Z7830 u58 58),Z1385⟩,⟨Z2167,Z5598,Z2167,Z2167⟩,⟨(R u113 Z2937 113),Z6499,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z738,Z3875,Z7310,Z738⟩,⟨(R u32 Z1520 32),Z5147,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),Z5746,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3115,(R Z6762 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z1005,Z4738,(R Z7451 u77 77),Z1005⟩,⟨(R u96 Z1657 96),Z5315,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),Z6026,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3325,(R (R Z6904 u70 70) u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u32 Z1218 32),Z4937,Z7596,(R u32 Z1218 32)⟩,⟨Z1924,Z5431,Z1924,Z1924⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6230 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3510,(R Z7054 u71 71),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3569,(R Z7086 u71 71),(R (R Z189 u66 66) u67 67)⟩,⟨Z1284,Z4966,Z7695,Z1284⟩,⟨(R u48 Z2038 48),Z5459,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2771 118),(R Z6308 u77 77),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z567,Z3759,(R Z7214 u74 74),Z567⟩,⟨Z1411,Z5079,Z1411,Z1411⟩,⟨Z2205,Z5649,Z2205,Z2205⟩,⟨Z2998,Z6566,Z2998,Z2998⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4053,Z7353,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1570,Z5196,Z1570,Z1570⟩,⟨Z2327,Z5816,Z2327,Z2327⟩,⟨Z3158,Z6799,Z3158,Z3158⟩⟩,⟨⟨Z1038,Z4783,Z7494,Z1038⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5347,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R (R Z6092 u58 58) u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3397,(R Z6948 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3618,(R Z7121 u71 71),(R (R Z321 u3 3) u5 5)⟩,⟨(R Z1333 u58 58),Z4990,Z7732,(R Z1333 u58 58)⟩,⟨(R u112 Z2074 112),Z5483,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z2821 119),Z6352,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z617 u74 74),Z3800,(R Z7248 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1446 96),Z5106,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2228,Z5679,Z2228,Z2228⟩,⟨Z3034,Z6652,Z3034,Z3034⟩⟩,⟨⟨(R Z931 u81 81),Z4233,(R Z7398 u77 77),(R Z931 u81 81)⟩,⟨(R u96 Z1604 96),Z5251,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),(R Z5895 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3223,(R Z6836 u58 58),Z3223,Z3223⟩⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z4848,Z7529,(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1840,Z5376,Z1840,Z1840⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6142 u71 71),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3443,(R Z6985 u70 70),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z3653,(R (R Z7155 u58 58) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1364,Z5015,Z7776,Z1364⟩,⟨Z2136,Z5541,Z2136,Z2136⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6412,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z694,Z3861,(R Z7282 u74 74),Z694⟩,⟨(R Z1488 u21 21),Z5129,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2247 48),Z5724,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3077,(R Z6739 u71 71),Z3077,Z3077⟩⟩,⟨⟨Z989,Z4601,(R Z7422 u77 77),Z989⟩,⟨(R u96 Z1645 96),Z5280,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),Z5990,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6882 u58 58),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u85 Z1185 85),Z4908,Z7578,(R u85 Z1185 85)⟩,⟨Z1865,Z5411,Z1865,Z1865⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z6194 u74 74),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3467,(R (R Z7035 u58 58) u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z522,Z3697,(R (R Z7189 u74 74) u77 77),Z522⟩,⟨Z1390,Z5062,(R Z7841 u58 58),Z1390⟩,⟨Z2179,Z5607,Z2179,Z2179⟩,⟨Z2978,(R Z6524 u58 58),Z2978,Z2978⟩⟩,⟨⟨Z742,Z3879,Z7318,Z742⟩,⟨(R u32 Z1530 32),Z5159,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),Z5781,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3127 u57 57),Z6773,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z1015,Z4746,(R (R Z7458 u58 58) u77 77),Z1015⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5320,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R (R Z6036 u70 70) u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3331,(R (R Z6910 u70 70) u74 74),Z3331,Z3331⟩⟩,⟨⟨(R u96 Z1232 96),Z4942,Z7603,(R u96 Z1232 96)⟩,⟨(R Z1950 u54 54),Z5435,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2665,Z6250,Z2665,Z2665⟩,⟨Z3531,(R Z7059 u71 71),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37493 ok37493)
