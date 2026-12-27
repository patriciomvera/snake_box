import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s24332 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6715317487938654404632) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 10805690382) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893197967) (lf 7748371185964799000602) (lf 13893197967) (lf 13893197967)) (lf 69827243630683)) (node (node (lf 918820095555379338) (lf 7822257242551085383708) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12685058227) (lf 14094180434) (lf 12685058227) (lf 12685058227)) (node (lf 5973401685) (lf 1126010965704917030) (lf 5973401685) (lf 5973401685)) (lf 3440913)) (node (node (lf 116560313417874) (lf 9371846801737359360040) (lf 116560313417874) (lf 116560313417874)) (node (lf 4094124077) (lf 9127116808) (lf 4094124077) (lf 4094124077)) (node (lf 14832738461) (lf 111058594103370) (lf 14832738461) (lf 14832738461)) (lf 3293511)) (node (node (lf 85837127663781805736280076) (lf 9372026963314640552008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14228750536) (lf 97866064740366) (lf 14228750536) (lf 14228750536)) (lf 138554573168812) (lf 3219847))) (node (node (node (lf 9740061028098951421956) (lf 6715371531134182948888) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 130303739076749) (lf 10805755926) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948557) (lf 134150754304026) (lf 16174948557) (lf 16174948557)) (lf 114852675792889672121417788)) (node (node (lf 113810124972175) (lf 9372026939125384740892) (lf 113810124972175) (lf 113810124972175)) (node (lf 30239992635415) (lf 16778535034) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711884953) (lf 11946344498) (lf 16711884953) (lf 16711884953)) (lf 3244315)) (node (node (lf 118209782161559) (lf 7600959373956556062766) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091053) (lf 801715507442368520) (lf 16980091053) (lf 16980091053)) (lf 14967038111) (lf 3293523)) (node (node (lf 52231030431767) (lf 9372026971011221946454) (lf 52231030431767) (lf 52231030431767)) (node (lf 14027399305) (lf 945833992576876558) (lf 14027399305) (lf 14027399305)) (lf 62129722695729) (lf 981870486714081308))) (node (node (node (lf 5033271307) (lf 6420178592157042720796) (lf 5033271307) (lf 5033271307)) (node (lf 7583703085) (lf 141297579786266) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 11006705700) (lf 1744981) (lf 1744981)) (lf 1056895)) (node (node (lf 82209907429036952849055752) (lf 9371765731446508404766) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 137449758998598) (lf 8120639543) (lf 8120639543)) (node (lf 122610245066955) (lf 129756465823826) (lf 122610245066955) (lf 122610245066955)) (lf 3260711)) (node (node (lf 32437673631771) (lf 7896044233139708969014) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325175) (lf 1062926485121449996) (lf 17114325175) (lf 17114325175)) (lf 1810593) (lf 3228003)) (node (node (lf 270367) (lf 1157502079175065608) (lf 270367) (lf 270367)) (node (lf 120410416455883) (lf 90170020102166) (lf 120410416455883) (lf 120410416455883)) (lf 139104933028053) (lf 7895909104260166680592))) (node (node (node (lf 42334217707533) (lf 6862963500321660567580) (lf 42334217707533) (lf 42334217707533)) (node (lf 1378133375302656034) (lf 141301337702438) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 2007253) (lf 13556596774) (lf 2007253) (lf 2007253)) (lf 3326211)) (node (node (lf 14161207443) (lf 8043708244528061857822) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487963) (lf 1157559260491448428) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389369947) (lf 7748542335944778924082) (lf 8389369947) (lf 8389369947)) (lf 3424565)) (node (node (lf 120407194820755) (lf 8043681238323460374586) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548473) (lf 5682272792713718054926) (lf 1548473) (lf 1548473)) (lf 1621361843598065704) (lf 3539313)) (node (node (lf 10773132748219717271556) (lf 9395511308) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 130305886871693) (lf 134150485868566) (lf 130305886871693) (lf 130305886871693)) (lf 2039929) (lf 7896026197850478526480)))) (node (node (node (node (lf 872488965) (lf 8043483061248158040088) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 909815644944941070) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965263) (lf 945840589646381082) (lf 7583965263) (lf 7583965263)) (lf 13946297033705294348346)) (node (node (lf 25840603766799) (lf 9297996768450533867548) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622757) (lf 1056872) (lf 12416622757) (lf 12416622757)) (node (lf 5973385241) (lf 7919697958) (lf 5973385241) (lf 5973385241)) (lf 3211543)) (node (node (lf 47830836387863) (lf 7896026213243641315372) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074909) (lf 1125974681820905480) (lf 4094074909) (lf 4094074909)) (lf 8523604059) (lf 3539273)) (node (node (lf 14832345243) (lf 9150566957436944203852) (lf 14832345243) (lf 14832345243)) (node (lf 47834058006599) (lf 9530310670) (lf 47834058006599) (lf 47834058006599)) (lf 2089201) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 8043618169236979400728) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709976289488437388) (lf 1157540563022135318) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948497) (lf 9002812833374113513498) (lf 16174948497) (lf 16174948497)) (lf 139105067180253)) (node (node (lf 927828394321764490) (lf 6862963501421172195358) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 93694038668630720082395158) (lf 97867340251186) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626206978075) (lf 852038) (lf 67626206978075) (lf 67626206978075)) (lf 3391773)) (node (node (lf 963870386017198226) (lf 9298086850338686091310) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228341791) (lf 6051171644292049518604) (lf 4228341791) (lf 4228341791)) (lf 778329) (lf 3539285)) (node (node (lf 86441664369572614550798350) (lf 9372026973210245202010) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 50033081294923) (lf 7748542316153569624078) (lf 50033081294923) (lf 50033081294923)) (lf 16175177937) (lf 5829855753602429288464))) (node (node (node (lf 9597722763) (lf 7379409283991684235292) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 141297579900954) (lf 11879702701) (lf 11879702701)) (node (lf 1531287651155116117) (lf 137449960325156) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 2105599)) (node (node (lf 114908697043081) (lf 7822257243650597011486) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825541145) (lf 141300801011786) (lf 3825541145) (lf 3825541145)) (node (lf 138003407855819) (lf 15838576744) (lf 138003407855819) (lf 138003407855819)) (lf 3522857)) (node (node (lf 32437673615371) (lf 7896107283534492270646) (lf 32437673615371) (lf 32437673615371)) (node (lf 516157) (lf 9395814412) (lf 516157) (lf 516157)) (lf 2105553) (lf 3178857)) (node (node (lf 1319071) (lf 801729253485199368) (lf 1319071) (lf 1319071)) (node (lf 981897982156300426) (lf 82468070014998) (lf 981897982156300426) (lf 981897982156300426)) (lf 138555110105300) (lf 7379409277394614468624))) (node (node (node (lf 81000834017446539126980612) (lf 6862972507520915324956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100067639189650) (lf 11945787425) (lf 100067639189650) (lf 100067639189650)) (node (lf 65426781003847) (lf 16375513126) (lf 65426781003847) (lf 65426781003847)) (lf 3482023)) (node (node (lf 10537345171) (lf 8043735266125826129950) (lf 10537345171) (lf 10537345171)) (node (lf 11585104751533025091634) (lf 630578717172793352) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241820701) (lf 945853785262669874) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 120409073868939) (lf 8043744288718243676218) (lf 120409073868939) (lf 120409073868939)) (node (lf 1515697) (lf 675618017350172686) (lf 1515697) (lf 1515697)) (lf 1630370142566047818) (lf 3211639)) (node (node (lf 12080971941) (lf 909815644810723340) (lf 12080971941) (lf 12080971941)) (node (lf 15906480269) (lf 7453286328980669349910) (lf 15906480269) (lf 15906480269)) (lf 113643749955258445145505848) (lf 7600977371862391160848)))) (node (node (node (node (lf 13745036271621) (lf 6862900447727854010392) (lf 13745036271621) (lf 13745036271621)) (node (lf 1417261) (lf 1062938032275816462) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 84670314496026) (lf 5436448785) (lf 5436448785)) (lf 1144052860663316666)) (node (node (lf 43432789794827) (lf 8043699236229295472668) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443154597) (lf 15838748780) (lf 16443154597) (lf 16443154597)) (node (lf 14564384981) (lf 1126029657402867750) (lf 14564384981) (lf 14564384981)) (lf 3326231)) (node (node (lf 10256777044239291973655) (lf 8043699245025388494892) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8389107741) (lf 115457848393736) (lf 8389107741) (lf 8389107741)) (lf 6375989279) (lf 3293515)) (node (node (lf 1302559) (lf 9372081008709192351820) (lf 1302559) (lf 1302559)) (node (lf 1468220762355195970) (lf 137448483930126) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 17114734767) (lf 3539325))) (node (node (node (lf 92369178460297) (lf 7896161310237346398232) (lf 92369178460297) (lf 92369178460297)) (node (lf 1360121175547961358) (lf 10335035418) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 1522263958689046594) (lf 11006165028) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 2089087)) (node (node (lf 9346855575561) (lf 6862972508620426952734) (lf 9346855575561) (lf 9346855575561)) (node (lf 855785096552530070) (lf 141300800766022) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 67626341195803) (lf 16778215494) (lf 67626341195803) (lf 67626341195803)) (lf 3359007)) (node (node (lf 84628054252200188107210760) (lf 9372026949020989390894) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341879) (lf 82472767504396) (lf 8523341879) (lf 8523341879)) (lf 1827037) (lf 3408225)) (node (node (lf 122606218076311) (lf 9372063014101892137072) (lf 122606218076311) (lf 122606218076311)) (node (lf 50033081278475) (lf 945833994053369870) (lf 50033081278475) (lf 50033081278475)) (lf 68727597867093) (lf 7526956208386795044880))) (node (node (node (lf 13624270987) (lf 7895918118056491204636) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 311329) (lf 11879686289) (lf 11879686289)) (node (lf 16443416787) (lf 909817292601770020) (lf 16443416787) (lf 16443416787)) (lf 3162371)) (node (node (lf 7674638256168252850312) (lf 9297996769550045495326) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 141301337882706) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675210) (lf 134156257230956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3506479)) (node (node (lf 10404224882845128286218) (lf 8855401025763917086774) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 499761) (lf 129751768203276) (lf 499761) (lf 499761)) (lf 876579) (lf 3457387)) (node (node (lf 303139) (lf 88519813693448) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 82471291240470) (lf 1679437) (lf 1679437)) (lf 1135043461982617780) (lf 8043492064049366286352))) (node (node (node (lf 95118293049483) (lf 8043591149838238384156) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638579237) (lf 573473) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 111055641034790) (lf 65426780905495) (lf 65426780905495)) (lf 3178761)) (node (node (lf 14295670931) (lf 9371927861033094037534) (lf 14295670931) (lf 14295670931)) (node (lf 138001260109979) (lf 6567680476157833232392) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853205) (lf 111057654333510) (lf 14832853205) (lf 14832853205)) (lf 3473729)) (node (node (lf 8043618172539944263818) (lf 8855419042361449857082) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2105521) (lf 693632415859687438) (lf 2105521) (lf 2105521)) (lf 62129722466349) (lf 3342711)) (node (node (lf 1324087979945549858) (lf 1157554856002420748) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 52232104534087) (lf 909809593067552790) (lf 52232104534087) (lf 52232104534087)) (lf 140754200232120) (lf 9150512881256066826256)))) (node (node (node (node (lf 40133852209157) (lf 7895918115857467949080) (lf 40133852209157) (lf 40133852209157)) (node (lf 11068532865974057410572) (lf 78073983582222) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027448525) (lf 111061009776666) (lf 14027448525) (lf 14027448525)) (lf 68727732084845)) (node (node (lf 9961593097067841052682) (lf 8855419025868775440412) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 31339772698647) (lf 1319030) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368585) (lf 115460666966066) (lf 14564368585) (lf 14564368585)) (lf 3473689)) (node (node (lf 100615582834835) (lf 9372080991117006307372) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058221) (lf 9127772168) (lf 12685058221) (lf 12685058221)) (lf 17114587355) (lf 3490125)) (node (node (lf 34636696870927) (lf 9372081013107238862932) (lf 34636696870927) (lf 34636696870927)) (node (lf 57730333745223) (lf 801718805977251854) (lf 57730333745223) (lf 57730333745223)) (lf 1695919) (lf 3473791))) (node (node (node (lf 900812294652559497) (lf 9372062965723380514840) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288719377) (lf 88521021374490) (lf 3288719377) (lf 3288719377)) (node (lf 119861130461395) (lf 97867541135396) (lf 119861130461395) (lf 119861130461395)) (lf 17114816703)) (node (node (lf 44531361898505) (lf 8043591150937750011934) (lf 44531361898505) (lf 44531361898505)) (node (lf 104465954168982) (lf 129753177489478) (lf 104465954168982) (lf 104465954168982)) (node (lf 67626072629275) (lf 134153975529546) (lf 67626072629275) (lf 67626072629275)) (lf 3309861)) (node (node (lf 14563877015) (lf 9371864822732938641460) (lf 14563877015) (lf 14563877015)) (node (lf 12819325111) (lf 9395552268) (lf 12819325111) (lf 12819325111)) (lf 1826977) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 88520216551438) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99739700883462732043010058) (lf 1098956382323769358) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1675407239156768852) (lf 9150269686876188377104))) (node (node (node (lf 15944059559941) (lf 9297870667660967264284) (lf 15944059559941) (lf 15944059559941)) (node (lf 16174686353) (lf 10805100582) (lf 16174686353) (lf 16174686353)) (node (lf 1777877) (lf 9224434976534976888868) (lf 1777877) (lf 1777877)) (lf 3252619)) (node (node (lf 1466515) (lf 7600977379558972555294) (lf 1466515) (lf 1466515)) (node (lf 12416524441) (lf 1126015366369067090) (lf 12416524441) (lf 12416524441)) (node (lf 9224362949183415074970) (lf 137455329034356) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277107)) (node (node (lf 102815008792731) (lf 9371927874227233570870) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564861) (lf 7453286323483111211020) (lf 1564861) (lf 1564861)) (lf 62129453998121) (lf 3441009)) (node (node (lf 24741763391493) (lf 1157559253780561928) (lf 24741763391493) (lf 24741763391493)) (node (lf 14027432139) (lf 111060741341206) (lf 14027432139) (lf 14027432139)) (lf 69826975031351) (lf 7379481334988652527632))) (node (node (node (lf 112710479126669) (lf 9371765730346996776988) (lf 112710479126669) (lf 112710479126669)) (node (lf 93091568025198314593337380) (lf 13557309514) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999917878962176150) (lf 945866977925742630) (lf 999917878962176150) (lf 999917878962176150)) (lf 3244303)) (node (node (lf 14295670941) (lf 6863008542915004121128) (lf 14295670941) (lf 14295670941)) (node (lf 1126004373065261210) (lf 693629111956094984) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832804045) (lf 1098993765584617542) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 33537051025421) (lf 9372026955618059157562) (lf 33537051025421) (lf 33537051025421)) (node (lf 614467) (lf 78072305205262) (lf 614467) (lf 614467)) (lf 139104396091565) (lf 3473785)) (node (node (lf 22542605918217) (lf 725164211931660302) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300559) (lf 945838392099880982) (lf 114912858300559) (lf 114912858300559)) (lf 69827377979451) (lf 9372062961325334003728))))) (node (node (node (node (node (lf 1161964990027087876) (lf 6862891440528599253016) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 57728185999369) (lf 9530515470) (lf 57728185999369) (lf 57728185999369)) (node (lf 14966972559) (lf 9224110711864247484442) (lf 14966972559) (lf 14966972559)) (lf 69827243630651)) (node (node (lf 918828892453707914) (lf 8043618171436002656284) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12148170917) (lf 17248698450) (lf 12148170917) (lf 12148170917)) (node (lf 8120901719) (lf 115456640434214) (lf 8120901719) (lf 8120901719)) (lf 3457297)) (node (node (lf 116560313417880) (lf 9371864816135868874792) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124061) (lf 909801896485896200) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 115456640614482) (lf 16980353181) (lf 16980353181)) (lf 3342663)) (node (node (lf 10478164998020239958028) (lf 9372081006510169096264) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1671368) (lf 9530032142) (lf 1671368) (lf 1671368)) (lf 131957301805228) (lf 3244411))) (node (node (node (lf 9740205143287027277828) (lf 7527046284777389129752) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 846773498580074636) (lf 17248206870) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432081) (lf 10335731738) (lf 14027432081) (lf 14027432081)) (lf 114852675792886373586534460)) (node (node (lf 113810124955787) (lf 9372062967922403770396) (lf 113810124955787) (lf 113810124955787)) (node (lf 65424633258023) (lf 17249026170) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 137450899849266) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 118209782210711) (lf 7600977388355065577518) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091037) (lf 801715508381892616) (lf 16980091037) (lf 16980091037)) (lf 17114587343) (lf 3342675)) (node (node (lf 52231030431759) (lf 9372062999808240975958) (lf 52231030431759) (lf 52231030431759)) (node (lf 14564270217) (lf 78072305467406) (lf 14564270217) (lf 14564270217)) (lf 13577380161132188794928) (lf 837756396606275614))) (node (node (node (lf 1812062219) (lf 6641539521041959993372) (lf 1812062219) (lf 1812062219)) (node (lf 3288670225) (lf 1062938033081122842) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045651) (lf 129753378816036) (lf 64327672045651) (lf 64327672045651)) (lf 1056893)) (node (node (lf 79724190736521) (lf 7379535385880762466334) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639465) (lf 945866983227408458) (lf 3825639465) (lf 3825639465)) (node (lf 138003676356811) (lf 134154512400466) (lf 138003676356811) (lf 138003676356811)) (lf 3309863)) (node (node (lf 50029859676187) (lf 8043618185729653817398) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226783) (lf 76973733101580) (lf 12819226783) (lf 12819226783)) (lf 1777873) (lf 3260771)) (node (node (lf 270365) (lf 725164211529007112) (lf 270365) (lf 270365)) (node (lf 113813212455051) (lf 7453223278585886048278) (lf 113813212455051) (lf 113813212455051)) (lf 139104933028021) (lf 8043483056850111528976))) (node (node (node (lf 42333143932933) (lf 7600833263271384809500) (lf 42333143932933) (lf 42333143932933)) (node (lf 1378133375436873762) (lf 141303619682342) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1761367) (lf 14093533222) (lf 1761367) (lf 1761367)) (lf 3350935)) (node (node (lf 12013756563) (lf 8855364983772758523934) (lf 12013756563) (lf 12013756563)) (node (lf 67624059232283) (lf 129753177571436) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869853) (lf 909824988243640370) (lf 6241869853) (lf 6241869853)) (lf 3359031)) (node (node (lf 102815008776331) (lf 8043699252721969889338) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548465) (lf 82472901722126) (lf 1548465) (lf 1548465)) (lf 8255283307) (lf 3178869)) (node (node (lf 99517413531813) (lf 10805673996) (lf 99517413531813) (lf 99517413531813)) (node (lf 15906513101) (lf 10067296278) (lf 15906513101) (lf 15906513101)) (lf 66528440393833) (lf 9371765723749927010320)))) (node (node (node (node (lf 2483101701) (lf 9297861658262689251352) (lf 2483101701) (lf 2483101701)) (node (lf 101166882300068) (lf 945844441963970574) (lf 101166882300068) (lf 101166882300068)) (node (lf 5436465169) (lf 84669374971930) (lf 5436465169) (lf 5436465169)) (lf 140204713140443)) (node (node (lf 43432789811215) (lf 9371783744745506291740) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443187381) (lf 2105448) (lf 16443187381) (lf 16443187381)) (node (lf 8120901705) (lf 137447141605414) (lf 8120901705) (lf 8120901705)) (lf 3227927)) (node (node (lf 47832447049751) (lf 9371765739143089799212) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 97865662087176) (lf 8389107765) (lf 8389107765)) (lf 6376087583) (lf 3195211)) (node (node (lf 12684861581) (lf 9298140910026889052236) (lf 12684861581) (lf 12684861581)) (node (lf 12027664488512367419458) (lf 129751902421006) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1974479) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 7896125281440327368728) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 141297311350806) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1062934181703106586) (lf 1728595) (lf 1728595)) (lf 9445872513900345000124)) (node (node (lf 927837191354318991) (lf 7527046288075924013086) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 93696104730989123407757334) (lf 97867340365874) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232909905995) (lf 15838576710) (lf 52232909905995) (lf 52232909905995)) (lf 3440925)) (node (node (lf 963870386419859607) (lf 8855401021365870575662) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341883) (lf 639588115450806284) (lf 8523341883) (lf 8523341883)) (lf 778321) (lf 3359067)) (node (node (lf 86441664369572614550765582) (lf 9298276025712291807322) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 58829979623499) (lf 909805197034340366) (lf 58829979623499) (lf 58829979623499)) (lf 16175177905) (lf 6346364587667236257808))) (node (node (node (lf 10403029131) (lf 7526983236581629083676) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 11006148641) (lf 11879702697) (lf 11879702697)) (node (lf 14564368595) (lf 90167872897060) (lf 14564368595) (lf 14564368595)) (lf 2105597)) (node (node (lf 114910844559497) (lf 8043618172535514284062) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639529) (lf 1157559258209747018) (lf 8120639529) (lf 8120639529)) (node (lf 120410684874907) (lf 16375513192) (lf 120410684874907) (lf 120410684874907)) (lf 3391789)) (node (node (lf 50029859659787) (lf 9371846809433940754486) (lf 50029859659787) (lf 50029859659787)) (node (lf 516153) (lf 111060070252556) (lf 516153) (lf 516153)) (lf 1712289) (lf 3211625)) (node (node (lf 1319069) (lf 909815644542287880) (lf 1319069) (lf 1319069)) (node (lf 113263389532298) (lf 909809593067290646) (lf 113263389532298) (lf 113263389532298)) (lf 138555110105268) (lf 7526983229984559317008))) (node (node (node (lf 86321394720907) (lf 7600842270470639566876) (lf 86321394720907) (lf 86321394720907)) (node (lf 102266662445202) (lf 11946696754) (lf 102266662445202) (lf 102266662445202)) (node (lf 47834326425623) (lf 966694) (lf 47834326425623) (lf 47834326425623)) (lf 3514795)) (node (node (lf 12147957907) (lf 8855419026968287068190) (lf 12147957907) (lf 12147957907)) (node (lf 11585104751533025091610) (lf 76974940848136) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8389369933) (lf 945853786202193970) (lf 8389369933) (lf 8389369933)) (lf 3375425)) (node (node (lf 6862900449933387776138) (lf 9150548933142830039098) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515681) (lf 693632410490978318) (lf 1515681) (lf 1515681)) (lf 1941613) (lf 3252619)) (node (node (lf 12081004709) (lf 945844441829752844) (lf 12081004709) (lf 12081004709)) (node (lf 8707854109071898132620) (lf 7748434234160559046678) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 113643749955257345633878072) (lf 7896125277042280857616)))) (node (node (node (node (lf 22541129293829) (lf 7379409281792660979736) (lf 22541129293829) (lf 22541129293829)) (node (lf 33538124849165) (lf 1157554856136638478) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965257) (lf 1125984577425555482) (lf 7583965257) (lf 7583965257)) (lf 138555311210682)) (node (node (lf 43433863536651) (lf 9371864809538799108124) (lf 43433863536651) (lf 43433863536651)) (node (lf 9002857885867424759972) (lf 17248911468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 137447141720102) (lf 14564384969) (lf 14564384969)) (lf 3375385)) (node (node (lf 1252047979033067543) (lf 9371864818334892130348) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107373) (lf 9127657480) (lf 12685107373) (lf 12685107373)) (lf 8523603999) (lf 3342667)) (node (node (lf 17044242358287) (lf 9372062995410194464846) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757849154) (lf 801718803695550478) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 16174932143) (lf 3359103))) (node (node (node (lf 109961364504713) (lf 9150548914451132366872) (lf 109961364504713) (lf 109961364504713)) (node (lf 11142112670088899641358) (lf 10805788698) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1522266157712302146) (lf 90164651409444) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 14093889002893577470046)) (node (node (lf 26939175854093) (lf 7379481342685233922078) (lf 26939175854093) (lf 26939175854093)) (node (lf 104465954169010) (lf 115459526115398) (lf 104465954169010) (lf 104465954169010)) (node (lf 67626072694859) (lf 115462277578826) (lf 67626072694859) (lf 67626072694859)) (lf 3408159)) (node (node (lf 10330573028833030774792) (lf 9372062977818008420398) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228243487) (lf 693631310979350540) (lf 4228243487) (lf 4228243487)) (lf 1827033) (lf 3440993)) (node (node (lf 105014031999119) (lf 9372081028500401651824) (lf 105014031999119) (lf 105014031999119)) (node (lf 58829174300683) (lf 9002956941965119864846) (lf 58829174300683) (lf 58829174300683)) (lf 68727597867061) (lf 7600743184681767469072))) (node (node (node (lf 13624369291) (lf 8043492070646436053020) (lf 13624369291) (lf 13624369291)) (node (lf 16174686381) (lf 1318950) (lf 16174686381) (lf 16174686381)) (node (lf 1745107) (lf 9224281854147646013476) (lf 1745107) (lf 1745107)) (lf 3195139)) (node (node (lf 7674638256168252833928) (lf 9371783745845017919518) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 1157559258746617938) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 15838658668) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3162419)) (node (node (lf 10404368998033204142090) (lf 9150548930943806783542) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 499745) (lf 134149814779916) (lf 499745) (lf 499745)) (lf 194620672196642) (lf 3178861)) (node (node (lf 319523) (lf 141296371826696) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 1125982378402299926) (lf 59928551710733) (lf 59928551710733)) (lf 69827109511255) (lf 6715371526736136437776))) (node (node (node (lf 112710479093899) (lf 6863008536317934354460) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538661834789) (lf 1318982) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609976631447) (lf 115454224416806) (lf 122609976631447) (lf 122609976631447)) (lf 3211529)) (node (node (lf 12147990681) (lf 9372026940224896368670) (lf 12147990681) (lf 12147990681)) (node (lf 855787295844221082) (lf 7748272096877392019464) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853197) (lf 111058593857606) (lf 14832853197) (lf 14832853197)) (lf 3506497)) (node (node (lf 8043618171440365453450) (lf 9150566947541339553850) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2105505) (lf 90169483231246) (lf 2105505) (lf 2105505)) (lf 68726792233005) (lf 3408249)) (node (node (lf 1324087980348203042) (lf 1098966829160628236) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 43435743043599) (lf 7748542320551616135190) (lf 43435743043599) (lf 43435743043599)) (lf 2056315) (lf 9298086833846011674640)))) (node (node (node (node (lf 22541666230281) (lf 8043492068447412797464) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421238059478307602444) (lf 1157562552718147598) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448521) (lf 115459056353306) (lf 14027448521) (lf 14027448521)) (lf 114852675792889672658419804)) (node (node (lf 9961593105863934074890) (lf 9150566931048665137180) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 65424767508503) (lf 1056886) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711885013) (lf 11946229810) (lf 16711885013) (lf 16711885013)) (lf 3490073)) (node (node (lf 118207768879251) (lf 7896026214343152943150) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058205) (lf 137448081276936) (lf 12685058205) (lf 12685058205)) (lf 14967070879) (lf 3195219)) (node (node (lf 52228882915343) (lf 9298140915524447191126) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259986953) (lf 9002812826777043746830) (lf 57729259986953) (lf 57729259986953)) (lf 17114456239) (lf 3506559))) (node (node (node (lf 1138699) (lf 9372080980121890029592) (lf 1138699) (lf 1138699)) (node (lf 7583703087) (lf 909815645750247450) (lf 7583703087) (lf 7583703087)) (node (lf 117661972979858) (lf 11006427172) (lf 117661972979858) (lf 117661972979858)) (lf 17114587327)) (node (node (lf 44531361882121) (lf 6863008537417445982238) (lf 44531361882121) (lf 44531361882121)) (node (lf 104465887019158) (lf 141303619682374) (lf 104465887019158) (lf 104465887019158)) (node (lf 104576584825608357357895706) (lf 13556957258) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326245)) (node (node (lf 12416393353) (lf 9372026952319524274228) (lf 12416393353) (lf 12416393353)) (node (lf 12819325087) (lf 76970511876108) (lf 12819325087) (lf 12819325087)) (lf 1810649) (lf 3539297)) (node (node (lf 8191210140627843104910) (lf 1319041) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99740291179273090748661770) (lf 693636808537489430) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1675407239156768820) (lf 5829873768000938803216))) (node (node (node (lf 42332338626565) (lf 9371657643955939688476) (lf 42332338626565) (lf 42332338626565)) (node (lf 1466419) (lf 17247551526) (lf 1466419) (lf 1466419)) (node (lf 16443449557) (lf 1125990074984349732) (lf 16443449557) (lf 16443449557)) (lf 3260675)) (node (node (lf 1728659) (lf 7896125284738862252062) (lf 1728659) (lf 1728659)) (node (lf 16711622825) (lf 141303082745960) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956382669815962) (lf 16778215542) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309875)) (node (node (lf 102814874558611) (lf 9372026953419035902006) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564857) (lf 7748434228663000907788) (lf 1564857) (lf 1564857)) (lf 66527500509225) (lf 3457393)) (node (node (lf 29139809902597) (lf 88519813808136) (lf 29139809902597) (lf 29139809902597)) (node (lf 14832738507) (lf 115458787917846) (lf 14832738507) (lf 14832738507)) (lf 1684415537923154006) (lf 7527055287578597376016))) (node (node (node (lf 112711552868493) (lf 7379535384781250838556) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716799950966136882) (lf 13557047370) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 118761685926038) (lf 111057654333478) (lf 118761685926038) (lf 118761685926038)) (lf 3293455)) (node (node (lf 98966516727954) (lf 7896026211044618059816) (lf 98966516727954) (lf 98966516727954)) (node (lf 1126003273486450842) (lf 84671522357256) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980353237) (lf 7919697990) (lf 16980353237) (lf 16980353237)) (lf 3211591)) (node (node (lf 51129237069837) (lf 9372062984415078187066) (lf 51129237069837) (lf 51129237069837)) (node (lf 680003) (lf 1062927584633077774) (lf 680003) (lf 680003)) (lf 132507057627309) (lf 3506553)) (node (node (lf 57727112241189) (lf 88520215805966) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448463) (lf 1098960780370280470) (lf 14027448463) (lf 14027448463)) (lf 68727732002907) (lf 9372080975723843518480))))) (node (node (node (node (node (lf 1204363) (lf 7526974227183351070744) (lf 1204363) (lf 1204363)) (node (lf 89464347826477860678565896) (lf 17248141326) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 999913480378728590) (lf 10335076378) (lf 999913480378728590) (lf 999913480378728590)) (lf 69827243499579)) (node (node (lf 918828892453732493) (lf 8855274910680699322396) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702322573477) (lf 852001) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385289) (lf 1126015363751493670) (lf 5973385289) (lf 5973385289)) (lf 3490065)) (node (node (lf 1237015) (lf 9372026945722454507560) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 1062924286098194440) (lf 8389107771) (lf 8389107771)) (lf 6376087639) (lf 3408201)) (node (node (lf 10537361549) (lf 9371900864724097204300) (lf 10537361549) (lf 10537361549)) (node (lf 1736904) (lf 111060204470286) (lf 1736904) (lf 1736904)) (lf 138554371571884) (lf 3277179))) (node (node (node (lf 9740205152083120300036) (lf 7600842268271616311320) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1062952877965025444) (lf 1157522970835828758) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16174948553) (lf 137449289236506) (lf 16174948553) (lf 16174948553)) (lf 139105067245805)) (node (node (lf 113811198828687) (lf 9372080982320913285148) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633258007) (lf 97867339972658) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626206978131) (lf 13556596806) (lf 67626206978131) (lf 67626206978131)) (lf 3293467)) (node (node (lf 819742003801809042) (lf 8043708253324154880046) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228341815) (lf 945830696458010632) (lf 4228341815) (lf 4228341815)) (lf 17114587295) (lf 3391829)) (node (node (lf 86441664234464075638292494) (lf 9372081014206750490710) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 118761216090248) (lf 1062927584633339918) (lf 118761216090248) (lf 118761216090248)) (lf 13577380161131920359472) (lf 1144046255204073507))) (node (node (node (lf 5033287691) (lf 6715326497336932417564) (lf 5033287691) (lf 5033287691)) (node (lf 7583703081) (lf 1157559254988521498) (lf 7583703081) (lf 7583703081)) (node (lf 1531274456747122770) (lf 134151425392676) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 1056889)) (node (node (lf 97316511015049) (lf 7527109338470707314718) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639449) (lf 1157540566511796298) (lf 3825639449) (lf 3825639449)) (node (lf 122610245001371) (lf 14093828178) (lf 122610245001371) (lf 122610245001371)) (lf 3326247)) (node (node (lf 50029725442059) (lf 8855274924974350483510) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325151) (lf 1125976880844161036) (lf 17114325151) (lf 17114325151)) (lf 2105561) (lf 3309923)) (node (node (lf 270361) (lf 9127075848) (lf 270361) (lf 270361)) (node (lf 120410282221707) (lf 738672810179985430) (lf 120410282221707) (lf 120410282221707)) (lf 136905641074869) (lf 6346391609265000529936))) (node (node (node (lf 42334217805837) (lf 8043555121041219354652) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816619602099) (lf 10805493798) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 852006) (lf 48934106587207) (lf 48934106587207)) (lf 3416479)) (node (node (lf 14161240211) (lf 9150512888952648220702) (lf 14161240211) (lf 14161240211)) (node (lf 67624193450011) (lf 1157562559563251828) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241820749) (lf 9002920932959310135346) (lf 6241820749) (lf 6241820749)) (lf 3522871)) (node (node (lf 120407194820747) (lf 8043708259921224646714) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548449) (lf 675618014128947214) (lf 1548449) (lf 1548449)) (lf 7315742795) (lf 3195253)) (node (node (lf 98967590600869) (lf 17248124940) (lf 98967590600869) (lf 98967590600869)) (node (lf 15906611405) (lf 137449020801046) (lf 15906611405) (lf 15906611405)) (lf 66528440295481) (lf 8043618164838932889616)))) (node (node (node (node (lf 2483134469) (lf 6420178589958019465240) (lf 2483134469) (lf 2483134469)) (node (lf 101166882300040) (lf 88520216346638) (lf 101166882300040) (lf 101166882300040)) (node (lf 5436448841) (lf 1062934181702844442) (lf 5436448841) (lf 5436448841)) (lf 139654890217690)) (node (node (lf 43433863553039) (lf 8043681221830785957916) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058213) (lf 15838576673) (lf 12685058213) (lf 12685058213)) (node (lf 5973286937) (lf 1099008059235991590) (lf 5973286937) (lf 5973286937)) (lf 3277079)) (node (node (lf 1252030385236410391) (lf 8043618180232095678508) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094009373) (lf 9127378952) (lf 4094009373) (lf 4094009373)) (lf 6376054863) (lf 3244363)) (node (node (lf 14832345229) (lf 9372026965513663807564) (lf 14832345229) (lf 14832345229)) (node (lf 12027664488512367419458) (lf 134149948997646) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1974447) (lf 3441021))) (node (node (node (lf 110512261177481) (lf 9371864807339775852568) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941189316623) (lf 1157559254720086038) (lf 26941189316623) (lf 26941189316623)) (node (lf 50033618231379) (lf 1098962979258941466) (lf 50033618231379) (lf 50033618231379)) (lf 9445872513899808129212)) (node (node (lf 927837191354310794) (lf 7895981169550786134046) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 101717107957911) (lf 141299190513714) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626341195859) (lf 16375513158) (lf 67626341195859) (lf 67626341195859)) (lf 3473693)) (node (node (lf 1253401) (lf 9150548926545760272430) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 78074720927756) (lf 4228309039) (lf 4228309039)) (lf 761937) (lf 3318163)) (node (node (lf 87421577519247) (lf 9372063002007264231514) (lf 87421577519247) (lf 87421577519247)) (node (lf 58829040082955) (lf 9002920913168100835342) (lf 58829040082955) (lf 58829040082955)) (lf 1153054011597390000) (lf 6641512492847125954576))) (node (node (node (lf 13624254603) (lf 7600770212876601507868) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 11007172644) (lf 11879702673) (lf 11879702673)) (node (lf 14832804051) (lf 7748542328248197529636) (lf 14832804051) (lf 14832804051)) (lf 2105593)) (node (node (lf 7674566190327676371080) (lf 8855274911780210950174) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639513) (lf 111061479899210) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855771) (lf 966760) (lf 138003407855771) (lf 138003407855771)) (lf 3506477)) (node (node (lf 50031738740763) (lf 9371864823832450269238) (lf 50031738740763) (lf 50031738740763)) (node (lf 516145) (lf 115458116829196) (lf 516145) (lf 516145)) (lf 9445732885817342951584) (lf 3309929)) (node (node (lf 1319065) (lf 945844441561317384) (lf 1319065) (lf 1319065)) (node (lf 119860459298954) (lf 945838390623125526) (lf 119860459298954) (lf 119860459298954)) (lf 136355885252788) (lf 7600770206279531741200))) (node (node (node (lf 95117487743115) (lf 8043564128240474112028) (lf 95117487743115) (lf 95117487743115)) (node (lf 102266796662930) (lf 11946434610) (lf 102266796662930) (lf 102266796662930)) (node (lf 65426781003799) (lf 16778215462) (lf 65426781003799) (lf 65426781003799)) (lf 3547567)) (node (node (lf 14295441555) (lf 9150566932148176764958) (lf 14295441555) (lf 14295441555)) (node (lf 103916399648923) (lf 639585916427550728) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241755165) (lf 97864454570034) (lf 6241755165) (lf 6241755165)) (lf 3408193)) (node (node (lf 8043492070650799079562) (lf 9298122885732774887482) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2105529) (lf 84671925010446) (lf 2105529) (lf 2105529)) (lf 68727060930637) (lf 3277175)) (node (node (lf 30239724216359) (lf 1157540562351046668) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 801723204023762966) (lf 1695823) (lf 1695823)) (lf 140754200461496) (lf 9371864802941729341456)))) (node (node (node (node (lf 40133315338245) (lf 7600770210677578252312) (lf 40133315338245) (lf 40133315338245)) (node (lf 59927477723173) (lf 1157559254183215118) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436416017) (lf 97866870046746) (lf 5436416017) (lf 5436416017)) (lf 139654822838458)) (node (node (lf 43433863667727) (lf 8043708243428550230044) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 16375513121) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 11945951282) (lf 16711885015) (lf 16711885015)) (lf 3408153)) (node (node (lf 1252047979033116695) (lf 9372026947921477763116) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107357) (lf 129751499767816) (lf 12685107357) (lf 12685107357)) (lf 14967070935) (lf 3391821)) (node (node (lf 34636696870935) (lf 9372081009808703979598) (lf 34636696870935) (lf 34636696870935)) (node (lf 1646665) (lf 7453286324582622838798) (lf 1646665) (lf 1646665)) (lf 2089167) (lf 3383707))) (node (node (node (lf 109962438312073) (lf 9150566928849641881624) (lf 109962438312073) (lf 109962438312073)) (node (lf 104465417232526) (lf 17248239642) (lf 104465417232526) (lf 104465417232526)) (node (lf 1522266157846519874) (lf 945846087204519972) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 14093889002893577273406)) (node (node (lf 44531361898509) (lf 7895990176750040891422) (lf 44531361898509) (lf 44531361898509)) (node (lf 855785096552530070) (lf 141301337702470) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 50033349713947) (lf 13556842570) (lf 50033349713947) (lf 50033349713947)) (lf 3178789)) (node (node (lf 10268893321) (lf 9371765743541136310324) (lf 10268893321) (lf 10268893321)) (node (lf 8523341871) (lf 84671790792716) (lf 8523341871) (lf 8523341871)) (lf 1827025) (lf 3473761)) (node (node (lf 122606218043535) (lf 9372081032898448162936) (lf 122606218043535) (lf 122606218043535)) (node (lf 58829979607051) (lf 945833994992893966) (lf 58829979607051) (lf 58829979607051)) (lf 66528305913909) (lf 7895891089861657165840))) (node (node (node (lf 909811796654784651) (lf 8855148809891132719132) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11879653521) (lf 2105382) (lf 11879653521) (lf 11879653521)) (node (lf 16443416787) (lf 945846089620799524) (lf 16443416787) (lf 16443416787)) (lf 3219847)) (node (node (lf 1237139) (lf 7600959365160463040542) (lf 1237139) (lf 1237139)) (node (lf 12416622761) (lf 115459526410322) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 137454792163436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195187)) (node (node (lf 10404369013426501148682) (lf 9298122883533751631926) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 466993) (lf 9396207628) (lf 466993) (lf 466993)) (lf 66528037642313) (lf 3285391)) (node (node (lf 417827) (lf 1157554855733985288) (lf 417827) (lf 417827)) (node (lf 100344827939109294114947084) (lf 97866601611286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69827109511223) (lf 7600833256674315042832))) (node (node (node (lf 112711552835723) (lf 7896026204447548293148) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412517) (lf 2105414) (lf 64324987412517) (lf 64324987412517)) (node (lf 122060287959250) (lf 7919419430) (lf 122060287959250) (lf 122060287959250)) (lf 3293453)) (node (node (lf 14295474329) (lf 9372062969021915398174) (lf 14295474329) (lf 14295474329)) (node (lf 1126004373065261234) (lf 639585921796259848) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980353243) (lf 115455700910150) (lf 16980353243) (lf 16980353243)) (lf 3522881)) (node (node (lf 8043618172539877081226) (lf 9298140900131284402234) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445588753034933305504) (lf 9529769998) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 13429788191944845393964) (lf 3424633)) (node (node (lf 1384489) (lf 1157559254048997388) (lf 1384489) (lf 1384489)) (node (lf 52232104534031) (lf 909809595080851478) (lf 52232104534031) (lf 52232104534031)) (lf 69827377979499) (lf 9150548910053085855760)))) (node (node (node (node (lf 40133852274697) (lf 9150296712871999160344) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577765) (lf 141297310810134) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448465) (lf 10335617050) (lf 14027448465) (lf 14027448465)) (lf 114852675792889672658419772)) (node (node (lf 87420906365067) (lf 9298140883638609985564) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638307680295) (lf 2105462) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 129754318340146) (lf 16711885001) (lf 16711885001)) (lf 3522841)) (node (node (lf 100615985504407) (lf 9150404811357684154414) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091061) (lf 7453286321284087955464) (lf 16980091061) (lf 16980091061)) (lf 14967038159) (lf 3227987)) (node (node (lf 52231030431771) (lf 9371927891819419615318) (lf 52231030431771) (lf 52231030431771)) (node (lf 12101532535098593321030) (lf 801718806916775950) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 139654084542638) (lf 711654507528044572))) (node (node (node (lf 1006739467) (lf 6198817663272125448220) (lf 1006739467) (lf 1006739467)) (node (lf 3288703017) (lf 1157536165243994138) (lf 3288703017) (lf 3288703017)) (node (lf 119860996235410) (lf 111061680865316) (lf 119860996235410) (lf 119860996235410)) (lf 1153061709118423230)) (node (node (lf 82209907429036952849072140) (lf 7896026205547059920926) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 10805493830) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439179) (lf 137452510462026) (lf 121510733439179) (lf 121510733439179)) (lf 3162407)) (node (node (lf 7969822190145161576584) (lf 9372062981116543303732) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819292335) (lf 909804095509151756) (lf 12819292335) (lf 12819292335)) (lf 1810641) (lf 3162467)) (node (node (lf 8191210140627843072142) (lf 17247830049) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99740291233316286277107722) (lf 84672461881366) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1675405039931916340) (lf 6862891436130552741904))) (node (node (node (lf 24740957921293) (lf 6862945485923151052828) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 111055640772641) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482325) (lf 11945787430) (lf 16443482325) (lf 16443482325)) (lf 3293443)) (node (node (lf 10403111059) (lf 8043699237328807100446) (lf 10403111059) (lf 10403111059)) (node (lf 16711622809) (lf 141303619682408) (lf 16711622809) (lf 16711622809)) (node (lf 6241869909) (lf 945853783786176562) (lf 6241869909) (lf 6241869909)) (lf 3326259)) (node (node (lf 102814874558603) (lf 9372062982216054931510) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564833) (lf 801717706465624076) (lf 1564833) (lf 1564833)) (lf 1621361844068098088) (lf 3482023)) (node (node (lf 10773132750418941878306) (lf 1157507577001721868) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 15906480331) (lf 10067181590) (lf 15906480331) (lf 15906480331)) (lf 1684412239320891446) (lf 7600842263873569800208))) (node (node (node (lf 112711552966797) (lf 7527109337371195686940) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716799950966136868) (lf 17248632906) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122060287959190) (lf 1098989367538040870) (lf 122060287959190) (lf 122060287959190)) (lf 3375377)) (node (node (lf 116558702772370) (lf 9371765736944066543656) (lf 116558702772370) (lf 116558702772370)) (node (lf 1126004372998078618) (lf 6567734519353361776648) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832803997) (lf 945866979402203210) (lf 14832803997) (lf 14832803997)) (lf 3227975)) (node (node (lf 10478020867438799962124) (lf 9372080998813587701818) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14295867593) (lf 78073244729358) (lf 14295867593) (lf 14295867593)) (lf 139104127393965) (lf 3539321)) (node (node (lf 57727112241161) (lf 141296773939214) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 90170288537626) (lf 14966972619) (lf 14966972619)) (lf 68727732002875) (lf 5829873772398985314328))))) (node (node (node (node (node (lf 1196170) (lf 7895909108658213191704) (lf 1196170) (lf 1196170)) (node (lf 97318121808009) (lf 88520216068110) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465229) (lf 909811792090546202) (lf 5436465229) (lf 5436465229)) (lf 67627146502203)) (node (node (lf 1171471) (lf 9150422815860589019164) (lf 1171471) (lf 1171471)) (node (lf 16443154611) (lf 1319016) (lf 16443154611) (lf 16443154611)) (node (lf 8120901717) (lf 129749620686886) (lf 8120901717) (lf 8120901717)) (lf 3522833)) (node (node (lf 30238650343447) (lf 9372080988917983051816) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074925) (lf 74774709846024) (lf 4094074925) (lf 4094074925)) (lf 6376087631) (lf 3457353)) (node (node (lf 12684861595) (lf 8855419052257054507084) (lf 12684861595) (lf 12684861595)) (node (lf 1736908) (lf 115458251046926) (lf 1736908) (lf 1736908)) (lf 1135039063399170220) (lf 3375485))) (node (node (node (lf 9740205152083657170948) (lf 9371765728147973521432) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1062952877965025420) (lf 141297311072278) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027399313) (lf 801725400765317146) (lf 14027399313) (lf 14027399313)) (lf 139105067245789)) (node (node (lf 783713206245908618) (lf 8043537107742221467678) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633159703) (lf 945853789087875122) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278171) (lf 14093533254) (lf 51133398278171) (lf 51133398278171)) (lf 3375389)) (node (node (lf 963857191877664914) (lf 8855364992568851546158) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228341807) (lf 5682236762817187397644) (lf 4228341807) (lf 4228341807)) (lf 778333) (lf 3424597)) (node (node (lf 86441664369572614550798358) (lf 9150666044325327929434) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663051) (lf 1098956382189174798) (lf 1663051) (lf 1663051)) (lf 111225898279994892218925104) (lf 5756068777307456864272))) (node (node (node (lf 5033385995) (lf 6862900449926877265948) (lf 5033385995) (lf 5033385995)) (node (lf 7583703057) (lf 88521021767706) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711230546) (lf 11006820388) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1056881)) (node (node (lf 97316510998665) (lf 7600896314765679738910) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639541) (lf 111061479784522) (lf 8120639541) (lf 8120639541)) (node (lf 138003676356763) (lf 137453047332946) (lf 138003676356763) (lf 138003676356763)) (lf 3457321)) (node (node (lf 50031738724379) (lf 9150422830154240180278) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371806279240076607646) (lf 97865930522636) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1777825) (lf 3342691)) (node (node (lf 270353) (lf 10805641224) (lf 270353) (lf 270353)) (node (lf 119860593524939) (lf 10066640918) (lf 119860593524939) (lf 119860593524939)) (lf 139104664330421) (lf 6862900443329807499280))) (node (node (node (lf 81000833945388945089052676) (lf 9297933718055750565916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837769598330101906) (lf 17247944742) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 52232641470535) (lf 15838576678) (lf 52232641470535) (lf 52232641470535)) (lf 3449251)) (node (node (lf 14161436819) (lf 9298086841542593069086) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949019) (lf 141304022384758) (lf 67623924949019) (lf 67623924949019)) (node (lf 8389369941) (lf 909824989183164466) (lf 8389369941) (lf 8389369941)) (lf 3359035)) (node (node (lf 120409073868947) (lf 8043735281518988918842) (lf 120409073868947) (lf 120409073868947)) (node (lf 2105533) (lf 7453160223793056235534) (lf 2105533) (lf 2105533)) (lf 8255266891) (lf 3309941)) (node (node (lf 11544101029) (lf 88520081850380) (lf 11544101029) (lf 11544101029)) (node (lf 14832738445) (lf 801723201742061590) (lf 14832738445) (lf 14832738445)) (lf 113643749955258445950812216) (lf 7600959357463881646096)))) (node (node (node (node (lf 1122313) (lf 6641539518842936737816) (lf 1122313) (lf 1122313)) (node (lf 828759099802157192) (lf 141296774479886) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7583965261) (lf 1098962979258679322) (lf 7583965261) (lf 7583965261)) (lf 139654890217658)) (node (node (lf 25840603750411) (lf 7600977378459460927516) (lf 25840603750411) (lf 25840603750411)) (node (lf 16443220149) (lf 15839010924) (lf 16443220149) (lf 16443220149)) (node (lf 8120901657) (lf 129750291808294) (lf 8120901657) (lf 8120901657)) (lf 3293463)) (node (node (lf 1252047977422454807) (lf 7600977387255553949740) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107757) (lf 111059801817096) (lf 8389107757) (lf 8389107757)) (lf 6376054815) (lf 3260747)) (node (node (lf 8117414157133615939724) (lf 9372062994310682837068) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468216364308684866) (lf 9530425358) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 17114734799) (lf 3506557))) (node (node (node (lf 110512261243017) (lf 7896134288639582126104) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637770711055) (lf 141297311465494) (lf 34637770711055) (lf 34637770711055)) (node (lf 12470404365078758056002) (lf 84670314758170) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 9445872510601273245884)) (node (node (lf 1187857) (lf 8043555122140730982430) (lf 1187857) (lf 1187857)) (node (lf 105015642841239) (lf 111061479538758) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905947) (lf 966726) (lf 52232909905947) (lf 52232909905947)) (lf 3490077)) (node (node (lf 10330573028833030774806) (lf 9371909855430677545006) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228309023) (lf 639588120819515404) (lf 4228309023) (lf 4228309023)) (lf 106390194915959185433296928) (lf 3375457)) (node (node (lf 105014032031895) (lf 9372081016405773746266) (lf 105014032031895) (lf 105014032031895)) (node (lf 58829979639883) (lf 909805197973864462) (lf 58829979639883) (lf 58829979639883)) (lf 2007157) (lf 6715299469142098378768))) (node (node (node (lf 10403045515) (lf 7822131141761518780444) (lf 10403045515) (lf 10403045515)) (node (lf 11879686313) (lf 17248321572) (lf 11879686313) (lf 11879686313)) (node (lf 14832804051) (lf 8707773020082839044132) (lf 14832804051) (lf 14832804051)) (lf 2105585)) (node (node (lf 7674638256168252850316) (lf 9150422816960100646942) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 115459526295634) (lf 12416639157) (lf 12416639157)) (node (lf 138003407790235) (lf 16778215528) (lf 138003407790235) (lf 138003407790235)) (lf 3359023)) (node (node (lf 50031738707979) (lf 9371900852629469298742) (lf 50031738707979) (lf 50031738707979)) (node (lf 499769) (lf 9396092940) (lf 499769) (lf 499769)) (lf 876611) (lf 3342697)) (node (node (lf 1319057) (lf 1157540562082611208) (lf 1319057) (lf 1319057)) (node (lf 119860593516682) (lf 1062931982679588886) (lf 119860593516682) (lf 119860593516682)) (lf 138554908508340) (lf 7895918111459421437968))) (node (node (node (lf 112709673787531) (lf 6862999529118679597084) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 17248436274) (lf 1482805) (lf 1482805)) (node (lf 65427317907479) (lf 909824986230177830) (lf 65427317907479) (lf 65427317907479)) (lf 3383707)) (node (node (lf 14295474323) (lf 9298140884738121613342) (lf 14295474323) (lf 14295474323)) (node (lf 105015911276699) (lf 78074452492296) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369885) (lf 945866977925742662) (lf 8389369885) (lf 8389369885)) (lf 3440961)) (node (node (lf 8043618172539944263826) (lf 9371909862027747311674) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1450145) (lf 7748326143371455447054) (lf 1450145) (lf 1450145)) (lf 68727060930605) (lf 3309943)) (node (node (lf 1324083581899038754) (lf 141296640262156) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 44535523139655) (lf 801723204963287062) (lf 44535523139655) (lf 44535523139655)) (lf 1153058410180837560) (lf 8043708236831480463376)))) (node (node (node (node (lf 22541666164741) (lf 7822131139562495524888) (lf 22541666164741) (lf 22541666164741)) (node (lf 59926403915789) (lf 88520216461326) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965201) (lf 10335338522) (lf 7583965201) (lf 7583965201)) (lf 2072701)) (node (node (lf 9961448981879765196810) (lf 8043735265026314502172) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 31339772796967) (lf 966689) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384921) (lf 111062620389426) (lf 14564384921) (lf 14564384921)) (lf 3424537)) (node (node (lf 87421443301523) (lf 9372062976718496792620) (lf 87421443301523) (lf 87421443301523)) (node (lf 16980091067) (lf 134149546344456) (lf 16980091067) (lf 16980091067)) (lf 14967070927) (lf 3457357)) (node (node (lf 52228882915351) (lf 9372026969911710318676) (lf 52228882915351) (lf 52228882915351)) (node (lf 57729796874311) (lf 7748434229762512535566) (lf 57729796874311) (lf 57729796874311)) (lf 2089135) (lf 3408255))) (node (node (node (lf 900812294652559497) (lf 9372026936926361485336) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288719405) (lf 1157522971104264218) (lf 3288719405) (lf 3288719405)) (node (lf 120410953392339) (lf 1125990074983694372) (lf 120410953392339) (lf 120410953392339)) (lf 17114816735)) (node (node (lf 26939175854089) (lf 8043564129339985739806) (lf 26939175854089) (lf 26939175854089)) (node (lf 101167352135830) (lf 17247830086) (lf 101167352135830) (lf 101167352135830)) (node (lf 67626072694811) (lf 129755928952906) (lf 67626072694811) (lf 67626072694811)) (lf 3195173)) (node (node (lf 12416393367) (lf 8043618184630142189620) (lf 12416393367) (lf 12416393367)) (node (lf 8523341855) (lf 90169349013516) (lf 8523341855) (lf 8523341855)) (lf 2105567) (lf 3490145)) (node (node (lf 7010483411371519295630) (lf 88520082333708) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 99740291233317385855918146) (lf 78073245270030) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 68727329169461) (lf 8043465042451602014224))) (node (node (node (lf 1155085) (lf 9150296715071022415900) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 141299189956646) (lf 16174686377) (lf 16174686377)) (node (lf 16443449557) (lf 9224317882944665042980) (lf 16443449557) (lf 16443449557)) (lf 3227907)) (node (node (lf 1269907) (lf 8043681222930297585694) (lf 1269907) (lf 1269907)) (node (lf 16711622837) (lf 141301337997394) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029609626) (lf 16375529588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227955)) (node (node (lf 87421711769739) (lf 9371909859828724056118) (lf 87421711769739) (lf 87421711769739)) (node (lf 96718788214909369626001440) (lf 137448349712396) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 66528037642281) (lf 3408241)) (node (node (lf 1351717) (lf 1098966828892192776) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802504204) (lf 10066903062) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 66528440148023) (lf 7895981161854204739600))) (node (node (node (lf 95118293082253) (lf 8043600157037493141532) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363464596172608782372) (lf 13556596769) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 999917878962176150) (lf 137447141326886) (lf 999917878962176150) (lf 999917878962176150)) (lf 3211535)) (node (node (lf 14295670937) (lf 9372080983420424912926) (lf 14295670937) (lf 14295670937)) (node (lf 9224227824150620029082) (lf 82472499068936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 1062964968028782662) (lf 14832853149) (lf 14832853149)) (lf 3547567)) (node (node (lf 1286173) (lf 9371927876426256826426) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 78070023503886) (lf 581699) (lf 581699)) (lf 139104396091597) (lf 3449251)) (node (node (lf 26940786663461) (lf 88520082243596) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 909809596020375574) (lf 14027448523) (lf 14027448523)) (lf 69827377979483) (lf 9372026932528314974224)))) (node (node (node (node (lf 40134926082057) (lf 9297870665461944008728) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884133) (lf 10066599958) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027432137) (lf 129752707727386) (lf 14027432137) (lf 14027432137)) (lf 114852675792889672658288700)) (node (node (lf 113809185431691) (lf 9371927859933582409756) (lf 113809185431691) (lf 113809185431691)) (node (lf 65425170161715) (lf 16778215457) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564270233) (lf 134152364916786) (lf 14564270233) (lf 14564270233)) (lf 3195163)) (node (node (lf 118208171548823) (lf 8043618181331607306286) (lf 118208171548823) (lf 118208171548823)) (node (lf 12684992669) (lf 7748434226463977652232) (lf 12684992669) (lf 12684992669)) (lf 17114587351) (lf 3277139)) (node (node (lf 34636696838159) (lf 9150666042126304673878) (lf 34636696838159) (lf 34636696838159)) (node (lf 12101532535098593320968) (lf 909805195021041678) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1974385) (lf 837755297094647836))) (node (node (node (lf 1812045835) (lf 6346391615862070296604) (lf 1812045835) (lf 1812045835)) (node (lf 3288702993) (lf 1157540563290570778) (lf 3288702993) (lf 3288702993)) (node (lf 119861130453138) (lf 115459727441956) (lf 119861130453138) (lf 119861130453138)) (lf 2105473)) (node (node (lf 82209907429036952849072136) (lf 8043600158137004769310) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 17247944774) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139083) (lf 14093713490) (lf 138003542139083) (lf 138003542139083)) (lf 3211559)) (node (node (lf 1269787) (lf 7379535399074901999670) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 76972793577484) (lf 12819292319) (lf 12819292319)) (lf 2105565) (lf 3195235)) (node (node (lf 1318945) (lf 141303619682337) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 693636813906198550) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1675407238955171892) (lf 7600761199080276983824))) (node (node (node (lf 42333143965709) (lf 8043537106642709839900) (lf 42333143965709) (lf 42333143965709)) (node (lf 1378131176279400482) (lf 115459526115366) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1810645) (lf 573478) (lf 1810645) (lf 1810645)) (lf 3318163)) (node (node (lf 12013723795) (lf 9371864810638310735902) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 17247944808) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 97864454291506) (lf 6241869901) (lf 6241869901)) (lf 3391797)) (node (node (lf 120407060603019) (lf 9372080996614564446262) (lf 120407060603019) (lf 120407060603019)) (node (lf 2105535) (lf 801717707405148172) (lf 2105535) (lf 2105535)) (lf 1621357445551554600) (lf 3506545)) (node (node (lf 10773096719422698307588) (lf 1157509776025010188) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13758980237) (lf 129752439291926) (lf 13758980237) (lf 13758980237)) (lf 1684415537855774774) (lf 8043564121643404345360))) (node (node (node (lf 774704907479523466) (lf 7600896313666168111132) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416622771) (lf 14093533217) (lf 12416622771) (lf 12416622771)) (node (lf 122060220809366) (lf 111058593857574) (lf 122060220809366) (lf 122060220809366)) (lf 3408145)) (node (node (lf 116560313385106) (lf 8043618178033072422952) (lf 116560313385106) (lf 116560313385106)) (node (lf 4094124085) (lf 90169080578056) (lf 4094124085) (lf 4094124085)) (node (lf 16980353229) (lf 945866980341727306) (lf 16980353229) (lf 16980353229)) (lf 3260743)) (node (node (lf 10478164998020239958042) (lf 9371864833728054919240) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14228750536) (lf 1125977980355788814) (lf 14228750536) (lf 14228750536)) (lf 138554573168844) (lf 3187075)) (node (node (lf 57727112224777) (lf 9529729038) (lf 57727112224777) (lf 57727112224777)) (node (lf 122609439694991) (lf 7453223280784909303834) (lf 122609439694991) (lf 122609439694991)) (lf 68727731871803) (lf 6346382606463792283672))))))
set_option maxRecDepth 524288 in
private def p24332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe742f4810508e211e44ab4dd784f215ac324864d12ba193c4ad864b12be18fc2a4837306e2375c43c81c309de0c446ea862306aa0b2c16687890f1e23f441386650cd61d5c35785a70306104c20b805712961f8c01780d29baf193c325857f0b0209e42b586490c9a25744ad863f1bae17ac3b987750ef61994333866b0f121d6434d8ddb104e0714099800f1b921f8c12384170b4d376e325864912be18fc07a80f3129e24d42738dd98616188a6ebc2cd058e209c07989349bab0c4427785eb0c461dcc6e9c78b0f1137262a4837306e237226e8c37d1295372603d80d29b03349c324864d12ba192c13c895f15ba16c4229894e84f31924327895b0c9a25742aa894b0aae23f42b5864b12be18fc1b8836d1b92360412d85810afe0fa41be894f0b62139c6e1820f03ae078c49a830b058e09e431186e11b9f1ddc3c64dc38c9619244af864d12ba253c2d8864f12b615544a5855711fa00bc6e1831901fd1a76336869c9b033724324864f12b619344ae85551296155c47e856b0c96257c31f836d0b0215fc6c089350b660c2c1be894f090e139c3118dcd8f1a372e333872708913726327864b0afe19244ad864d12ba15544a5837d0b91371e27781829b87036c06a8dc29b8b14fc1b9836701ae063a6e1ca2d15a619242a28537157611dc23589569b830d9c1af855905ed36fe17880e304d9269e1bc804507752626327864d131215b44d34175809e05d26dec64f0c9615fa6ddc4350e3f000c38f87550cb5357e178816a8ce31dfc33846c58d8a357c1c84db9809e001a291c6490a4615326dbc4f702be063a433cdb7060a0c044334db790c20c3c4444d9f9b3e1bba6cecd9d030536d61af85370375056e0ae815b000d365e2978d97089136ce02680069b6319946d7c6df04f936b618f81ea9b4b072c18a833906e92036046808b101905c6025800682df05c4002816e91ab106c28b8da511aa15341e08dab89320e1a2d6c64f084a16b26d4c0d7000d369e32785ac9b4b13c42798386902b2054044882492431bb41ab48d588361012459c8d5011a022c45948d591aa02244904d939b260d5a6d1c1e3041d3686025807e9a7319b439d46899a721a226cfc6670ee9367629786a90f161cc2282c4dd0a0936663c586ca8a0b14146cc4277864a09da6cdc1cb0a0201f40c74d99890210b429784451b2f1cc46cac78b0e491cde33587370a5d312e625846b18a91c6639c87189b271bac3c9c7950f253646086869f8d3e36363c0868898af315c25a8c5284ef0bfc15e825d06ae363413b4d8f8f161b7a6c6c6df0f161bb26c5c49d0be11dae0aa871d0d431dac3504d89890e11226c3c81f0b66207218cc24f0632078c1114d85839a04f42a283749b07060c13e86ab0eee1b826c0c1e306320a4a6bfc28903d535f65378a6b06e935ee5298a5506e9354e6a986889af30a0c07d413d839a04f20dbc1c9067606da6bbcd530d7d1bf637e86798ed619e2373c7950dcd35be06d8d6e9aeb1e2c3544d7386ae1d6c3ae86f09ae308840f54d6f88a610f26b5c78b0ead1c863b587828cbf1c842df865f0ecd1d4e3bf87529a7f0a440f5497d9a8a07ba346c73f0aa5181e36085fd8eaa1a320b0c53f0a6e0dcc1af816109aa03840dc45fb8a7e14dc07380e309a917d632586490bea17f43018607135d17d632586490bea25dc2fd897c8beb18042fa89748e031cb438046578cae000a2acc559146919561bb85d70ab60e422accd3f0c9619241af83710c9e19542ce82350c1a156429f853709a6039c6898d6a9adb11c44a94d6b8a92151429f837306ce063c6b38453074a0e126b3c5450a6e114c21d80fd026a11f232acd3f0c96192430684a314ea0ddc2ac853f0a6e134c07383ed14fa011c6b2870b0caa1bec1c9846308a610ea6b2c64f0c960efc1dc856507a215fc549455994ea0ddc32586490c1a128c0e985450a6e132423a8d651ace2a7423484350e36195435f86fb03de0e44545864f0c9a15626b4c0d9000d359e3278649045616741f6899f1539359632586490c1a13245414d638006197632f865c9ac3346c1c746638cc61b126afc6630e05357632a83770df60e4a6abc37b1aad19de3c086769aa30ddc1f98d509ab707bc6acc7010e5a1b0a4cfc37b1ab115662ac855b133d35662348d57872610d46aac6fb1aa71e0438d4d518aca348a386c76b0e19194632880029a5f074c69746bb8cc61aea6a7c3df070d10ce1bd84329a7f192c3248d3e9a9b0dec2d985b104c234ec2194d4b8e5a1c826a4c37b0b6e1d0e2a984330e86351e3aa871e9a8b154c35f87810e7d350e06a80069a830f742bf4d3f86ce0d7c179860e9a7b0dec21a82631a771c8439686da9a731e0436a4d3783f607c269ac57f07a2347a699cd0b0da9097e12f86d50caa1afc0f84d31854228ba697c2a304c534b63a185528d6b1dfc35a4d259a5634942a94d2b84ea0982694c3790aca347a693c64d0c9611542e44d258e861b663aa86d892670ef4001870d0ed6195a2ecc5d91265348e68e83be9a431cb43884d1f877a347632c870c9a37343c3854d1986f2154a68bc0df000d172e14385ca9a2b000c35a877f0ca1344e02480069a231cfc687c7810df5196632c8d0d8e82154a685c7810d7d2ac61bb8379156134260e98a549a0f074c0f94d0583aa097a217c37b085d) (q (ReplayFast.packedGroup 6 0x1f61c58d110aa501de3268649131e193c4c680771206155c545407780fa015c0eb86490c9a263c32589910c9e263431f807712fe122c2098555033e244c0f189390b660c2c16385eb1b621dca0cfc2410ade0c3c10d85a71ad61b2a03bc07d00ae075c324864b1322193c4c68077001e00b43f681c7048e105c060867f0cca1b2c0cf893903c6244c2b7830f0435067e3248077005e20b401687ed0c9a263c32589910b66067a03bc07d0c9219344c7864b132201dc2d985b1127226140f180f90a920dcc1b8808501060124068407780fa015c0eb864d0c92263c32589910a920dcc1b887090fda034402480771126020c277831103c624e416387058386360a03bc07d1b7a192432589910c9e263403b87048e1336f4324864b1322193c4c6870903c6244c2b7829115c11c263278649131a105c12381c700fa015c0eb864d131e192c4c8863f12720c2c163819f105a09f436f86e10cca199c33f86ed0d5602f41ab87091b8e224a384c0870c9a192c3248373030a03d46da85d111be0664522419f8c9a19244c7848f058e192c4c8830b0c9e263420b8247038e01f402b81d70c7e14dc1b9835f04fa1b7c332867f0d2a1bb405e812f06ae021c082819f037a237a03ecdbd06e20d9c113807d0c92193c4c68dbd0c962644382c9130ade34fc570407d8c9219344c7864f131a1c242aa897f0aae240c39e87ed1b7a192c4c885b30b6224e44c281e3122601f4382473d8a920dcc1b8802d01a51c261b38dbd06e21924327898d0c96264456d856f044e244a383c73d0aa509e613c85868e0b03e444946c98d521e2c34a439f8cd21d6a13cc37106ce088a0d0c37106ce089203ec177042215bc02e808513e101ee327864d0c96192431f895f12b625744a7894b0826122c2aa8775104e0714166807b121609042b785a70eb2199c34b813300fa015c3248775104e253c4a5854906e60dc4007801d01a61f8a03ec6490c9e256c4a7894b082619344ae85550c96257c03d890b0ade18fc12085a70eb619a439a86f10eb2199c34b87570cca1aa44ea827915c216cc49a8775104e0b340e28959091603e409781a110f101ee324864f12b619344ae894f1296155413c864b12be255c324864d12ba1dd441382cd038a253c4a5848b0c9e256c2098ac5073e015c03e807b10f21f8c12387050cfe1a0434186650cce19a435486970de21cd40d08130873f2b14324864d12ba192c4af87070b6624d43ba8827059a193c4ad894f12961554245841304f20dc41b3822903ae078c1cf88fd0e120914102866d0d911c1e324864d12ba1dd441382cd13aa193c4ad894f12961554245841304f2192c4af863f15c217ac2b68779129a19a4383839f158b19243ba8827129e252c007801d1b921f8a3bac9590c92193c4ad864d12ba253c4a58555091609e4325895f0c7e0dc41b38d81158a03dc07a893510f20c2c16385eb0eea1dcc114866503ae36ba562c9590c9219344ae864b158a257a6c0c9d512b21924327895b0c9a257413c864b12be242c2b78ae1158b16cc562477580ae1924327895b0c9a25744a7894b0aaa122c325895f0c7e37543ba856d0fc601ec4a64ac581ee24d24eac46112b3253c1c248c18c9a192c2e447758c9619244af831109de193c4ad8417048e071c326895d0c7e0dcc2f587730eea199433386a90d021ccc0c080bd0a5e04fc0cd80871b6a23024a7c94f001e15242a283a4929f09e4324864d12ba193c4ad864b12be0dc41b689590aae23f44a789d5041e15bc2b6890b129a078c1be89350ba216cc4ec494f8c92193c4ad864d12ba25642ab88fd0c96257c562802f005a209c3f181c5082e253c4a684eb0ada360402b80c10cfe199438a83d69b031924327895b0c96257c2b6827906e20d9c4f88061044e242a4a7c6490c9e256c326895d12b2155c47e802d0fc600bc4138d81158a09e42a4853f06e60d9c6eb83eb06fa253c6e1890b00ba21e46e28ddd831e376e02980069b871924327895b0c9a25742ab88fd04f2192c1b883670452370c0f185d0929f192c324895f0c9a25744a785b104f2193c4ad837106ce27c44fa856f0ba2242c0f182289baf1924327895b082e19344ae848f038a015c6e8c0c115bb1a04333869702650686082864b0c92257c31f853706e60d7c27783110a5e06041ab81a1027e06e446049599ba2375c4ac8adc9baf1924327895b0c96257c2b6894d0ade242c13c864d12ba15141b8836d06ce0b2c16682c71b0223f4413893503c604f411480d500ea001a56ec6490c9a25744a7864b12be16c456e85c913b12b76324864d12ba253c243864b12be16c431f85eb0ef219a436387750cce1a04327895b1ba215b44a6856f121609e41b88367158a1c1411481d715ba08142e881e311f91c1602b807b0fc6071c3824dd184f22b6a6c0c2cb059a23f40178826958b091412388fd005a1f8a4acc2790c92193c4ad864b12be0df44abc94d0ada2b6a382c41701810e762f982f884f31924326895d0c9e192c2bf8279090e122c6e8894e84f33604327864b0afe09e42b586490c9a25744af863f0a7e14dc6eb85b10b66253c49a80f701f20f741be882710f2252c0e284ef06220e7433286a90f1205fc310813f09a6256425b84b915890e76324864f12b6104c326895d059a071431f85450a6e1a543828773025e) (ReplayFast.packedGroup 6 0x1fb2372c0dd02e11b8e1ab81310dde1b2e3bb86968cdb1bbc1ab41a786e601243f1407580ea069c6a142ab8be613544d441a78c9e192c324837306e20d7c024804b034e08d46da893111e602243fb806f00da06842c381a387162a4a03ac6490c9e01d441b8a230346069c003864f0c9214dc1b9836d06be035c06c81b9056223cc083807a85530db41b380d90525069e32586490c9e26cc29f853706ce0d7c024804b009a27f42ac82f909ae286c4bc85ff1351068e51186490c9e01d441b853706e60db41af8087037a23cc083819300f60ac406c8007009628d20c0cd9f06ad046e0e28dd081d71a5c3bb868081d3265c07c893a80eb015c03a80e9020a193c324864b136619344d88373000e0124025804d01d636d445088f3038613bc41386ab0cce1c9c08b8181034601ec09089a108c2120c2248996822f192c324864f136619344d885b10b66265c07b893a81d3041432786490f4a192c4d9864d136218fc08b80e90236046406f80e101ba23cc45089a100f6120c2eb82c1065e292456b8aad028605046a689790bce37043be82ab0cda1b920c0c64b0c92193c4d9831109de070c31f853f0a6e0cbc15481810d4e1abc337866b0d621e3c0d3861f0a1617cc26b89a885530cbc324864d0c9e26c4160864b13660c44277863f0a7e14dc1b3835f028605044d4897909ae0bcc2f9855904b6187c15487870f2a1b8a0d1c6490c9e0dcc6da88f30a7e14dc52281431352135c2ac8a6280eb0dc41b6836706be01d46c240eb8c96192432789b30c9a068c4d8407580ae01d400383730c96192432789b30c9a26c431f853f0a6e0d7c06b80db01da03ac07481b9132e24ec2e888a111e6139c2d8830b137e209c52286af028619ac4d4878f047b13542f9861e80eb0dcc32586490c9e26cc32689b10a6e0d7c02481bd11e601d445081a381ea1b2c0398071132e06842c389150b6215cc57040758382012402b864b0c92193c4d9864d136218fc1b8835f09de0c4441386a90cca1bb403a891503462414165823d06ae0ccc44941a38c92193432789b1005e00a44c087f7047e068a03ac64b0c92193c4d984ef0382015c41386a90cca19fc024800f06e20d7c03680750fee068420880c10472224e11a89308347193c324864b136613bc20a863f0916070c398852f0a1e2684376867f062215141b680c1017a003c00e81a3106e0d5c09e82c1024201ea43cc7390d3520e60288006905b035c6dc48278622060a3fcc0db08751cf62d98dd88e1319ac0e2869b026519a632786490cd2155439e46698c9e192438489808a0b0dc41b68da2888b193c325858087df14fc1b983671bba03f21a9c52f061f1a5c3bb8732813f19a4341402b9b7a110432686490a920dcc1b883e9070a0d4c04f81c5038e20e43fc802b01a5027e326864906a611041c28dbd07d20f7427385490a8a14dc1b9836d06ce027c29484810912268c41c80a107de04fc1878477027a00ac21e80070ff2209c6db8169009e23d4451897b080a0ca4188817f13261a9c045866f0d6206a21f7c64906a6193404f848113460284244883908820e146de83e907ba15242a2853f0a6e0dcc1b3818f07de134c6b383a487df02842a28537061e10f423b430f8a92151409a83a481471e5435840a18a8a14dc06d80d508ed027e326864906a6193c4d88dbd07d20f74273863f0a92151429f8537061e0fbc222897b014614bc204841713261fe4202809f0142001c47a80d701b637142698475114626b44d18141085a28fa051cdbd07ba0d4c18783e90a7e0dcc1b3852b0146063c28240a38c9a19242a4853701ae028c4d6882711ea14444c98db90809209e06b85b782ca001a051c64d0c92152429b85070a16264c47a84050146001a222cdbd07ba0d4c18783ef07d2139c32686490c7e14fc29b85b71146209c2978505027e05fc35586af0cce19ac393878f088a188421585f3095a13444d6450589ce1934324863f0a7e14dc28289ad09a6135c21585f3088a18846e787268a0b110432686490c7e14dc1b9835f0a0a142c4d188f50372047c06a80fc904f1934324864f1362192c2a4853f0a6e0d9c1af8409082e264c3fc8405013e001c06b80db01b20bdc269860c8b6f14fc1b9836702b6063a1f7c4e70c9a192431f85450a7e14dc39787310e6619bc33286670d621aa439287890d2e112422286210b6e10ac2f9893d09a226b42ff84b7096610b4256897b02fe28f44d188a302b211dc07988f5020a20e40d3834b025d0c3e326864906ce0c44182830f114625ec48b815b1b350d4e2208385072a36f41f483dd07a2139c326864b0c7e16c424384490e4a1c9c33286670e621e34311861b06a61724558863f15762b2c4fa80410ace0fbc6b083ba87df0fbc1f8852e8fdb04cc36481828ed31e043b4465b8cb6000a3f1c04b1b69097e0e9825e8d0f04d406a81288717193c325864907161a1c4d947758c9a192c2e5475981a61fda39ec55b12091c262ab89008d97193432580f501e61742343c57112310e2e3278649071515b6327864d0c9226c441b89051302156c00f89d288272ab46988a66871715b42b98914843711841c3419f8cda1a1a03bc37100ee19246de864b1322193c4c683670452067a0d0c077043636f40d04241859a2b7210dcdbd0c92192c4c8864f131a067e489856f1525))) (q (ReplayFast.packedGroup 6 0x26c424380b8847b070c16680b382661b240bf407780ee035c05940ed8116284a05cc64b13660c4427781c30b6205fc6e586aa8167376c03bc3a70072041403a864f0c9214dc1b9835f037223cc03b89a90286142c4ef80b3106e1924326864f13620b34247864b13660c4427781c300ea18fc2a4837306e205fc35486650d2a1cc4099852f001e02ec3ac40b38c92193c1af8537007204141b981b911e6142c0a1864b13660c4427781c306ce045c0bf8a450d4e19bc39584bb0be617fc4bc877505ed01de32586490c9e26cc18884ef038602cc05c8837022e05fc52286af0cd61e3c03b40b981661924327835f0a6e00e40828373037223cc32589b30c9a26c429f8109020e268403d80b901da265c21b860f09a903b6326864b06da0d7c22085b1148a174414382b4817300e4324864f06be14dc0828373037223cc08381090c9a26c424780b30946192c4d9831109de070c3d282df0172265c2d88a4502fe174414386ab146e199c69e80b78e4e111a059c6490c9e0d7c29b8039020a0dcc0dc88f306ce05044bc80b7132e0e7405940b78c92193c1af8537007204141b981b911e602e441b8193022e02dc02883c50436285205bc0b7000d02e6324864f06be14dc01c810506e606e447985450212268421b8478816f1924327835f0a6e00e40828373037223cc0a089790a8a0d9c06c82f70be61324059899701da20dc0848479134102ce32586490c9e26cc18884ef0c9a26c431f85b1090e373430f4077862213bc31f853f0a6e16bc693823c80731924327807506e20d9c01c80770446245203bc64b0c92193c4d984ef038602cc33286a9007218fc32689b10f1202dc2b5873d12760c4431185af104e0aa405c80750a920dcc1b8821100ba1fdc0678077000d02de05986650d5202dc54986490c9e01d41b38371007208a448a8217149d02e601c80750c9e19241b88367034202e41148915071601944f840b98072192c327807504f100e6325864f017200e42bf427d81ce001a01cc64f0c92192c4d9864d13620c4405986650f1213bc31f80b90ad6188c2d8899706fa00e205cc03901661994392864b0c92193c4d984ef0c9a26c413e837d0172265a13ec6490c9e192c4d980b30cca068435484ef038601d41b88367104e01941138914807302cc33287250c96192432789b309de19344d88981091600e44cb85b1089106962b585490a7e0dc41b38053044e04861f5838b034101de325864f00ea152429f80510b020faa01cc07703ae02cc33286df0d52192c324864f13660c4427781c300ea19344d8854906e60dc41b3835f104e05fc09f811d127600e43fb80cf050603c4003809d05e61df447940398c9e1924057805d0072245208ec5b3058e09f201cc1e301ee00e203bc0b30cca1aa432586490c9e26cc27781c300ea19344d8854906e60dc406987f7023a265c09085b31276209c02e891503c601dc07b856c80ef01d4324864f0a920dc41b980d30fee192c4d984ef038602cc33286a9104e017c03b811d06fa265a090c64f0c9202cc332811d132e1e24354864b13660c44277863f0c3e17cc324864f0c9626cc18884ef038614fc29b817f027e118422984d515a612dc4d4411d8c92193c392864b136613bc32689b1017316c46c440b78c92193c32589b3062213bc05ac1c3030502ce324864f038619344d88695016620dc24782cd025d02ce324864f016624ec326864b016a045c07b85c9145902d603a86490c9e15241b98371016a1fdc09a80d2816b1924326864f136202dc4d084830e621acc32589b309de070c03a863f02420d2c160807b023a04d4479850f0a5e06ac05c80b5138104863b986490c9e02cc49d864d136202dc4d0848302421cc437686b30c9626cc18884ef038601d431f836706be0d5c08b81350bce175c03d811d11e6143c194852f12f20994179813f0962069405c89c08243193c3248243047e241448a81350a0902de324864f016624ec376864b13660c440e180750c9a26c431f854906e60dc408f812111e601ec160832f06ae04d406987f7048608fc4828505122902ce37686b30d2a192c324864f13660c440e180750c9a26c431f854906e60dc42d982c70fc620dc15585290906121c24589a1132e26041a6811f024223cc03d832f06ae06ac04380cf0fee02cc05b434d88c228b2059c64f0c9215141b6834d048602cc48281ab005e23cc08f813c816f1924327864d13620aac24589810906268429486950fc620dc16386ed0d66192c4d98311038601d431f89dd023e0484479807b065e0d5c0d58243016e241401789c089631cc4359864b0c92193c4d984ef038601d432689b10c7e15241b983710bae01ec08e88f30a1e14bc0d28087016a033c3fb42ab8c92193432789b1058e192c4d985b30c7e1dcc2f586950fc620dc39887050c96192432789b30c9a26c42d9826f055628b423085d085571924326864f13620b1c32589b30b6609bc18884ef038605dc03a863f0a9214fc29b837306e20db409a80d501a61fdc02f80770fda26043348415041e14bc0eb810104fa1b8422986670d561e340bf861f027e12c415547ed86fa0402382c6490c9a193c4d882c70c9626cc2d9831109de01d41b8836d13ba1c1409a81d71382083c0ff89048fc70b1c0e1848f025d1df60a089788d8f1d7436346ef838a) (q (ReplayFast.packedGroup 6 0xdb41b3835f058e35ec684804f146a156455184b90ace347a165c2cb13ca193c32585490a7e14dc1b8836d06ce0d7c2b582271af60bdc53e83eb058e0f4c0278a350ab22a8c26b84b91316261c2b7891085ef0dc41af836d06ce35ec53a83771a12014402982ab0ab20fb41e18aa30706158c1ca85531a220e3a165c04d00920b1e2a48537080a0aaa160c8b30fcd0aae327864906e20d7c11a859c8553007411f805d023509e612880ce848b24742ec892c827704ec07f4241883e13cc2a642058c8e16920d3c427019d06962e384fb0c55068e073843e83430c44310418382c6001a0bfc57d070d05f60e3805f09da060a090c1c3061a01740c1411d81b603b622a843c81430b34247852f061e04ba01cc6c503e100ae01c80870c96192432689b5005615242a280ed1332121c05085550aae260c48383a5005a00bc007817d0ff620ec0e38417048202fa076c11d01430284076800681432adc325864901aa036c050817e823b00e4043864b0c9219344da802b0a9215142aa85571306241c1d2837d005a003c0be802f13221fec41d840f01a3071c06840ed8072021c32586490c9a26d401583730a92151429f83670092013c0c788a503862a2c2aa85571306241c1d2802d001e05f401787fb1076105c068c2cd091e2b7405f406f8596081201cc549007215141d2806f0c92192c2a4837106e600e406887fb0c9a26d401589830aaa283c4e980b113dd01be325864906e614dc1af806f01da23da037c06f0a920dc41b9803901a2045c325864900de229402b802b0a920dc41b9803901a21fec20b82470a7e14dc20289950116048409f8143135e135c2ac89fc822f0f7c026808081db06ec0d38da880df192c32483730a6e0d7c0c281bb11ee03b4037800681db1924325854906e20dcc01c80d10ff600ac3278537009a01c403984051232161c4c889950ae203b2037c6490c960dcc1af8537030a06ec47b80d5022d00e632586490c9a26d4015800f00de15542ab8983120e05f4017802d10761fec166848f082e00e408d40bb81ca05c201cc6490c9600ac32689b500de15544c18557120e00b43fd802f02fa003c01c80570056105c32586490c9a26d441d848f059a071431f81330d361ce43af85a3023a229405d805f123226440f1837d034504761b9853f06ce37140c781a5000d00e602b802b0c92192c32689b500de15544c18557120e00b43fd8417005e20ec24782cd038a15240be800f00720dcc29f853706ce04cc34b87770d0202fc0d081a30552001c07e83ef031e10140ab811d1329068e07f8dc50205068602b864b0c920dc41b3837d13220184111891880df01bc0be802b0c96192431f83730a9214dc1b881a10b4a105c204840f0ff626544c880cf07be10120d0c00f0c9619243ad875d034220ec09a827883431a643bc89bd156e192c324864d136a18fc2a28537059a123c2f4813108e204140d0417d8056192c3248245048e241c01687fa80df192c324827902fa09e409680331a8615241b88373019e192c324806f00da264422281a2822f036c06c811684f3192c324853706be0dcc0de88f70a92283c55b8a2b0326290406b800700a62b2420283f3132908f639c86848353091c20b80bc834311f44d2417f95a228ac23589a482fb04d441d417788c20e12090c1c70116144405e867d0d061e543ae86b10d5a06a41a4817c823b022c47b41178c96192432689b50a8a14dc1b6835f08f20ad44d2807b0bae042c51740e9809636a205dc02b0c9619242b7805d114902e639c86ae80eb01d444f888b029a216a03ac07511a6050c4bb40b7850e09aa059ca3515460b9c53740779ae6169a03ac147028223c201cc461118100ae1b380750a7e0dcc324864f0072228403b821b031e371432589b30a92001c0d2805307d61184015899680ef0d9c03a853f06e619243278039114201dc0c78dc50c9626cc003815b1b6e25e44d485ff0c222b9203bc6490c9e00e4450864b136619344d885b10b6603a201cc0750c96192432789b30c9a26c42a4837306e20db41b3835f0072041405b80d31b0a1fdc41b80770342017c4e0801b120a086c4fa85b312760c642c3838b13e101de324864d0c9e26c41b8835f06ce0db401c8105016e361441b82cd091e15241b9807501a61fdc32589b3062213bc03b85b1132e02e41be8981003a02ca03bc0770a9201d4324864f06e20d7c1b3836d0072041405b8d85106e0dcc06987f702ee27644fa801d003601744c08905122a0df4282810280ef152403a80770a7e0fac2b586490c9a193c4d8837106be0d9c1b68039020a02dc6c28837059a123c1b980d30fee192c4d9831109de070c31f85450a6e16bc69386230f12199439887730bce11e44d0846d08de27b44e780bb0a5d02de32586490c9e26cc18884ef0c9a26c400780b7132e02e408b8837091e08f2059c1c30165045e05c80770c96192432789b3062213bc0e180750c9a26c431f85490a7e0dc41b3811701ee24ec0bf86ab0d5e199c33586e10f1e047431181d70ad608a409040b980ee00e4082864f0c9214fc29b837306be04fc0dc88f3028626a422984d2816f01dc01c81050c96192432789b3062213bc32689b10c7e14fc29b837306be16c424380b9027e06e447981431352135c26985f30856187c3c68667016d02e6324864d0c9e) (ReplayFast.packedGroup 6 0x1bee09a80348def09d468246f5872a1bce22083848de317742ad81f08ddb0e441ca86b307090cc62ee85db0c820cc433ec67d0c691bae1cd83908dd309bc2dec5e30b791b8633985528dbf0fcc1dd8d1b07251b761c18387072a1104367c3910d93355421846c59ac61afe36d8d048d67110421846b1894203fa1f3c3e7070d1abe19f81bc80d302c403446a9870a1a9e1ca83908d4b09bc2e646a383fe1a6e00581de8d2f0a546df4691886234ec682468f801a077a342c7690bb91a0e18982268d0304d407e467d8e6e1e6a33dc5e3052a177233ac2f101c609aa339cd4b086119be027866b81ba001a334c3bb0ccf0e541e883828963012c06b84b08ccb12d421a466187e60e4a32ec5a3073e17c232cc1c31b390aa620a82a8814307140504655901a20520d0c6430341194e322873c8bd719142f546358c8218d2319c6410c65179e32285e68c3b190c30e41df83a2077a1c6c37707190e461bb839083c307440f040c1838e030205ec1c7017904ce0e28132825f07140974131838a04c230fc6430c3d188e32186228c37190c30d46218c8618821ddc37907750ef61bc83bc87730de41dc43b786f20eda1dfc379077d168e32385a280071ba4001464f8dd21b72326c6e90d21192e39686a48c931cb4347463f8e5a19d22b4c75d0ad118f63ae87168c5f1e2c38a462d8eaa1a8a315c7810e9518463c086728bf71dfc3b145f58efe1d222b4c7510ad1154e3a285528a5f1cec29745f18e6a14ba2f7c7330a5d17b6398852e8bd31cbc29743578de60d5a2ecc6f106ad000e33080028bab194c001443186f610c221ac37b086902fe0e380be8b4f0754695426183aa09820f8c1d303e107be0e981ee87270ddc1c941ab838206aa0d2c64b034916963268d8a84f3073c13c41a7839e069a0d4c1c70351161e0e58db681a7073c06940cd839e0332067c1cf019d063e0e5818e837b07240de41b9839206e22c0c64b0c5d15c632685f08adb19342f745598c9a17b20ddc1c903751526324863c8a8b192c316453f8c9618aa29bc31f1b35135e30b861289770d5c2978d390de912c60c2817289171bac1ab448786ae1bdc37a41ad835a02a20bac0dd035a05d2209c1d31a6d10262b38563196d0e76027840886db01146a842c786ee0b1a1b3c7950d9d0d7e1ef82288597343c35b42c783a600e20eec1d51a7902ce0ea80b282c3343c36a40b384ea077203dc72d0cf500ae26b82cb06da0d9c1af82f50056058404385450a6e2a74163847d00f602cc07284ba86db00ac070839c80f70d7c1b682b30c9a151429b841308fa01ec4a085d3128d111e47280890fe1103e2f185dc87c30ddc1c983738bba1bfc1b8c7550ed90aae3aa8784848b023404a87ce805700ac1f08a9c8057192432582ab02c2021c16384870c1e0dc41af823506da0acc2a2853708ea0914545802b088e0834207835f06da0acc043864f0c9a0dcc29b8413037a25444a985490aaa00b44a4444786be0db41598447081e104a223c64f0c9a111a015c64d0c9214fc29b80b309aa25bc4b589410056175457344878c9619241b3835f05ea0bcc267860c848b193c32482450b3a2afc5338adf07da121a155c2ab1539121e0e983770c9e1934495892d0726155c6ad42ab890e0aaa1f0ca8308d229d2155c161010e0aac1f685450a6e11d4325864906da0d7c15c83e10c1a36fc251855914b6267c53043e189620d7c245836705f2038c134828306e2058404382c70c9e1934325836d04160f842c0856d121225444aa895311f615bc2ab8ada8adb29541538a2287c3193c325837106ce089411183e10afd15263f080891179098e0ea826287df1e0437d838f86ee0e3a015c64b0c920fbc015896f0bee25b2294c4b5133d0fbe325864907de25a2288c6590f05143e001865d0d8514162a980030cba1d120b0c1610c92192c307837106be0db41b38d7b0ab20bc4165448b89162ad42368a26891711a42388a2885971924325860d0c1e0b2c1b3835f05e6059c00344138916287420982a514ad135e06c839c8977132c21f44b181b209b2222c377072607ce00186fb0f02194a0b0c1f30596281420083cf02c211142fd839c82c3100416583cf02c217ec003416186ce0d7c17c8a9d06e20db46bd8a8b1afa0acc05982a30596193c326837106da25144a385570aaa23e449f8007041a058401680a88917104c15182a71449121e1658d16890735140f841f383e60b2c222846f81c6001a223c95111f6155c4a94445953a0dc41af836d06ce35ec55182f51afa0acc151840f00f629d454e864b0a8a14dc511847d08e225042fc8954881f03741ce42458c9a1924122840f0baa174c48d440f8c921934122807b0bae24ba204c1ad01590fbe4cd85f913390f0e3a38552873b0b2c003402b8c0a17fc01541f38a7e14dc1b3835f05f2135c1ce8aa314fa28d42fa84b9008e0de4327864b06e20db41b3835f151635ec6848a9d14ea07cc69a8a9283e70de4326864b0aa61cfc3a287810e5a1bec35f871103e607bc1de865507a226244d5439d8a7e14dc26b836706be0be41158aa314fa28d42fa84b9008e0de432786490b3a34241f68d1d1ac90e2e3a08d18869b1f6c3f480950f950c660e9897c861f0bdc3e880950fbd0bde045808d116d0b2e327864b05962a4c2bf83dd14fa0de41e8803b06e2)))) (q (q (ReplayFast.packedGroup 6 0x275412389dc93ab072c441854106ca17cc2a2897509de0c440e488cb0a260cdc320854b06de27644ea89dd9b4e25c24eac1bf039a20a40e787e50a8e0dac20b84bb091e27524ecc1cd1052151c1b582cd13ab15c44b949d38a960dbc6d349cf817e027c2ec49c18392072c30285f9120924760e481cb0bee234648e88d0937f265c381838e8ba70dbc1b281cb039e174a176c0e305da09aa4dec1c5038211ac08749b58d42054a27bc4f7031d06e60918521037126ce16b85c50ad926be021800288af115c22e8374934b0f741e6499783a6000a20ec193021909e613c841d085216724a4c3210492088a3a1c3cd08320f3a309c6250c2516161108d7107d20ce62c189490b090c4e19c81eb062607a2387c9390a2e0f321dbc37b0e8502ee25185410a7202ec21589a509a626bc4cb803b0396073c04083e907a207243378a79151e28842b280a907da0edc3878d47086a11ac53949b181c6357a4d7c9a5133526b66ae871a9357085c34749a58076350c53989a507da02ec2518d5708d628824d2c03b1342073c0e58117134926a62318126934b278c01e8a00934711ac15081dc9343073c0e480a8933b27341cd8ace87830e5401940bb933a280405d8a810076132c519803f13c6073c0e581c901020f04054499d8176010c51984cb1501266e53c8045140102ee4cc899701762a024ccca79008e28ca4cbc9e3008229e22bac6190ae9265609786cb0cd91cfe39f8262932711040814991896e10d2213c031006a109c13c498f8f9e041c3da498d87e611124c5c2cf03d111fe1238417040903ae166848f026203ac05f447b88fe14cc23d4989892611d2239c089066606aa125c2d10496083219dc2cd0bcd06de073898b04da06dc19d81bb08e626224c5c0e7067e06f40dd89898a3610fa4c3c4b7086526161ef8382930701346b4421d843e087417e41a5863a06924c0c29103d105fe2308d3f052205fc2e8497f88020f2a4bec671004925ee23584308a4b06140b54345868a14940dd4979888203fa4bbc5450b9d25be0ea81d318b925b624e849b070925ae2498491070925a61c383cd0706126428b84f108360dd2015c51500550a26259843284130a241044919886624642de4209841207a24afc4f906e90d7e1ee835e92bb178c2a8856092b7132421f402b892600aa189c2d1062506f619f81230a4206f2189c24f06260bf24acc1d1149a075453589578396073406c8d7892ab1c8c218495188d6355a17ac2f502d5253e0e581cd01b203f2417c1cf0392073441787b5011620624a6c1cf039a00c24a5c3770071252618e8577034a0e1a2a8c7010e99153e2a8854f001217524a3c115072625163268702928314741ba43bf8ace12e41df493f86f2348a2ebcd0b1a1e0e442eb81f08fef074c15087f685b70b6c2b6493d9b32086249dc51f0682152249cc3dd079524d6190857d0a8923060fe8561118207c2498c18b01f524be1f48382848313cc27c843c805700ac12048d5805623522a6c02b1b490dd6015854c85fb00ac1ba42fb85f60d6417e492d88d20e32495c05305e5241648288ee923b050c444491b807a358a48ccd4b0ecd245e1f6838e922b07d40f44913866e18d2422c851020e201a400c84502122002488c7930c69242e44888dd0282258a457c0e5099a05b2454c83f115e051c454448383a6120a01cc1d308e20a9c01c490985423412483c395071d06b602781ac920b25d40a0889c813719dc04d4903896a10ca480c047077d23f669686d91a0923ee0c280d7020123e60c8822b015923de0c9804302aa1a7c08a48d38bee234a47ac04d07be0f2a2e9c22500fd0e2e2b2838a87df0fcc1f789a680fb174c03e47318076001a2bac7310ae923ce1f6859c91cb078c11248df83f607ba40ac81504c12306331874e917b0de468f48a5852a228e13782688eb707d43ad47998f32168a450c6c90725176e2f185da913f1c041c748938086358a445cdd30bd920ee0ea8552906f12cc21a482783a63432034c03d00d1205669d8432901b1adc68581f08ff718ac2b047f78a1e07c23f8c6b50d1d0eee1dd83ef87de1c2a3ccc39f0f311fb607182f48fcf1b2c09947098e120d5a0b4c169000d1f8e16985708fbf063c18d80fe8fb70c7c11347a5868606ea3cac4cd01ca10f23c5c1f3071d1e262f1855c849b02b405480d3849a034a3c2cd4b086905860b08d048f07374c490478188da10c23bfc2a303e11df615381f08ae708440f5826f07a215cc2dfc387088216fa3bbc4cd01ca10fa3bac2a504c51db64f689eb06e91d8e2f185608ebb0a8c68244218bc616ea129c25304ae0e0c2108da68eb709bc0f4475985461c360f881f50e191d561b886c08e1b1c340f447538b3e157a3a8c0d917d51d2e06c8cdc8e5711b4395474988d20e423a3cd930c6916b6142826884a716b412b825303cd1d161e883868e830e541c2473f8db2196a39ecd1503bd1cee30a860d062e160239cc2d30ad91cd6073826a8cd30fcc33442bb8872118c35442b785760d6c15b46698cd20e3a399c1fd03e1113e06d844f08791cc63a987068e1b09bc682438b87761c341c544b185e212c2397c70107211cb622084328e570a9c08a469b83f21a6a393c4411a8e10c2392c2a71a0d1c5e6c681148ce719cc3b7471587a211041c34711894610d2382cd470cc9) (q (ReplayFast.packedGroup 6 0x8fc12388650af21b1a30dc577123917b6208805f0bda18bc1ea42c58aea0b1401c86130b5e15ac0e481cb039a197c03a85c10392072c42383370a16234448e84e10da2186a162c0390c2616bc2ba856b0392072c0a3814d0cbe01d4302850906560b1442c83050c3a1b464888786858b07340e585c084f707240e585750072184c32f807510a60ca44ef85af037e0b8c4e082e70b8621c416289211b1e09ea363c1c9039622640a088ea8cbf14e41ae85488c3f15d430f89728cbb15d40e481cb120918ce69981f08c3f07240e589ec8bdf15d40e481cb128622ec0a188728bd309d432f84308b8f01341e645c588d21b722bac1c9039605bc5194557839e072447087ef01122492287c401079d11fe1b7835d04690d2612385a28617091c20b865c807307240e5816f007228ca119c469114108162b1857480af015c2ff85f911e1015e46988ca8073151c1b581cf039206fc0e583650a8207344ea8057040a05340a387fd0f76274c42a8647082e08cc01c80750c2a0cac2a2863510b21e5c3c984e1060a374c2f4861f091e16bc2b688568073072c02b8205029a07240a389d310aa053c01c42e18fce17ba055cdd30c4100e60e581cf03921eec20b8247039a1ff43ce89590a8e0dac2cb85950ae22104055884d10ae023450b8a07141a27ec2aa85570bae00e42ea801101d508ce0e58057040a051c0a681c90a0e2134284859500e908160e781c90a960dbc10287c705c2274c02b89ef140a221c24781bf0392072c102884709c608cc18580750a121cdc3af878f0f36073c3e389d506ca1504466847f0c2a18d431985450692178c30f88d086170724102823300ae27bc5028887091e072c42384e3037e0c2c297869d059a073c3e385470a96135e4c9847388e6284c46144738d3a04ca185c057039208142838595118d08ce0e482050a960dbc323823285c3105c119cda7119908a622488c8840b073c0e5805702861ef44e98885082e072410280750c8208a428589ef13aa151c1b581bf06ca150431a879b0c2a151446884e10e6e123c443856d0b5e1e5c6e9879b037e072c270861f0e6e0c2c244886f0b8a2202102c1cb00ae050c10285891109081611480570a8e0dac2cb82050ae2221a102c1cf0396050c3de88690112105c12386470f3e052c28589ef12b206fc24782e10e6e17a429786d10ebe028c0cf8233040a11cc05f8557020e07c4008850e85c3072c0e781c906ca150427084dd094e222444085810b2a02ac2288a0a8453072c02b814303920cdc19980750b2e21a202bc0570a960dbc11489dc8593144c4894229839a015c4148a0512e6123c16682290396220c0e787e50392232c0df836506de091c20b82c9033a0c241868179126e243408d801b11ca23fa164c1cd1052073c3f281c9119606640ca8333065e03ac48f89430353003c00d824b11fd06760ce8417048e12ec1ab817b047a21e40d48193025d0676123819c8143091c24782cd062202840cec19d032e2652050c31109de105c123848f059a12ec0ca80a08453015c0e481cb0c8e19044b8858900e901be43c848d1325015e0e489df05c2050402b848f0b8d015e0e482e10282073c3e8830313be072c26b88a70036090c164870900ea1ca44758417140a23b42ab811b0592090c00d81c903960d941b7805700ba22a409982290d32075c363806e8e53073c0e487d1037e163c2c888e1015622dc20582f7064e26e44e7470993be0b240e781c902821f4418181bf0c820cac38444d783920b840a089df09ae0b342e3ca0511d9135e17081410392072c26b8327065622dc2b7c59700e9135e1708141039e07243e884d7048e226a26bc2e1028222740e4830313aa151c0df84870f22135c45c856f11da0b6c2d785c313ca187c477456f85c205040e484d7117206fc44e830313a623ac24387290f220d942a0856f0b0216bc2e388e909d2112226bc1bf05c2050444e83030cda1b2c4ef84d7026515be1708303028227540e481cb06ca0dbc4f288ef0342187c2d9856f117223944544993803a04ca44ec1c90c8e226e4e988ea89af072417081410a960dbc26b86471b4e23aa26bc2e1039205044ef81cf0fa2007446b826f060606fc0e58357017205f448584d70ef30df447444d7839607344c942e183960d942a081cd09ae22742c082e10b83170c2e081028e13006c121870885c315041b281cb09ae22742c085af0392214c19481cf0f86277c2a5836f11360b342478da71132091c20b8a0f142a0c0417f82e110ca21c450d885f0036155c2f58aa90ef20a1404f822900ae030250dc36506de239250ac1cb039e1f0c12382cd0c8a072442981bf09160d9c50a8089011621b42cd8894942b072c118859710d9284e00783a4941f072c26b889d0a820d9430a854489af07240e588530652277c1828a0511360b3426b86430396073c3e181c910a6275429c81bf0a960dbc1ae854900ea144c6d38899048e1d1a502c54706d615c24fec1cf039a00ca4eac53906ba17cc2a489d493eb073c0e487c7048e2332443c1c90396233c0a1888691a307240e588d093e3073c0e487c7082e102c466858f118d27be0e481cb039a200c0a1881093db226c0a088ec93cb050427788ee93bf07240e581cd1036050440449d58a820d942f98545039e07240e5854b06de01d44e0891d0fca) (ReplayFast.packedGroup 6 0x220c2ba8075020e066c19489110d2503060e481cb0aea015c05a8853039e1f0c044886d011622542cd80750c82064c4418329039a20240df80c1032e123c16686e28183041c0e580570392214c0e787c3016a022443685750336027c4418329039a20240df801b10be030430f8645059a122c3c986350add041e0e581cf00ae1f0c0e48853016a15d40c9809f1106052419481cd10121e844ac81bf06ca15042f982e30a7e197c03a86410c0609ec30f848f059a19b436581310022141205ac1cd0396015c40481cf0f8602d400e888d001e03ae2a3854b074903060e681cb0a8e170416d40b5832e072c0e780570f8602d40e48853039a20241b5835d01d602e60828107057221da04fc0b50396015c2ba81c9039e1f0c32e80b909d6139c4858897013e03040bd80be818307340e58809039e03043e1417b817a072c02b88830cba0c1432181c910a60ca40e68809007215ac2a3836b037e19fc11e8dd306ae187416685af0e11027e02b81cb0392214c0e787c301162254044886d0aea027c03a80bd016a220c01c856b0b260b243cc86c6813f072c0e4805710a6073c3e1817b112a027c044859b10d9027e02b81cb0cba02e42738897039215d4275890b11060c1432180b510a60ca40e68809039e1f0c0df809e82f7072c02b865d0172139c44b81c90aea13ac4858883060a190c05a88530652073440481cf0f8606fc045809f940a187c16685d9013e02fc060c01d06fa223205cc65d017202f62f9853906ba07240e585750cba015c44185f90a9201d205cc1cb00ae220c18286430392214c19481cd101200e42b581bf0c421e4415f8486816b072c02b8883039e1f0c2ba841708161b1c2c588948143163c03a40578aea00e42b581c90142277c02b80b9016a0d2c1728a050c3e123c05e865d13ca06843c686cb026615d405081410392073c3e889df00ae02e405a8327116e0c940be88be817b15d405089df0282015c05c80b5140a187c24781c903960cac03a8327116e0c9445f81cf0fa20c0c01c856b037e05ec3638417018222a42be88dd00be13b40ce875f047a1c6439b80bd07aa0fd42cd88e0833b073c0e487d10333105c1a440c1882e017410c86cd047a03040bec00f0036092c453417b8392073c3e881cb0aee15e446e808500be278a05cc1cf039215d405081410fa200e40e586470c861b1c47785770af22374042805f136d015e0e781c90aea02840a087d10472091c45b86c70b22073c0e48575014205043e882470d8e00e40e5823f115215ec46e857913ca1974181856b00ae06843c780b902f902d62ba80a113be19642ba80a113be0afc05a412186ca15042e1811b8c2a14fa05ac1cf039215d405081410fa20c0c4ef81bf03961764243892106ae0e7c3c88d7500de235c05a811b024212ec27684e90ef2242a090c575014205040e481cf0fa20c0c01c856b0a4e168c36381210cba188402b858f0b220bdc4704121839e07242ba80a102821f4401c81cb0af20484454411b837e02841818921016a17641cf809f039e07242ba81410fa200e42b581cb017a017402f88a9121615ec1a486c6816b073c0e48575014205043e88303007215ac0e58411082e242c363857b1152017449e40a18aea00e40e781c9037e072c0e688cb10521f9408d89d9140a187c322848f0142184c32f8075066e06744b880b50b16259205ac1bf0aea072446581cf0fca07344148a050c3e191424789d90236072c01c80a10c26197c03a8337033a25c428980b50ad6102c045817b047e24342bc865d09de1cdc3c7862282f7176425d809f02f602f2050c1cd1052281430f848f0c8a276408d81cf0fca07244658575037e02844b88247082e06740cc819506660cbc075891f035217ba050c1c9119615d40e580a1066e0ccc03a8591123d0286502861f0c8a276405a811b039e1f9401c856b037e072c184848701421e44486805d13e602142bb865d09de188a184c1cd1052281430f848f0c8a02d408d81cf0fca07244658575007215ac0df81cb047e08e4486891f061215ec2c8865d12c601d427786230822144c44542bf859a065a05ac1cd1052151c2d780b5057e0b342f787390c3d02d60e68829016a19662478197940a187a05ac1cf0fca02d448681cd105215d40e481cb055225840cb84ed09d2242c1be8966832f073c3f281cd105202d4486805d047e16bc08d81c9119615d42a381bf02421bbc35580b900361b2c47f812f05b6065430f864506ad02d62d7811b039e1f940e688290392232c2ba80390a8e0dac184865d0c8613bc0508355048e25c42b6857b0c3e258c247841100be02d432c86ab032e1b2c09740a1861219740e787e50392232c01c80a112e215ec4b1841100be1ab404f80bd0112022c48f859312c91ab60e787e500720c2432e80a112e215ec4b1811b0d5a05f2050c643039e1f940e688290392232c2ba854706d606fc05087098ada187a184c11b039e1f9401c85790afa25c44b1805f09da0c2435680b48613073c3f28417048e00e42b58179873e168a08dc57500720d3c1a8830d02f20c24188890d126e25d42bc89710e12073c3f28417039a20a42a3811b0912123c4b389b30c3d1c264868937039e1f940e6882906d60dbc007801b1b4623fa368c6230822222a03bc247082e01da317c1cb039e1f0c44185750072))) (q (ReplayFast.packedGroup 6 0x136c29884d880ef11c41c8407589ea14fa037c2490469015e11081e680730f641c1841b0795003e0e481cb0aea01f403a8057001e05340a3806f0072141c2ca884c80df17cc32f40398aea015c0078147029a07240e5803900fa01d41938597108100e60e481cb0aea027c02b800f028e07340a687fd059a123c0e787bb0c8a00e42b581bf014202e4454830100de138426f84dd10b2212c427857700ee2152037c7910ad607240df81cb0a5e188403788588173072c0e781c90f7606fc05c852f0822105c425857b10a902e60e481cb0179028604f857500ae003c0a381c9039a072c0a687fd059a073c3dd8645007206fc05c88a9014202f627084df10b215f442540a18aea072c0e48057001e05340df809f0c8a051c0e787bb039a1ff416680b91152123c01c856b014221642bc830b10a902e6180823f090d028604f857500ae003c0a381c9039a072c0a687fd059a123c0e787bb0c8a00e42b581bf060a1884243878f048e08fc39b8855115210442bd884a80fb027c2ba8057001e051c0e481cd039605343fe82cd091e073c3dd8645007215ac0df86050a120cac03e885909c20c14310878f0f221cdc2438411082e08fc42588550af622a203ec00f0656015c04f8575028e07240e681cb029a1ff416681cf0f76191401c856b037e01f426f84dd1096213c2bb857d10aa22a4180807780ee15541be884880fb00e42ba8057001e051c0a6806f06561424302809f039207340e587fd091e19140df867c80df072c0e781c90f76104420b884b0aee2152007c09f0c8a015c2ba8039039e07240df81cb13de123c166800f0c2601bc0a184e30f8e197c03a8509017a015c0e481cb0aea00e4007861300de050c32f80750a121e8c0e787c709c616bc04f89ef091e19142b58959037e028420885ed0e6e12e41d483ab0ef60cec03e8ac08143015c2ba806f028607240e58039001e184c32f80750a12073c3e3814509c616bc04f89ef059a123c322856b118a028408d81c9039e1f1c0df88cd082e0b8205ac1330892365434a40a18392231446187a3039e1f1c2478959003600446b180a10ee60df46ca822881431d34166848f0c8a06fc2f5830b0abd01be0e581cf0f7a15d402b89ef00de006c05a885c80df07240e585750072003c309865f00ea015c423850b039e1ef42d7809f13de0b3424786450ad606fc03780a1110a02e41a8823f10c215ec2bc887d0da2234205cc1cb037e27bc0e787bd0392211c28580a1110a0cdc05f84110242186c43e40a1848e105c05f406f8aea00e4007861300ae12a4253811d15b1003e0e580570aea01bc0a189ef0142137c26e8881017200e42ba805700de050c0e581cf0f7a003c4428417048e027c4f782cd091e15ac0608193026205e434c40b9839602e443e40c1839e072c3de8417048e034205cc1cf03961ef400e837d10f502860e781cb00ae15d403781430f7a003c442850b013e27bc2478645017200e2007c1cf0396015c2ba806f02861ef4285809f13de0b342478645007215ac0e481bf025e028442e80c10a5e17c439b869d0c7a1e3c0078861047e05ec43e8577020e234443385f7097601d4199859110d1003e09781cb13de0b34247856b06d60dbc2bc88d10ca621bc0f18133001e083a0bdc1cf03961ef403083d6820f04bc2b581cb0af615dc433862111a1030602b857500de050c0e581cf0f7a027c4f782cd0c8a00e40e48411081621f443f857b10c2163c11f8075066e030409040a1807215d402b8143025e073c0e587bd0a16027c4f782cd091e19140e481bf020e1044205887d10fe15dc468817b0bee02820bdc1430396073c3de81bf13de142c0978107082221f42bb88d10af6219c00d82430ad6048431081950f1a1b2c098412f8396138426f88d10aee21f2083c01b048602fe083852f033e02fa090c1cf03961ef42b581bf0a5a104443e857b0aee219c46884870f22188208dc57b11520c3402e86ee80df07240e787c70aea00e40e5806f13ea08fc11c88a9116215ec46284110b22046a037c0570392072c42384e3039e1f1c04f857513de0b3432280390ad606fc03780750182046c20884170816231446688c70af615dc2c988a911a222c41868621066a1e0a08dc57500ae07240e580750182142442384e3013e27bc2478645007215ac0df83650a821cdc3c781a102362342060c3650a8217cc29f891c817b007420a82e080df015c0e481cb108e138c04f857513de0b34247864500de07240e787c70a8e06fc2a589f10a5e1a7426b40b98ad606fc185406f839215d402b89ef013e00e42b5852b0a0e231c2c788cd0392073c3e382cd091e151c2a583490ebe1d840378472813f027c2ba8057028e050c0e48a05119d027e02b8575013e07240e58887029a215a04fc0570a8e0dac162856c80af151c1b580570ae2187a02bc057013e072c06083550392214c0e6880906d60d7424780bd017204c205ec057013e18bc32e81cb039e1f0c11f8865007215d444182470d8e15ec44884eb06a215ac34a8dd3017a1882083c19303360d4c09840c18396073c3e1824310be02d61b5836f001e083204fc1c90396015c42981cd1012073c3e188830aea027c05a81930112022c43688950b3603041a782ff10e2048430f848f025e072c02b80b50392214c0e787c3011221b404588950b36) (q (ReplayFast.packedGroup 6 0x3ec18fc31f0eb1183e1bd8d6289e31894309860f0a3213c426946f18ed2342c687846905461bc43a44689826a109a086cd050d1204323acc0fb01fe13f40c7434988d20d223aac755180630042598bfe8eab315c25c84b718991d466258bc48ca7194c6428c09097231e2329c653096e12cc60346538ca6304a170c0e708790b3616682e08e7f037c39f474388da1c5e38b81148e7f0ab413f826685ff369c2ce42c385fe0b0a281c503031d1cf606c826685870b0c2454737826a049a12cc259019d1ca61348719862609aa24ec5cf0b92127416b85708643160c2bf832109f614fa170c49105c11ac61cd878a8c8f13c4248851506e900ae01583848c871ac42e645238e86148c1e7402b870e00ac21e45c1870a0e0c248895e8aef00f459b44e980a62ff2254c37b09510f2620d83c88617124418544cf89d202d20cac37b0329065e3238196882b0ddc4df432980a6133a131c0530829097e08985771a0907761f9832883ab07ac12f81e6829f010c5c1414d83f6190a0a5c46b054205340ee814f0296098a0a6c2a108d6075432d8195029a17022bbc26f025a03fa0a4c46d03aa15dc33f86db0eea05240a787179b1a1c6c21a41498e56052433f45d783aa175a2c7c2e7096e010c2c7471181b203545f3470f8afe1624306470d825a04aa384c6ff0e061b64382c6630eb117c623485f08ddf03545f846e381aa2f5a370c46b0dc20ecc1da89508dc3075422283af032905362fe814d0229077623581dd08691b7e06c8c9a8dab036467346d181b2338a366c0d919bd17c617284310e361c8c685864f0be21d72365c2a10e1917c6137825d0be10b9623482e51a5d1b260e081c502191b1e1ca830c8d8b11a421841ab808e12d40ca40a3814606aa17bc56305ed1ab629a84d48d5732c42b38ca48d4b11b415445778aee358a34ec4b512011a666a984308d2b159c5f2425f84de07d412f457788da15da349c2d1056515de3248d4b0aed19fe23682a503aa196c0ca85fd0db204540a687748cfb0a9423686908cef03545f146739a9620da336c4d3001d19a602380431751197e6598567198d197666c8567197119662048cd48b8307542e04653896a3202321c80d03bd18f60c085e68677036419d44db81b2136a31ac0d9172915de2bb872a8a7b010c0c9853d0cb5165e02181930b2e196a317c0d91941188e06c80d517dd187e06a8bc68c3b03545b4461b81aa2fda302c0d701aa2efa301c5e10d4914f62fe8114879314f429a841f09aa0f222fbc0d516c515b606c856c89b3036426c45f1922a07c22f7c1d51a8a0a840ce875b03e116f636985fb0b7915be06c856e8bdb118c4c845eb81aa2f2a2ebc2a10d89170e06382fc8b830a8439f45a381b22e5a267c4cf0799166e36181f08187030c04045978c5a05522c9c46d054a19cc2074591867a08d22c7c1930ed610ca2bcc2e7196115de0a584348aab03642aa457583f61cf22b7cbd501ba305226fc0db09bd15b606a8be88abb036464b43b188d60ddc28285530e02352c19383b10869155606d8ce08a9f035406d8bda8a5f03545ec452d81aa2fd2295c0d501ae2ef2293c6470c8a1572289c3af08690efe1f680ac84c70efc131451188d61992285c0d71839141e08a814d04c513d61cc83971b2d138606d84e088e7011c23941f386ee07cc18644ed88d61c12275c63f0d71139e06d8cb289c7035c5fe444983261122270c0d517f10dce1b9807689bf03543a8447381b611ca26dc0d517a9136606b8c1489af0c346aa897a8953075425b82e70ac6144417b44978062069c01a4495847a34cc1a9448d8cee0262244c5e308e20a941f0448788e20a944a3447381ae306a224c4710229105e3618d06882b133c1e74411901a0782205c0db197d0fd62f08560866f1c0419b43d786ee224a1eac4690546092c0f8433788820cda125c24b0d850d4e0fd835287530a841d443bf8e2e1b521d6c6070e550eae04a8d06875304542fe8d8d0dfe1c6c123439f86ee26ba1abc3ed064d0d560fa877e86a70a840f8435184de07821a7c0d517b90d2e3818723048d0d2615182c6866b11ac19a830c867703545f64337920e0e020eec71b03ba36340a48114866b355421a432f88b20cba199c2e70ac605ea197c3a307010b1623583770589068625a804703410ca623584b51aad0c9e2358392864b11ac4d6897a857f12d415f8723085d0c36235839084931adc35c8d0f04910c2e24b849301fa01ac01943098396073c03f4301970a15945c542f78c321822172cd3b08610b8e381839085c30f3c3a1894085b707340e580fa859b13c427c83cc859307ec15442c5857e1c8c33242bf808e000a154c2a703e21d54207427b84ea1d72125c7010493352c123c39304870fb438883ce847f12d40238932847b09d4484423982620f0a114c3ab075a068210cc4b30ace0eda107c2e7096e20520dccb910ac62e2a0d4c723130d068638f8432833f0114334419d83aa23f20cdc37b0dc102d624480b4832f071c185419583aa36ea0bec045131905ee0e88d2482f307544d7414592d20f2a0a1c0450dbd04ce24682a882630ddc4cb412f85a2262a090c3dd0e1d01a60048068823700f42a74107808e0efa068c33f0371030624d89b2817f127416d40bd892a1ce205cc4ff126902862eb8560813f1d2423486c880fb) (ReplayFast.packedGroup 6 0x10b6093843701f910a61bd837915850f5e179866c87870ddc1bc8aae86bf06ec35c415f86ca0dbc1af40bd817a057a1dbc0bd12350ec605e860e873f02f43584239817a08e210cc0bd04310e2e05e853c86db02f42ba4341817a0ec219ec0bd135d0cbe05e83d685db02f41cf41f3817a07ca11fc0bd047d0afe05e82be834302f40d042c5817a0b12102c0bd040908a605e8228859f02f4282417d817a05f2160c0bd076d0a3e05e893e850b02f41c5419b817a066a140c0bd117909fe05e85d484f302f43284259817a195a128c0bd0cb5079605e83c283b302f469641d3817a1c1a0e8c0bd0aa506f605e868c837702f46b14003817a000a0d8c0bd0889069e05e836c834b02f4694418d817a35220c1c0bd0b2d05a60e781c9116605a43ec80950f9105a60e781c90581059625182df001d058e09c845b01f9048e22c845f06e90446127820c817b074c0e88c3112de0a0c05e40f588c21732068c39b0ac215441c840c7928a0e42062c4fb0c1902f64b7895901b21ca203cc157037501ae25a815280cf10a412c4029818a287c09a80c5143e02f4063844101aa07140e181c703820a5407f826f05220a1c5258a691a0a1b6c31f80290f52001c035803b13c200343a28066805300a453f80bd018e11040628a1f01aa0cfc07e8177070e0e841d181bf0a020dd40d887df00f20442063c0c5143e035454b80c713c203d4525800d03a200a453f80d10245057e48d859a82470dec003843100761c7a07ac0bd052206fc05e80cb025e07ac159833d0682001c06380c5143e04d4309827901e9032e1428718818f031450f80cb14d2037c15782ad017a00a453f8135037e031c088c1c5038e07043d480070dca344c0268a31037629dc28d84b50f6d032e0628a1f026a031450f825b01ea02f406a806b067e0acc14580ca80d707140e181c10ffa01ac6a140f5838a071c0e087a900620cfc34940c7818e044414782fc8197118407f40c9849e1f6a05eca95018a287c0148a7f017a110406a813501fe03f4167831b150a2a5c09a81c5038e07042ac85e3103a1ee40918d43106601ac2c3842d106902f60628a1f005229fc0e281c303822a5c06480bd01ea032c091881701f21ff2065c1c5038629c4234880701f220c2064c0c5143e04d40628a1f152e00a453f81c5038e07043d4812301a21ed205ec0c5143e02f406f82af055a2a540df80f501fe03ec08884fd01920bf40c780cb04aa19d401a853f09321ce41ba81b1037903261b180c8821b26d438e40f5818a04d450f40c98a9a09aa05eca95018a287c0e281c7038229a406a8135021a09bc13a80ff01f6292c27e8163024e1ea405e800702be03d4064804f00d60c8c2c081a7019e0f8c1c14163818a287c54a8a69026a0354086826f01f609d4525812f037e0cfc0b28031040e058a0b2c0fb037e057c0b1cdad05f9057e128825503c9044649885c2821b0a54534802914fe341436d8d4b086203ce54b80d188d229c2062c02914fe29c44de846b0bfa1bfc35389bd00db363438d86f312f500a60e281c1052a00a4534806d018a034450f80db01e6292c13a8a9508aa047408087f908c6044434586a1000e128c0e181c10076057c0a98a3081e70a5403680d1143e07a40fa8a510d9217f436081f081a30384036813508a603fa064c0fb01fe07140e381c10f52049c03580bd0eb20c8c07a40c5852a00a453480db00da07140e08d050db6192c0648a9f018a07140e181c1026a03ec4078d430076055c51882e702a1032614a802914d2036c03681c5038e07040688a1f026a03ec40787ad1a860274035812302ae256c02a406d84de00a453481c50386070414a806d019203cc07c87fd01a2287c3af812302c605943bb880310122a7c0d285ff101503ce14a802914d201b406480db0f2a03f454f831b01b603f43ca81850312036c0e281c1000e056c0ab85871022206c08e85ff0a7e207a068c1c503820432064c26f038a070409a80c5821a287a036c0db04de00a453481c303820a54518806d01ee10f425180c50ec2054a062c6a10dae3412036c02914d228c406d826f038a070c0e0829500da1ff43b080d11a0a1b6c3258153094610fa036ca3101b60a5407c831b087a128c27b806d01a210ea03ac04d1a8501b60e281c3038e07043d4876100d6054c6c8875e80530a5403a8a3102d209fc140802900da031407c84f705c103160e281c3037e071c0e087fd0f4e0cfc0db80c505f901b60738761038a070c0e080f7026a10ec1708a1f08c6128c088869f02a500a61418a4b03a228c407381c50386071c0e08d1313fe06dc064879d0ffa1eec07b8135005210ec50f883d000e118c29e806d03b220fa064c0e7038a06fc0e381c101f203cc0c6843b05c21ea428a80c900f20cbc1ba416980ea28c407382950e6a0b7c229843b05c2040407f846309460c5427b81351a26287c47b89fe80eb039c03a873505da19d40b4811d03460b842278a95017a14fc0c180f5838607040de80f5108621642d98856837b07140e08d87101d01d607381c503820a041438265152a05cc2668075153e16dc0de80f901e610ec40b881f017a16c440e41bd838a070c0e087fd108e216407b85f9087624ec42d417384ca039c0d182e101f205bc0b9804f03791d8601f804313c2344c4ff475f9a86287a309c005009e))))) (q (q (q (ReplayFast.packedGroup 6 0x72c0e78015022e016c2a380810a7211f40088a07142e0ddc238827f04a206c46878d4707da0074505843108820bcc23886a8803b256c2648005079d005600883c3002a113c1e883e90216050c00e8a091422011c2b282ce803b050c1e18011067a1c4c00e8acd157a2b8c1f98565134d007600882f30786050c021827f1b1a06ec36d8151067a1c4c38185390a9610142a3808108fa00745578ab90aca08fc1de8ab30946051c0d18775154900761798011039e07240e6844908e201dc4c7817d105e0e5400e80331395050e1798a47147228ec52189f908e215940a1410b8092004c1844015882e016c00a844107860044179810b157a2acc51c8aaf08da0afa02dc05b1465042e179801f078600441288d4708622a0200ac547010214e423e8015087229cc4cc82f30786004400f827f1a1e1aa2031c37b0cfd016e01f89e280b31cb41c0401989de0c9a00bc41709a9005629c8541082e134a008c41706de0d7400c8087046a004400a81cb039e045c22783e90ba6073400280fd06fa00cc29c854106de0d941128da109a6021c2a58405002e0c3c0b48059133a2aca02cc1cb039e004408b836f089e0fa400a8365044a368425a8a4d0016270a00cca01002a00440e581cf022e113c1f480490ba5005620b81cb039e004408b80131b42255c16d40118b3200444f182f30102151c29c836b039e07240e5835d039a105c4ab82b508f2005400c8109100201643d74019839e072c43a80590fc1005617981cf0392072c0e6810b108a01644c740118b32016c008838508820bcc4fe89d1082e255c23089cd1392275c2c989da802307240e6801900220054409405b8b32165c02d82f306d60d941b7835d082e1db423589e680b7151c2a5805b06fa255c1d2841703960734081894d03c60bcc031846b14be15d4553406385e629642ba8aa480b7073c0e481cb00c61eec02d884a80c7073c0e4806300b21f2a2cbc9e30b2e02042a385390b37105c23b4599949a00344f14597839e07240e587cf00b221420a0c14110e9161e1de8567154101be01d806e8b031fb40b6457d8ac60742032c0650f5515ee0e781cb039a05943ff80610f4d054617982510c5a05422bac2a103a9113e0e781cb089d155e01f84d08aa711ac0d8453f8aa614fa0b2c1cb039a20140e781cd104601743d84151832605440b283108aa7073c0e481cb0aa6212c02e87ca8aa7073c0e481cb00ca01843dd455188d613422a6c05112fd152623684d08a7f073c0e481cb115620fc02f87c48a7b073c0e587e9121e01744474505839607343ff805f10450c460c989b504b103960728310888f110445043d781ae0f5a216c6bb03c9105e06d8414862307240e5831087af07240e583d680630394265803087af013c0b543118996014c0b642f38102288216dc1cf0396045c1eb4019839e07240e687c900321ea2044c08914c909960dd84168447010c25b84d0806307240e58030810307240e6808104460494216800f04ca0c42040c08101be10b400781c9039a0494132c26505b50206216800f0392072c1b2835d05e6111c04044fd894613461bd84d089ef1f043eb80650fd510b618880df0a8e14e40e481cd085a11d409344ef9a1e06f2188c31114d51346158843485eb0d941ae84c9001e0bcc22382f4837f0ddc0df449983761afa216c0e10392072c0e6842c889f004c04243118622038420a444786ca0d7449544158396073422980fc87df0f741c1435f801607e41a6c35f03c10c4654081cb039a035407e82db088209bc0e481cd024a049c14a84630d210b8e00481ba8563000c39141bf80060b8a0ccc3d3034903ae0e781cb0faa01943df40179396005c5574031809e05b200fc46b08e22b5200bcac70a8e14e42a5839b080a0e940b44013802e004c5294017889e007c002836b03920d740e682b30249004e510801f000a0b6c227836b06ba0ac42278a6b003e03ac0f1826f07860a840e681cf006200ec2eb89c7039e073400987d300222082009c1cf039a005c00987ae8157178c46040a7821206c2044c2a11555007e00f81cf0392029c2cc80a8810303740b6406f81ae05b201bc38f00061c0a00fc5390a9610141ae806f133603ac1b581cf0392072c1b2836f039a29e46bd8a7314020fcc0cc80890f9a1ecc055822101022a3c1e8856507de050c4d3839508c604243858a211a1604ac14a81f103ea007c01b89c6815729cc1f981cb039e1efc0e4822d045e0d941b7822713c602ac1a6806307060e5420a40ab950e15ac0e581cf0f7e26ec2a3853906d607240df835d0afa15ec3f9859d062213bc2a48571153217cc22386210bca1e0a044c19907e614e40e481cb06ca0dbc1ae81cd0caa02244268499044e278c2b5805f11b215f42bd88e70b3a02ac4714499839e072c0e6849883330fcc0e781cb039a20943ee8199093308840408a8f07a215941f78395003a00cc4e34199839e1f740e5886b0a720d941b7835d044e278c2b5805f124615f42bd89290b3a249c055c31109de06642a487570be602aa111c0e104450f5e29c83650a820d741eb42f58392072c1b2835d01ca22bc17a444f92ae03aa222c5390a82134c17884d0844714e41b2854106ba037c06e83d681d70d941b78225044624bc07581cf06d60dbc0e6820b00610c3e0e781c9061e155a21ec3f3071d) (q (ReplayFast.packedGroup 6 0x1034272816e860f0c1c25d430983f207ec58942fd8bf616ea17bc6410656244416141c580820a020e1c3d9003907060fd84108183126c06087e304d1043e1bd81d280330dec00c410d86ee0742079c18501f50386226801c818f0fe41e5406d826a0492015c06d005229fc06d8029005629fa036c02908a629fa033c02914fe114c0148a7f00ce287c070802a80cf07140e08385072a019c063810e80cf00a453f84630ff100a60e28029143e03cc0e08a71021e17f437f830d072a01b2014c0d5000e03cc538842b0076070c518810d14ee013402889ff038e0fb401489c505ee110417e402980521a1c09a81250a420d143d2859d00ce262401941c3807603cc538866f1bb627fc53b83f3038d01ae0e181c100d50bf607989ff05fa00ec022803d008629dc4f08a3102d20f7c5468329153e158c0cd42fd94e2294407981c707da0fcc53b88f513c20024098895485ef271439880f314e20bdc0e3800907e627846a78a76838f071c0e080990dfa0e4a045c56701150bde1bd81c5038e09fc308874100450bd6026816685e7035468942dd88da1a64395410d808e070c0e084b5021a199216dc56705a70fcc04542cd850e09a215ac2df04d9058623483e1072622842da816084d7103c08a864d0ee1016e141826b00b609a20cfc5e308e20a941b940a58e0234840cf407d8a360ad426a807d00a2029427983ca857f0a943a142b58a361e92158c03d0162123413f42ab8a2e106400e429b95f6305c1cd8c1c85270dec13f425f8bfa1b6412f4285856210c2122c56303b20aac17b423f85a616920adc5cf01b209ac080831702b6140a11ac5e30ff606f20abc56709720a02046c08d03dd047e151873281fb055c08f80fc844b0b64106421d8a6e140400381eb00e60c6c0c740ab854602aa0e7c36306d20a4a0e6c3f30509072e2298794839311543ca41958fbe03f2046c08d004901960d1806505c105ce2bf89490b05003e00785ac82df12146cb413d85ba128409e41198232001a0b6cc3b1956085c5a440bf8b9e02fa0b5c4b3050105a649c89a5003e0fba0b3c3df006105961bb84ef0e91057e20d801c82a32f9c2348bea828f2fbc5e2827517f50516290847482872f245e88469179904ce290812508f5048e0348384822f0de4167410b993a09d4668410981b6114c01540eb899a36fc0b9867480e3001409a80fb00e20c7a072cd070c0e0452071c0d50e6d032e228802a81770d8416a8758814f124423a408b89660a3a044c4090cb2159465e408181f603f413784410d2100ae015843a80ff35641c9400f801e032a015c00f005501be00785c080d3003c0914065801e0b32031c00f0a450186007864680bf003c22b405d801e087202dc00f062500c60078144803f003c46a401d801e0dd200ac00f05f9004e39588f90e490046028850e801f072c0e7800f022e0054025801300fd003e00e801500220bcc0e581cd001e0014029841701fa10a422080030e4629cc4bd8064802f13ac034400f94e6004400e837703761b6c00a81c90396003c16f801713620bcc53587751531003e53982f3003e11ac008801d002a07240e5800f02d6128c0718088803f00540e481cb002e22bc5404017802e007c0088a73003a0ddc001871307a2016c251858714f1007e00a80e5150229cc00882f3003a0ddc0018703002a11ac00f835704c5007e00e801109fa016a00bc01714020044179801f13ce105c4f5846b006205f44f4403193ce0bcc235801d002213f4018401f802e005404085470a72073c0e481cb06ca0dbc031805301ca11dc539805d044e24e41f68061003e236c428805f0f9d01861c18395039e0734030801f00de1ed200fc01f05e501be0e581cd100e017c415406186ee007400882f30212000c381838c80bb29cc00e801105e614fc02e808b014e0182031c0810a8e14e42a58013080a14fc031808b0b360176179853f00ba04240e781cb09ed019620b8a8080bb073c0e6816500ca15ea018c01500a60ca402d4017802a013c0e481cb0062005c0b640318062007400882f3094629cc02e806f088a2a042358089832a29aa037c01500ba059c20a406182ca01842824063839614f4075806100be218a02ec3d7002900c61798015009e29cc4d083ed0062007c539801d002206c202dc0150392072c1b2835d0b0205ba00ec0bb002a07240e5806e802f035c00ac0150a720d942a0835d05f2005c00740159466151c040853908fa005400e805d00a20bcc0e581cf022e016c00881c914e6007c0d883ed015101764ad80e705e900760e581cf002a045c02d8547010214e423e801d02160174044806306f6105c55940638a8e020429c847d002a072c0e7811700b60074085805d01120bcc008833d0e46105c559846d00c610c45528441129d022617981930396073c08b801106ee11c40a881b1037e0e2c1f6829b127207240e787cf039a20641b2836f0266089c456405d85e600740c981cb039e005408b805b0a8e020429c847d0022072455e89f706ee054420b801f07161f3c02f805d11b622b40af89570111042e54c8547010214e423e8015000a256c179801d0396073c08b805b0022042c559837b08da018c19e8aa50e461acc4a7410b8a8e020429c847d002a0bcc00e81930396073c08b805b0022072423881b1048a11fc45a401d85e6) (ReplayFast.packedGroup 6 0x1da42608c23182e306c610846903de1e242ed83930456167c31888f2898306f468584c08af300d400344c18982104a29dc04116691476302800682c701141f981628167085c05943bb88d205f20c5c46b0a39058e2308177070e0e541e883ba827305dc23080d5000e03fc1c3841f074a14ec09c8163032a062c25d44d188d213422bac7850219056e0ad86a28ae30034167455b9a8e07622a5c045022d14861e88521070d128631581bc891f118404a823b87d20e1a013c1fb00160e6c1e18027088a1584247823b09410f2e1e585478d7607922a2cd0f0379150614a827c87eb0e541fa43bd83f20ef216dc04505b50dde0dd86c285970ddc165434d86ee0d32199c377066509161bb824485630ddc158423586ee08d224cc377093114fe1bb857c86230ddc18840bd86ee02f21dbc377076d060e1bb81828a7b0ddc370453986ee175a29bc3770bdd0e2e1bb838a86db0ddc1b6433d86ee0cf20bcc37702f108161bb82048a130ddc3fb427f86ee09fa13cc37704f109661bb825884a30ddc12841e586ee07920ecc37703b1074e1bb81d283a30ddc0e841bd86ee06f20ddc3770375000e1bb8002859f0ddc167430d8a120c32290c441058113de2358836831b0ddc0f286bb104e1c841e184f704de0a5413382df031a1822249c39502ed0e0606c8d1700da1a1c01a849302890a1e68b803584aa00d209dc16b0e2a086205bc461016e03d414380d9070204ec2b8403580da1a1c29080348a4b11a4378871b106d148e0fe827c86bf0ddc1af451f86ee079435d81f9001613dc45281e08a271c6c289451d8ce604320bdc37702f5145e13781c08a1f07d437d45058aca307a281c3af0f090b962158365073e110416f82e48a030a9c13e44fd83f609f227bc1f904f913c6230836484bf110412f86fe8207040c0f5406f826a1a1c0368133028a26242a1806e88af11a422b44ef87d21b72275c2911a7e05dc017810289070ddc102861907a216fa07fc1351a86035423083870d0203fc18d84ba885b0ddc0fc81e504fa1aec14a88a30785105e1ca8748882325743a4413d8e1204f218ac46907362574375410388c2040c1c3413d8be21bd43a4411986ee10b41ba410188da0a9c3be84110d861b046a58371082e1e0205bc0d901ea0b3414380b708c203fc0808315070e04f425d811886ab0c3c09a8978861f11a436286cf0e360e5468583550df5095618786fb04aa0b44105427d86ee120a132c0d10c0609920cec3770339032e065827c89a7110437444c1852a0b3223cc4c3097e0e14228c3a308f1018e1f584510896018c39d44bb8a0201cc0c741c58ace12cc0e2431986ee0c6225cc2a100fd1286322827504e618f203fc07f03e1126e5b683f3183112165b18bd707e62f6221bc4370329113622081a0802711b40028d0f1b1a342c1c983ed00250c8e1918502884b01a41c34415878e0fde1fb8414883310941f742e785ce09821fcc3f9083110fe028812087af01340b443cd889a0f5c00e83cd08ee001421f42d7863a15c41b082d712ed0c762e6831d0b910dee2428c94863b0c742a2437786f60ddc246c109194d12162bc8c1681c31244070447f849e1a0a23ec51f0e7511e61d0801c82bf070c226834502be0e0a23ac96b08e9070e1ed81c288ef145428e83c6818f0144063445b8b1615fa1f1c3e307420e0a22bc19b0dea059208bc565022d115608181ea88a7085c5a6444f9982158c66343d789820f5a222c1fd0abd0da6596836916e510ee06c8d12815b01442a68011080213cc1ce80ad036a135221cc4690cc110a60218b2a8837011c0228b2686f31c6c2ad868485ab0a543b4840e8597159c0f242658786056e16586ea81a307fc068409d86f201140dd4079808a0fcc01b4035826a0c3c01a8255013a082c1ad82d500f203ea03bc077054e251422440e58ace2d2a04ac28702b5024e234810d1a962642048c46b0229012e0258524811f0ddc04780e5022a251c2fe809304a1023e1bb808f0e060e4c04a809104c9023e3318131011e341a16ec19305b910661ff801c882f16d42ee441587fa0072204c649081106062b0855f0c8a179c2d0818088070a8c201440d83260afa204c46d054a0452202c8df1a160a4a201c6330ded0fee1bc856503c9040e07f810301ae14da1ebc4bd00390f2e13a83c285170e6c0fe862b0141016e06c805a82770a2c09d43c383fe0ef600581e0806f0ddc01b431180860c421cfc4f106c90e361bb839e8703116c3214157808e055a0e6c04503990ac600482b082d7159c0b5414986f605220a5c377029506ae1bc81aa86730ce40f542e386ee0b8a035c04700d5056e230815a82c703540b1430b800a0c2a079c0d701e503d614380f4855713cc155437d805229fa114c379045108e61bb823883430de40d040dd81ba049a142c37b05090dd610b869a86d3085c5c542fd8b4e09d417e86d2815302a4201836886e71004131436f883e05da0a1c14306de31d42358c8286df11b42388c7282a30a8c153815086d70dec1d8883a86d30fec00e43658c4a12740bb435d800a06521abc72f02190d1626483c686570f746d583ee82430f7449c8121063f0e1c1c1841b00d1021649783e91ae2088402b8387005a03e404243178736227c08643138c4a189c1f5430f826a00ca065c00501950c36320874682df))) (q (ReplayFast.packedGroup 6 0x32fc64c80e11989053e00f80a30cd205e465f40a3829e007c0d88b85008e0944316806b07621b0c35c81310e4612d42688bb7143207ec120841311be0d340ef8b9d052e0a7411b827304ba0b14332848b02aa119c05141b1829e007c02182ed0e26084c0d8801f0be60df465d8c97065e1dbc36d86c3008611a426884af006d084e021817905da1c0c65a8439199906c61f98079096a1a741ca83b907a208a4220837e82f306ec0bc414f829e329a0bcc6c302f1053e00f814f03622e1400f8301008e0b3a0d8c1b10426007c5c2814f8086053a0bcc1fb02f1084e1f4844d070d06c600f813f00aa001a0bcc1f1114a0d32070c1fb0efd00de151877f1a5e1d742ef81f705ed007e0708037003e30fa03bc0090719018e00480b1073607f402cc97d04f100de0508036802f085c00b8374806f016400f80e11835007e01b83df00c6007c01bc03700ee06c427482490426098c1f68c3902f2138c125c46b05420c9c12f8324849301dc61d4213806e01dc5fe41b185ba2ff203bc0a1006e06c40288d43049201dc60a8bbd04263072124c24b0361091e1ba846b0491058615181608457160c1ca8752836308ac0d8824705ba014c5a38b4f042619ac59842a992fa1be2123c037166a06c6115800d0552091c194805307ba06c401e836917120534150866b16c506c613183ed001a00dc0d8846908d6014c28e42a9845600dc12382dd055200f45c042dd80a611ba154c26307da00340d8846b0ade376a123c22b001a00dc5b6803d00061c8c3818037091a308a115c0770143014c6d4409580a6350a03bc037182d019e1cd8444806f0aa42158067006e01640288179054211ac1a5864d0cc6193c08a8d070a0e064411583bf12a100de00f8095006e0aa40338059027e028459b8c4700122bfc1238bc100ee1bd416e4247854611a40028135061e0d540408441063612ec1c340a1814205e66a18bc0806f0aa40338059048e0f7c47a85c707da128c5b9804302f200da123c2a900b2091c02c8c4702621242123c03f00862ca2033c05900ce30e2086c10d1a961c04234824685772cdc0048afe80cf092c00f8066812b01645b9406780b230fc02c8c3900b22dcc154844700b22cdc0338009012a2bfc6228c47188211a415d840f0ede1dc438086490cc61d2422481f1072a143c5e042bb852a0a9c1c08bc080cf016462080670be602546228c4702621c0c1d8876f08d213443a485e3095e129c1cc839706610aa602c8c3a818f0a9c238807e80c723d406383ff0849016603183df11ea171c261831e806f00dc391839500b105b60c8812a80c7018c154816d169a1324008416d8552018c0b682bb00a22d1c5a781fb07aa2d521cfc51f15d50aa6031839f007e003415480e108f111f6151849888f301440908cc108a60db21cfc06305760e7c0b643a9852e009a1cfc00d007e0ec435c8051107210fc6a1839f03f626ac64e814b17bd0e7e64d814b069d0aee1258062850f0d4c2a7424b80a235a2109c46b04960d4a062c7011a961232050c46b03260ea2031c0a100c6111c5c08b2d171200340fd81bb069a1ae413a89ab171a13c45c54063814205b41098287001a111c098870308f2132415d806308960312154c0e1197d084e0b680a104262d1c5a781fb16aa1dfc3318490842700341db86c30552104c35c81fb03c20af40ef821311be08bc11689ab088e04c403385f3074e124454d82cf0ad21762154c447001a04c42488ccc814302842238b2d17120aa40708b86855307ec00683b104821ae400289ab02d22e2a076c4c30829028605080ed050f03845a640ed8142111c5a781fb02da03b40058aeb012a2d4c5aa80d9169e11a420882a9072a0a1c59840ed826212445aa40a182da03b4050415f852a145a070c4c91add028600683b70d861ae4223800d01c202840af8cbf198209a60fd89aa82bf032c0af40a1873e0fbc65f839503f60282076c447001a04c4391870307621b0c35c848d01c3003466681fb082626ac1a6829519a609bc0b4800504d1018e1ec84f907ba1324070800500c5038626480ed12b611f407044fb801a2baa260c00d165912463918703091b1d2437a86c4871711c41c54479969a32646628b87197e0a8c0fd80bc814304c413f874f014109b616f826c888f00fc0218b2c86bf09d41af4345892a2d920b6c2f502da0b860068b48834701440088039098601a423c416d83460bd40b682e10689068e09082f5091a014400282e1029f053c0d18c94868b0db465442e1807e2d220a7c14f195209060fd83b1069a1b0c13781f1052a09a20d1c3b10d8632a40fd877f195d007e4c283df11ea007c2e340c589920d1420a85950189057e12084c903460b84248815f073e18dc39d424189920b84073824109f60d142ca860c873f13240d182e109220f7423b815e87170a9c1c5426d83f61504136429b85363012172c4690de20a8c289807e8537042460c829b183a2ff41cf8c1503f6306c22385051846100c1728c20888f06f43788c22873f307460c810905362ff40fd8c27185e0a8c2018c2d0efe09f436085650db230ac69782df073d0a6e14d8c04872711a42238364853703640848c1917fa30740fd83931846305c60d8469098230841648411177a0e54143829a89831414060c62506ca03042e5439383f606f46878d0b0c56) (q (ReplayFast.packedGroup 6 0x31e5c28b8903f6097a060c3b50766267a03dcb8300f3037c025801f00660a6c03c807a815f042465f407b80f6031c0be84630eee331203dc1cb196501e606f804b003e00cc14d807b015e030402283f300f20e545f18ccd0af20e3458c40c1803e00cc14d804b01be32ec057c469018e03041db80ae81830a8c2f986c30db61dbc3bf8d070eba34bc2ef81f7045e09cc32082eb00560302063c045013a1b0c36d80c681bf053c0258033008a027436186db195e031e2f982a308fa1dfc6978d0704e607dc0fd822f05d600ac54480c18dce0b0a057c2a3196a2d2c0fd81c1080609bc65c809988c223ea047ccad06ca32aa03dc2a10069012e00f8033053601ec0258171001a2d1a025c07b001a007c019829b01320bc46df8b2d0962012c372808e8133007c019829b1b7e0a5403d809903f607c43618701001a02bc0758171169a2d2421c8b54815f05c45a54099803e00cc14d807b001a05c45a7408f898e1aba03dc08f01322e040478099003e01ec64b4099803e00cc14d867504de026418080ae8133007c019829b0cea09bc6df8295038232d42a58cc8811f02645c08099003e00cc14d808f03963262047c08f0132326c0fd8ca10182327c0808bd5192a104418a83950af22c2a060c365192a11041f982328133023c00f8033053636fc14a867504de070404c8b88815f2e240fd854703c1026600f8033053619d46df829504de03ac0e08cbf003e00cc14d8dbf052a19d413781c101320eec66640998066007c14d8dbf052a19d413781c11951023e00f8c97003e00cc14d8dbf052a19d413781c1196901ee0228117193901ae2a28438806b11ac0474033806a036c01a801f01c201ac06080df00662e1c0b78bb70c3a05541a9403381be002c060804707e604c40a5854f0542064c1a980c70d861c0403d8649087a026420e8395015e04b40198b2482970fcc27080c71a0504c625a81b102de19da06fc0c1008e037c0a58bb1035611a45db40df808e06ec36180c1030601e41ca83f3008e04c438984b503420ee422083d106fd03060a985a3018207ec06f8249042505563618d4b0a21054e1f9815309be064c11480d919d5054e1f984b50362267c311406b80d62e84035801f006a038402384b502a62e8c0aa80d5068a2e9a109c0d91739054e06c8b92818303645cc406b80d6007c01a80e10426054c2a78cf506a6125433180c119f1054e0058047096a098c37182a103260d4c24a86c30d8219243258d4b0db210740a984331a0a09c42674263896a0d3c0c982bf19f5084e01a874b006a084c0fd871103260b1c3664213803e00d4070833b032633ec236872b1aa61992035c06b1705052e0fd85090bed037e5b180df170101ae00f803501c20274361806b0296060e1438cbe82970274361814b03f60d4c3bf867682970d3c0a48cfa80d7329c01a801f01c2011c12c86a1013a1d3436185f3096a01ac26d85490622060c1818cfb03f6237c209822f045a0a6417486e7028b149c24540e184d603840a58ba9175618d40fd80d516ce0a84235814482970b240a58cfd01aa2fcc67f82a10425052e164814b0542064c23581150bfa1b042098cb4829714b40fd861b034a1dfc6ac848c81c309ac13180e102962ea2070c0d501c1098e1358b85192e037c131426b859a2e7c67786ef0326041413586c3081233ca166c63505931b442aa856d03f6064c36a82c7875a1df20a5c14b01aa2d9a162c4630cc903462f180d0851f11c41644035821200d20e7c1cf192d0a06650877d17a90386021827f1a1603841c583531a0103865fa80e117ed09ae5f8835319e1098e5ec838b197508fe5ec823d197108a623882a7128d082e23882a704d5073e0bc8cb4827f082c24b40a386c6073c3ac4035806a2e1c01a80a3001604fc577416f88d20694332413f847e00d4051801f027e08a20a2c495058e124c5d6413f800204fc5c284b514060df45c481fb04be05bc147827d092a0a540a2848484bf0b945c7415589e211845d28155070d08fe01a80a3001a000400f823f045109262888d770ef908fe5c2823f096a092412ec521050105be140828f037a0b0420383f11a1e13940b7839108ca365a124c301165a2e345c4892f03f60e542088b8e847f2e0407ac0f5059a08fc0bb4229806a2e0a063c193090d0306230836507f633da05bccc3092a2f6a01ac0b70146002c58880b7198a02dc060801f196604fc1f9801f197e07ec0638bdb000e051401a8295072a07c46ac843c8183329c05bc0a3018202dc25a81b107e6267c005813f17c62c6400f8007028a0a5401a8395087a1c0c33184131999084e1a98607089102de0608213016d0516003868700da015418581448427028c00f837d197629ec23481a5086a10c425784a7196a07ec1a4840309e902de00f8cbb0146030409f80b683b70e5420840b788d2002c00f8c97161e32d405b81fb1972104416483950af22f620d8c3f312a10696391864f0e36342c3bf81db0eb905561e881a48183053c06080a3096a002c64a8caf195207ec2018b0d195a04fc65780ff081a2f5a060c14f195e028c005800d096a03046548b0d195607ec2b2827d052a0a9c1c08bd6818332a46578b49018207ec1f4892f195a0e1c1ca84410ec610cc6a5874c829f007c65240a5814a0742051c14f003e028c334827f1a16) (ReplayFast.packedGroup 6 0x115c628423f809a0482105c05107f20f3a09cc66f027106de004822e82df0f7410d4165872a0592032cc3b00ca30f2070c1fd06290196618806501c205ba0bac03f09a103862b180e1187e310c1ee85c5188d039e2b18c4281c3007c624856318860f7417a854d01c231045b98b3700c62bfa070c3dd07c603841c34065987630f461880e700c9032e0658bc081cf007c62480e709d2024c62340e7821a311a065c1d11a9611ac1218018811b0e6c0fe8009011a0e3a032cc39188230c40328c3f01ce08fc57f80cb107231140db883916e62ff46238193178236cc09a8d6f02ea038a0c9c193041508fe0fe839b0196311411a8c4680cb019461f423787a20812069c0d3035908ce01f8009059d08c637587010a7d08be1cd81be8453156c144409d801a02720fbc047016907c62208918839f159c58d41cb808e0ec20e4c53717b502f605e875b0931071e2b28c9c8383193c38241bb82a60a8c662413f8aca3302051c0a3027e02ec24b41b180822ce2072c0e516ad06960fe831881fb03f465a4117822e30f20cec20703cd061600483b6830700f459a4175897a10da0b8c03d167105be00f8c4880cb132c029806482bf2f0c0098bca82ab0a8c0a9c27d0eb606720a7cb2100122d720a5cb0900122d120a4c5090eb614e2088c1e9022207aa064c1e9019207aa0a2c013187104be2b38cda823b15942b38c58822f159c6244115808201145964113825e0ae2082c56718d903f62b38cce81eb159c65140e188960f32031c03d00c5001600280fc81770b6405d40df87b20e1a06dc0d901e9031e023853a813313ac4c0408f8082106a036c0d500d9004e0eb8012809f007c61e403787d224bc1c383950882027a019c4b508d60a9c124866506f20cd2014cc3f002700dc014800d002600cc2058178806f0424014800d009e004c019810103f6153c24a8cc302ee329c1ca894b198900a608480370066007c047802902e2013a014c04f0066021c00f802b005202640e74029805200ac047804f0066021c03c8041018d026602380c6811f00a4009854e805307ec0278033003e041428483530d821b6404780990052037c266811d047d00a60148099809e0d4c36186490542070413781fb0a1200ec24a8013003e011c020829b01321ddc2318115032222bc0c281c916a5026666180991699023e009801f09ce013c0fd8509002611ca027c08f01b6013c06c808f8212013c08480330026045c009801f1966057c65f404f80263262025c2f3168d00de0098cbe8053004c00f8cb28027013c01480e10542023c235801303f6012a009c04f0052023c01b8033003e05540098ccc811f00dc00f81550052038402782a1096a044c66681fb092a0d4c13e86c30aca023a089c46d0292069421a40e1806e13640708029009e00dc01980130c5d0386014804f006e007c070815503f61b34236877d1aee1992070c6df006d00a602780370066021c0708113028a14ac02380290cee05bc06341458dc600da047cd4b086611040474113869e00da070c4db006d02d625a825c809f013c01b801f01c2002c0ba852f054212541a986c30d8219246a586d91a0a09c40a7846b12f610d408984dd016903860278037003e05d40fd852f054212541a981c119721af4137846102ee17342fa83f4809f054c01b404b86a6012c13e40378066013c0068037028a038400f8d13105a0a6c0b78b5481c30384027c037028a060c027814b0066021c00f8029018e0104023829b0cde01e2027c183028a00dc027814b1a862f72027c183028a00cc00f803b009e0a6c25a81f6830705d401b8033003e05c60fd80070076013c284834d17b209d409c8cb8828b00cc0a2800d1a262d220a2c029195200dc01980870e62031e0fd834d037609c413986b90d861d340ef88df03e208dc14e823106ce0512025c4b90a061b0a01bc03302e200340638171001a012c01980f5038e344c019817916a60a3c01b4171809600cc00f81711936325c0fd81830082031a0c1c10503761b0c1404171809600cc0c1815f02e205e66898b4e82e3057c6548033003e05c402084ed04a105c66dc829a81bf037c14d415f803e05e4023815e809706c402581710066007c5ea8d13168e003402081cf096a13446504171806605c40fd81cb001a002c03c8d1301ea2bac5a98579072a104401b41718066007c0b8421388d215d20b8cbdd1a2605c45a7800d008207de2688ccc8097007c64b81750066007c5ec804b039e003401f8240839f19bc14d41cb803e057c023824082bf0a6c33a815f1b7d06c60d8800d0066071e063843b169106c664a8ca9000e00ec0bc41ab8d2e0a6a0c1c01f000e00ec0e74175803e32d20b8c4a3096a0a6c17881748027004c38d851082ab035c14d4153803e15720a5c53d068104c66a586c4822f0034080cd13169903ae01f8b4a81c3003400f804b0065037e01f804a818f344c5a340799a262cc2025cd13169500de6898b548067007c019829b01ae007c019829b02e200dc2608078806f007c019829b00f200dc0b8800d03962d3201bc04b00f2031c00f8033053605c400680010be62d2c01b8b54818f01e400f8033053605c4170403787e611a421c899f038e1bfc38184ab0db20dc4331803680f700345a540798096007c019829b00f201ec06381cb170d031e0638731059d)))) (q (q (ReplayFast.packedGroup 6 0x4dc6a1866f007609c4089413b84e2328a09bc0bd04e204b60528b908237333c08d8b88824b02945c0411d99622d246538ca50223010413840fb8172008c1ee832b07de0e1c1908419082a0e9400e80258a360092043c0d50b0a0a0c0f5811d010e044415681370e7e03ec0ac8124823b0a0c1048d4300e2017415782ef0e7902fe0f580d51a8619bc03880868173118469f81771302086c148817f017202fa08bc05b195632746608115827a334a065c009037d031e07580c7183103265ec8501197502f608a82ab1709013600480bc804300640078021022e00644168c3f17fa07dc61e4021887e310a007c00f004202ec02680cb017620e406b80511a86032408e85630a6e07240968be0823b03242b1805b00a2350c07381028193016c0648ca281cf2f541358c94810f021c0f440cb970e15ac0dc80bb009a016c5c88b8d019606f40ec8d0b0db22e0436584a901422d82065c0bb009a016c5c88b81095202545b640bb8132022a043c0bb022101362b58089010e016c0268102810f01342b5808900b6021c073882d019604740968be1031632b2096c53709522ef208ecbd503163252065cbd90a6e325a046c0c3168d021e2b580ca809b02342b5808900b604740438d430076013208ecb911a8619bc2b580890076044e65e80b51849021e6a1866f010d040e0e48c9881cf2e0429b8b6281970224651853717c902365c3866f05e6331c60d8b4d19660f4c0ab40878076021c1388c19095232e2043c03b02760a12026c2711709008600c802100a2350c61f801900a215ac07380cb1875008661e8c490ad604740108bfd0eaa09cc61f4021803219bc61f81d91a8e30ec27b8bc0801f021c00c856b001e008404c804d011a158c06482b8811b02640de81e503b2343c6a3808d0a6e03240e08cc519ae2f8c25480951845032666d8cb1027a331a046cc991942123464a404d8ad602240b68183020500860438019001e022c0648021011a01344c280e91a9e0f2422c83a4804315ac2b182b9004232c2046c1bd03ca074468786111a160694079812d011a04f41458b10811b2c640468b5481e732646508b0b193e038464a40c9810e0064045856b011205bc0b6400f8ad6036414180f303d2003c6d98207050607ac06c80c908fe089c07d873d06b204d4089400f850607a40fa80d9001e15ac044816d014a05846538cad0966058a045cd3f1302022c127822482df01142b58087003203cc0de81e51a1606640d2816f04e2331408f8b1082df05bc64c41a5999a070464d419999b6328c667811f163503ce06c828303d607a4088824f05a20b641ad8361044e099c07982f8832306141c1838708be11420c2c3db07b211440914183808a02941388ca682071594081416f993e12cc01580450aca021c00c8b0b14da326c0d28523045a074c0b582450bf615cc13b848282db15ac0448cbb197a32946598cb908d204f41ab8c97072a0a0c1c1823703d5058e13e8245052a0ba20b0c56519b6331c0358cb0825b2c340c28b488237011416940218112113c58d82f516ae00f408d8009017a343c12881491a8e0bdc01086ec8207029465840c380820662021c043058d026e2a181ac812f0124061409183623182021c0430305022e1488102809f035434040258a2a038a00ccb73003230ea011c3e508be0e1a00cc109187e30c400c802301160fcc0b183a705ca0e4c6234023809e30f4011816f0031008e0738457188d006600c8109049230c400c801f004601946228c39188e11a421c8c410dfe178c6a383710bba19940d540238032013c1f98c4502c2311a00cc109187e0c44618802300323112011c3df07ae23d42e380e707da128c0e8833705810066185802300320f7419583e3070e1b74231846b1782117c03480e30a36105200cc0e703a207943248663003231246218bc11a8612a427440238aee0aec16180e706d50086231829504f219c412c8679016200841c48025004607b4096816d012d008614a803d001209e433880b101360ac40f681910e1a008200cc01905420eac0484311987a022e1f9804501163122185c30b074e0192185c1090616315462882db18b50c2e084830b187d0c3e1cd80aa8617045c0358c3c86070d040608549075e154a0ffc1ff161d0c0634a8bd8825f04bc65d41ff997632d40ff8cb885ef2f942b18bde839f073c58742eb8d5632c46578ca5195232b4022816b0cce08d2174c2df04cd03b6076845085cb0b9461e411d823a314c2b18c4e81cf039c62442e58aca310a170c563062d0a1e195828685bb0fcc29442cf969a2d545ab809316690b365a8856316ad04fe09f8cb28593029464b41c7838e325a163c44716d90a1e1ee838708820a1a161c0030e461c0c1f783dd072a0e1c22084330946245c1e342bf88a633020b4c05302d10ae6651856319390aae01e8b4a820f0fcc0834289893e0e92143c43308be128c20a428580a2325a135c46b03a2066c380826a850300340dfc469050a1bd40df420b8986082a13fc3e9043509ce023825c84e312cc12e426b88821b1c1c240eb808e03aa0ffc39b03fe104207ac0f5192d098e235871684bf01742c1424d89aa014429a83ff049906a619e81a881a7034c1ce4249805230d204dc03d0135090e01f81b6835b108c15581ac846f084411b409b801202c404d827e8483) (q (ReplayFast.packedGroup 6 0x135c3a68be30e021d22005cccf17122d3c0058c1c802f00042478021002e197432f80fd025e07ec35283010d5603840e7838103b6095200bc001091e008400b8cc7197e32cc6618cc503f60b2c11a8663072a1df41c18bdb07a2055c0d6866f1835005e000848f0042005c015803503f6074c0f281d10d6a17d4331804b00ea1a3c108806b07a207140648cbb194a19bc0498c1880eb2d4c5aa8b49051e0b3c3378b30809732f45ab8183001a19bc0e58c24806b333c5a78111196900ae0008021091e005c05e802b03f6074c35a85f5006a012c347821100d60f440b580c9197232ec652876303fe0e5412a838080d708ac1c1404b96962d54596806b05d500d60fd8cbd172204b4175402b996a33345c4806b1951005e497823b07d20e5422083210b3e005c0fd84a10abd005e66782291969003e00682c2801700340d440018002075c007811680030084000800b198232ac66481fb002e327417a8b51001a00ac58a802717be11ac1a985090cc600ec1a5402b83f60e6c1a48cd2804f02cc04640178042002c66481fb1956330466a8a910056000406c898316a2003441c8b8b007a005c5ef84050aa207cc01a836d069a0cb411684ad094a0e5c1cc8299060d005e06c8839171602546698c1f08d2088a005c01700420004013804b00ea158c15c82cd199e003410b81fb029a1a3c15086b905ee0edc06a800a80eb00ac0e981e50d6a198c32780750112028c05980ff04d60d4c65f40ff97ba09a459840b3812a03fa051c089011a028c1a9823d1995028e5ee8be1166207ec059408d81aa20e404a81350145022664d8269168d01d60f2866303a617d435a86710612069418c827d13560cb45a38aeb0efe0ea2025c2f50001009e6588ca7192a32a42b1810f03f6079435a866313560d4c5a4807517ad005e010804b002e113c65f8b4d057e074c0fd87f0802f03640008021004e012c00b88390112158c08781e504d61ad4046800d135607ec5ee8b89012a0bb460e408d966202541674089999e2d5c0fd800d042e26ac0a686b7052a342c1c081828097260c00040279962329c6548563021e07ec35a89ab05ea2d2200bc01700a2350c0138563021e09ac35a8af706ea2cc2013cb1b16ae091c5f2401781b6036400b8563004e085c08c8b17040a0f4458c81650705009e2b1839e802f2c6c5c88b57002e0dd41e886b70706343c20b8cda801720e40dc400180560224010800b03a607940ec86710d6a17d43318d470002332464e8cd5198232dc65581fb06a6149420981ef106e2f7c14a829d052e118c013868716290006044800b03a234840f2866303a61ad40108001198e329c65f8cb3193207ec1a989ab17b62d341798b870dca041c60d40018112002c0ec8d4703ca198c0e986b50042012c2d7817704360e541e8807903f626ac0468101000232945a5826b17b21b9407f400183f607646a381d30bea1ad4015816b000200ec0ef81e11a8613f410c8837042a0af4073829d090205440c0408d811201e40fd8177072a074c2fa85610bc2118408583e7063901e66548cb5023609ac09c8bdc809702240ec8d4703ca198c0e986b5011a01e40fd89ab0202012c64b8cb916960d4c1998bd90dca3062025c1d30d6a07ec4d581d91a8e0794327866309660584209818b034e0a540258525106e118c3438be280972f540258b8082c33254656827b195d040665e8ca316ae0d4c2098be5052a1b9434382c5184901e66678c9b1996058c199850a8017022401080d901b60794331800b199233546608cb719563344259818b08262f7c14a818d07022c52005c08903a61ad406c8021001632fc0fd89ab020206b2005c08901b6079433181d30d6a0364010816303f626ac0058cbd19722d2c209829500f212dc60c86e5019101e615a82448017008404480db03a61ad406c800b02c607ec4d581d91a8e07943318161096605e40c58413034e0a540cc8d131b7201e459a85ed0d0d06661c08b6282f332b4136824482c303645ab8d1302c22e420b1cca9196a333c25980c3034e05e45c4400b8112074c35a80db01b206640058163085a2c3a0b1c0d901b6058c0e986b5061226ac25981ab0316069c0f682f300f107b62168aee82c710b458d400b8612074c35a8cb5199e332c0058b12811b02240e986b503f209ac0f6808d044a089c5ec82f302c5089e259827104e600ec020852b1a8601e2112ccd916362f940ac835e811b325c65180e709660bcc04641ed83a61ad41078225161e07b465c422588ae02945c7420f85922e020fcccad161a32540f6c275077907a648189871979058e5878cb702322d2a005c00b0966058a0d6cca7196602945c341ab83a61ad46588cad161a12cc0fc800b02c70d440b1410b8612074c0d286b50bea042c230817704360dbc1ca83eb0ac213fc2f085d104de07841e184fa821706ac00689ab021607820d5caeb168e0f2c5a941a59626332408c8b4e83330c244d58b4f16962bac5ab8b53078612cc137816283072f943be8cda82ff2f5c6568ca9194e1a94657411389ae2f545f2820f177903ee6588bd7194e2e0c64a858f182d021e04380fb02261aac07a865f02df04f409741138b0a03ec043811d022632cc64b816d827a32ea089c11d0226331c64c80a503b22e1c36c866f017e306c13782e682b300ec6a14113823a) (ReplayFast.packedGroup 6 0x16c0058c99000202ec02d800b000a005c028803107b6007c0c28066803f14cc105401780b6002c00281c7002e09ac0e880c517dd005e0e3866f03a200740fb8c14801700040138029000a002c17980010026009c00b80370ea213ba00bc001003e004c172882d17fa005c0254027800a002c024816700160014024805505e620b402380270391015611d83e9044235c407c8082804f04f4023802703ee308a005c001001611840bb821b0176107c00f83130939002e002882d0002004c0058029188a311c1518469018a1dbc2078c40809702d412040278a6e2fda005c005001601446a18001004e306c5a68bdb007e052400480631621009e002800b00a2350c000813d18462d545f1803f029200240318b188017002c011825b000a009c6628cc30546075410f818f0096178c1878b1104121564015847b056e35b45ed402b817e013c13784410b7a3412013c0270016008c2b580c7000a04f46118b5519ae12d402580591632015414a82a100562f8a02ac2091846096c0ea821f00ba063c02a847b056e2f8c23589a30282098a02ac0d5026a06cc4d480808017011c0058026805701b434381b508e9002e0dd813d18462d5403d8cd2800b002c07480048043159422b40058002004c00c80bb000a016c5c0800b0142000400980190176001402d802b07e6326c64c8ca1193e019c09284690bc6071c1f083e3054e00845ea402b8002004c00c80bb000a0222010c135005607d41038411019e0f02002c00100260064002802080571a240f34005801600ac0b480d70002004c00c805b0096009c1f98079041200146628cc30546178c24483e117b6118c09a81270d0e06bc15940058016035c0008013003204f4002824b17c5001600580d70002004c00c8d43026a015414a868700da04cc053800480ab04d410481d500ba1a240d781f501ba118c03f402b8002004c00c802b00c601e2015c0470055002e00080130032002c02d8057010a015403b81d100ea2e5c0628b9c80ef0bd40e3407585ea01da02ac00b0002004c00c80570042021402a82f5008d01560528153004e0a8c02a819080af0004009801900b6015c03a4077992e326460a82dd1941015e00080130032002c01082f5004e0294023803587d2088402b8d7f0b06095c106400b8002002c009801900c600d400080130032016c03ac08b00cd00d6000800b0026006401a80638322130c2998531013218dc20a83dd0e75015629b815317c619dc14a8135026604a2025cccd027a02ba01ac00100260064046802080170004009801900b600d4005809900aa326c64f8c1519422e046a1819317a9002e0008013003200d4025808f00b6022c03a800b172e2e6c57880e11739002e0318b1f16b607f4004839b0015018e031843908d21bfc6a3866515fa0384614406396be018c591407599d233b40a781be80cf03cc64d404b8002004c00c805b1832338c5ca80870132339467380550326350c5f440358002004c00c8035009600841f980010026006404c80551a86019c65f8cc5198612245ed4067827a308c0ee8be2809700040098027003100d601a8001002600640458075011e1594046804b00ce2bcc5da8bb1061e2eca033c13d15ea2cbc5db8bb900b307f40db800905c60e6c03b850d08ca068402c874d0886065c033408d8002004c00c807980f204f465f8b1100c62d3203ccb1916aa018c66640758002004c00c807900ea2ea201ac08d0002004c00c803500b60492046c0010026006401a808980b6325a043cce3163a2d640318b9480f712d406140358002004c01a801880f332d45a58063161d01d609e8bae80d7338458e8b590196339a025cb71027a2dba023c0270aca045409f4035804200ae052802782da32ca010cb87027a2e3a00ec0c519cd005e0238c3c80030424000400b81620aa421e40018002008c00580b9010e005c01083dd065610fc0b483ef070e0ce419082fb08320e9400e84150412146428d805d056e16341a340218002002c00b80870042197c08140218002002c00b80870b0a0084013816f0d55009e010853717b22cc40888be4804303d401a401780b6002e00080230042002c00b83dd065610fc11f816907de0e1c10d8321072a110420c83a5082a009c25180fb005632fc05b8c988057044c19a809f028d005e00580210002005c13f804b0cbe00aa025c21b07a205dc1ca827f009601ac07e812f03f60d24355406b84fe086c1e8804b02ee0e540e881e500f21c04331835300d604e45eb874917c501ae05e806b17062d2404e8ca48097325c65181c5168d005e00b800b004232fc64c8cc303f6100c66240178016008400b804b0cba03f407a80e504ea07ec24a800d069a0564180404b80420474135804b00d603ac063852b1b7101ae11c800d169609c45ab404b817a04dc03d8238806b325c5a380410275005e000800b004224bc11d8017072a110407480350d5600dc0974035806a012c0ec81d11a8e1c040f4849b071d012e656837b02f500d61078c9480572d34659800d008208e46534017925e08ec1f4827f08b20c842d483a51a2603bc04b400b80420004011848f002e0f74195843f047e05a41f7838706420e54220859f08320e9400e8477082a002c662851b197e330c5c38c1b194e038c0c98bda801711dc20a851b01c6002c0fd817f0abe))) (q (q (ReplayFast.packedGroup 6 0x1d9416a8380802f008c17a83dd006a0fbc19583a5082a0fdc20c8d4102e600a2007cc7f05ea04845a1803b001d00260048c6a802b13c40014013801a2ce2004c04b18be002400981b10ae22ce2009c04b18be0024060800b85022ce2004c92f07d20e541c38441013e31aa001c04b001231dc0018c71043211042b380448007012c004800518660bd459d83dd0a9a010c00680030e460a1a004c04b00160f742a6800500320054234802304360e0c1c3832b00260e542288441082a11dc251851b085e038c38d8d0f0011005617a8b4316fa003401e82c280173184025800b1926159c16d80588017012c6308005002a002c61b401588d2002c01b8b45001a01040be830316fe2f4c3378653020a0972005c56708ad001e2348b0301a21bac63e86ff0e4e0992002c02118c2002c02980270072048c00580530242001c013803900620f6c0e1896d0056012c00282f518be0e5400b84a300220f3c1f6801b08d224b400a86ff1a1e0dc40de801f190e323464886010bb5007e17a856302962dfc01e8292803732245838c8f05c2324a00bcc6b000e012c005802700a600e4090803107b6070c4b6802b18be0e5419a849f08ea001417a84690426007c5828c87191a2f3c18a85e3002e20cc066801b0fe9007e2b18c6c802b2cfc5748b4504622d02005c005000e00541ee83ef0656004c00584150d5a0e9200ac00505ea001c62f804b002a304457c8c0b181a304c2348230802b005400f8b091926322c0a58b4508d200fc117401f8092158c5838233168500565828c8f190e2d042348242800b001c62f804b000a0e141c3801d07460f441ed83dd05ae009c00a8211005a31b400f8c6a805b303c60682051825009e1fe8053098a0f3a00ac005070a079c016802f033a001c025838707ba0f6c1d1801d07fa0e5406f82f518be00541ae83ce803f0124633401587fa128c28c851b0a2a0f1419a82ff015216440958bcf17762f440248bd2800b02ec002400982860e42002c007000a0f7421f83e306420ce40b4858d0b12162c10f83c700b608240c880610a360bec01380e3056e0d1a002c007009611040c8805b002a07ac0028143033631ac63482f700120ae200ac20900b60ff422082f5000e012c137828d01ee03c441c801f03ce067412980150c7616742c8834300da050c0cd8c6b05ee19f415c401f83c6109a004c59318c9001e00480630096317c0108c7f08d231ec004805b017631bc63e80070e361da42078295054a17ac0378bca800f016c637820908d21b1421a844109460e141c383950742067c2f58bcb000e013c039821d02ba061c0c483eb003e1852004c5f318be0084025800918fe31ec52e8b0308d21bac37c86ff0bf61b646a383710d8a10d42208385070e107c144805b18de02ec22a8c7d04de0c54210840f0bb609841018201060a0a7c186400980120bd459c400998be012c0268b7500220dcc6358b01094630140048174809b00f463580cb160100d61ee83ef065603b425f862908b60f1a010cc5f18d6012c026802118ca01546028035105a2dd201ac46908721bfc1b8803480ab012c234804d00423194332871b0ed200d605d8c69081e0a541528bc70c3e01ba010c04b18be00d402a805d00ae0084582405d991e1594052805984d607dc5be8bd10cde304202bc39b08d217143a483d10dfe351c3328057004230344168b7a80af07346334055991200846434035806a06c462f804b160200d402a8009167101560df8c6a809b016c62e404b8002318a024c5630125011e0848c62808b08ec13880411675010e59d803d16ed00ce0198b6b007a2cca019c03f085100ae02f831c803f18e400f40298c161672013c0150b56097a00bc0170022153405684f300fa093200fc01500ba067200ec387070a0e8c0e1401788021534008809b01a5004e1ee832b07de0e1c1d284190641002e1f2845d070d00166a1805300e10006084800b000a00040098c3a8017002c02d80051929002e00e8005002e012417a80550015005e00e8001003e068c00e801f0176016c0028017004632bc15182090ab2329c6568ca90bc6009c23d82b717ae11b44a94027905a02fc015828d031d007e00e8005003e10fc6578ca9169232945868041023e00241bb401f803a000405d8005002e014401883db07b2007c0348385072a32bc6568ca901562c3200ec01d005202ec0028caf194e0a8c1048cad195207040ea877100ba103c231846d17ae1a1c19f80e2803b00a40028035003a009a014c001002e018c00b82f5000a32bc1518b8316922c3401e804c803b05a400e4027995e32945c18b0d054601140ea8221009a2d2200eccaf17062c345a480430546013200bc005003a005a005c01d0a6e002a00eccab0aca329200bc00502aa32ba005cca7194a07dc60b866f17ad00160008013002e002c0328005003a036406d8029188a311c2348c4101c22bfc6dc8bfd006603145e0876f0cf60e0200ec0170016051400040178016001402d801700920bcc02a807701ce326200bc05b001632640028017087e016c005801d011220b464d8ca117aa00cc60a401d800a005c21f80230176016c005866f018e007405f826f051a063c64f8c9b1942019c60a804f096a07c200ec0050cde035421f80230176016c6738ce5003a01ac3b38135017e338c2698194802f) (ReplayFast.packedGroup 3 0x11a417a8b791656003410b81bf02b600ec0198aed0072009c034801c8007000c633400798be3184001804b00ba000c003856518cd001e22b804a800b00146184003800a30c462f8003000a012c00480150046003c234801718f631f400385e307c600641f48013167a006c251801f070a01a426385570535007e251839508a20cd4012815e8037006c1c2839508a218dc30686150c2e0b7c00f82fd18dd007e1788091064607cc027815e8037110403486370c1a185c2dc81310ecd00660258c5f0006002400a800f000a005c63d800707c631f42f18469070e0e0c2208069072a135c0af80250e1e185c2f485b918de)) (q (ReplayFast.packedGroup 1 0x462f80070096000c0028c6b08d200442518051021a10d42b1871b18ca31b468781a30dd62c02002cc6b0006001c002804b05ea00240b8800a8013) (ReplayFast.packedGroup 0 0x80470856))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24332 : (runProg 6 (evenMask 217) (s24332,get4 s24332 0) p24332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h57 h67 h74 h85 h98 h115 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s24332 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4909,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1008,(R (R Z6122 u21 21) u85 85),Z1008,Z1008⟩,⟨(R u119 Z2019 119),Z7404,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3119⟩,⟨⟨(R Z295 u66 66),Z5141,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u74 Z1339 74),(R (R Z6466 u21 21) u85 85),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2243 48),(R Z7611 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3394⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5381,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1521 32),(R (R (R Z6806 u21 21) u83 83) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2389 112),(R (R Z7806 u116 116) u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3649⟩,⟨⟨Z695,Z5785,Z695,Z695⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z7107 u21 21) u85 85),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,(R (R Z2782 u114 114) u117 117),Z3868⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4940,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1140,(R (R Z6246 u21 21) u85 85),Z1140,Z1140⟩,⟨(R u112 Z2070 112),(R (R Z7431 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3182⟩,⟨⟨Z335,Z5189,Z335,Z335⟩,⟨Z1374,(R (R Z6490 u21 21) u85 85),Z1374,Z1374⟩,⟨(R u112 Z2287 112),(R (R (R Z7641 u21 21) u85 85) u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3445⟩,⟨⟨Z548,Z5543,Z548,Z548⟩,⟨(R u96 Z1560 96),(R Z6833 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2434 112),Z3704⟩,⟨⟨Z743,Z5859,Z743,Z743⟩,⟨(R u98 Z1857 98),(R Z7138 u99 99),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2853,Z4171⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5059,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1216 32),(R Z6328 u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,(R (R (R Z7506 u21 21) u85 85) u116 116),Z2136,Z2136⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z379,Z5257,Z379,Z379⟩,⟨(R u32 Z1420 32),(R Z6598 u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2332,(R (R Z7668 u21 21) u85 85),Z2332,Z2332⟩,Z3503⟩,⟨⟨Z621,Z5657,Z621,Z621⟩,⟨(R u96 Z1605 96),(R Z6966 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2480 112),Z3769⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5956,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1899,(R (R Z7308 u21 21) u85 85),Z1899,Z1899⟩,Z2984,Z4762⟩⟩,⟨⟨⟨Z263,Z5091,Z263,Z263⟩,⟨(R (R Z1279 u9 9) u57 57),(R Z6424 u83 83),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u98 (R u74 Z2182 74) 98),(R (R (R Z7570 u21 21) u83 83) u85 85),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3327⟩,⟨⟨(R u65 Z447 65),Z5287,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1472,Z6680,Z1472,Z1472⟩,⟨(R u48 Z2351 48),Z7705,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3566⟩,⟨⟨Z657,Z5712,Z657,Z657⟩,⟨(R u96 Z1648 96),Z7053,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2652 u50 50) u51 51),Z3832⟩,⟨⟨(R Z907 u50 50),(R (R Z6053 u21 21) u85 85),(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1960,(R (R Z7340 u21 21) u85 85),Z1960,Z1960⟩,Z3052,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4916,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,Z6138,Z1029,Z1029⟩,⟨(R u48 Z2038 48),(R Z7416 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3130 u57 57)⟩,⟨⟨Z308,Z5146,Z308,Z308⟩,⟨(R u74 Z1347 74),(R (R (R Z6471 u21 21) u85 85) u116 116),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2255 48),(R (R (R Z7621 u83 83) u116 116) u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3424⟩,⟨⟨Z519,Z5448,Z519,Z519⟩,⟨(R u32 Z1531 32),(R Z6817 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2404 48),Z3660⟩,⟨⟨(R u74 Z704 74),Z5808,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1770,(R (R (R Z7112 u21 21) u85 85) u116 116),Z1770,Z1770⟩,(R u119 (R u115 Z2818 115) 119),Z3874⟩⟩,⟨⟨⟨Z184,Z5007,Z184,Z184⟩,⟨Z1147,Z6268,Z1147,Z1147⟩,⟨(R u112 Z2076 112),Z7441,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3192⟩,⟨⟨(R Z348 u67 67),Z5211,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1381,(R Z6510 u116 116),Z1381,Z1381⟩,⟨Z2305,(R (R (R (R Z7654 u21 21) u85 85) u99 99) u116 116),Z2305,Z2305⟩,Z3452⟩,⟨⟨(R Z562 u67 67),Z5564,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1575 32),Z6887,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2457 48),Z3715⟩,⟨⟨Z748,Z5865,Z748,Z748⟩,⟨Z1873,Z7145,Z1873,Z1873⟩,(R u119 Z2869 119),Z4734⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5063,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1229 96),(R Z6344 u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2162 u10 10) u34 34),(R (R Z7511 u21 21) u85 85),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z392,Z5261,Z392,Z392⟩,⟨(R u32 Z1430 32),(R Z6608 u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2338,(R (R (R Z7673 u21 21) u85 85) u116 116),Z2338,Z2338⟩,Z3515⟩,⟨⟨Z632,Z5666,Z632,Z632⟩,⟨(R u32 Z1627 32),(R (R (R Z6973 u21 21) u85 85) u99 99),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2484 112),Z3793⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5986,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1919 u97 97),(R (R Z7323 u83 83) u99 99),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R (R Z2993 u114 114) u121 121),Z4774⟩⟩,⟨⟨⟨Z270,Z5104,Z270,Z270⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z6449 u21 21) u85 85),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2203,(R (R (R Z7575 u21 21) u83 83) u85 85),Z2203,Z2203⟩,Z3335⟩,⟨⟨(R u74 Z486 74),Z5293,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1488 u21 21),(R Z6718 u83 83),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2361 48),(R Z7712 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3613⟩,⟨⟨Z664,Z5738,Z664,Z664⟩,⟨(R u96 Z1652 96),(R Z7066 u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2705 u21 21) u55 55),Z3852⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6070,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1969 98),Z7345,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z3077,Z4868⟩⟩⟩,⟨⟨⟨⟨Z152,Z4926,Z152,Z152⟩,⟨Z1095,Z6150,Z1095,Z1095⟩,⟨(R u48 Z2045 48),(R (R Z7421 u83 83) u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3155 u117 117)⟩,⟨⟨Z315,Z5160,Z315,Z315⟩,⟨(R u74 Z1353 74),(R (R Z6475 u21 21) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2269 112),(R Z7626 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3430⟩,⟨⟨(R Z535 u9 9),Z5476,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1535 32),(R (R Z6822 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2410 48),Z3668⟩,⟨⟨Z724,Z5816,Z724,Z724⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7117 u21 21) u85 85),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u119 Z2822 119),Z3879⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5036,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1172 u21 21) u55 55),(R (R Z6301 u21 21) u85 85),(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R (R Z7489 u21 21) u83 83) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3211⟩,⟨⟨Z354,Z5224,Z354,Z354⟩,⟨(R Z1407 u83 83),(R Z6572 u99 99),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2311,(R (R (R Z7659 u21 21) u85 85) u99 99),Z2311,Z2311⟩,Z3460⟩,⟨⟨Z590,Z5583,Z590,Z590⟩,⟨(R u32 Z1579 32),(R (R Z6920 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2472 112),Z3759⟩,⟨⟨Z763,Z5870,Z763,Z763⟩,⟨Z1886,(R Z7152 u116 116),Z1886,Z1886⟩,Z2958,Z4742⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5067,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1241 96),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2170 98),(R Z7544 u123 123),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3317⟩,⟨⟨Z404,Z5266,Z404,Z404⟩,⟨(R u96 Z1444 96),(R Z6632 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2342,(R (R Z7679 u21 21) u85 85),Z2342,Z2342⟩,Z3542⟩,⟨⟨(R Z639 u9 9),Z5694,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1633 32),(R (R Z6977 u21 21) u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u49 Z2501 49),Z3806⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6006 u116 116),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1924,(R (R Z7330 u83 83) u123 123),Z1924,Z1924⟩,(R Z2998 u114 114),Z4779⟩⟩,⟨⟨⟨Z281,Z5122,Z281,Z281⟩,⟨Z1309,(R (R (R Z6457 u21 21) u85 85) u99 99),Z1309,Z1309⟩,⟨Z2209,(R (R Z7597 u83 83) u99 99),Z2209,Z2209⟩,Z3351⟩,⟨⟨(R u74 Z495 74),Z5306,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1511,Z6737,Z1511,Z1511⟩,⟨(R u112 Z2375 112),(R (R Z7770 u99 99) u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3617⟩,⟨⟨Z668,Z5743,Z668,Z668⟩,⟨(R u96 Z1656 96),(R Z7080 u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2750,Z3857⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6084,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1988,(R Z7362 u99 99),Z1988,Z1988⟩,(R (R Z3103 u116 116) u123 123),Z4880⟩⟩⟩,⟨⟨⟨⟨Z156,Z4931,Z156,Z156⟩,⟨(R Z1119 u21 21),(R Z6163 u123 123),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2058 112),(R (R Z7426 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3163⟩,⟨⟨(R Z322 u3 3),Z5183,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1368,(R (R (R Z6486 u21 21) u85 85) u123 123),Z1368,Z1368⟩,⟨(R u112 Z2279 112),(R (R Z7636 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3436⟩,⟨⟨Z541,Z5508,Z541,Z541⟩,⟨(R u96 Z1556 96),(R (R (R Z6827 u21 21) u85 85) u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2430 112),Z3677⟩,⟨⟨Z738,Z5852,Z738,Z738⟩,⟨Z1826,(R Z7122 u116 116),Z1826,Z1826⟩,(R u119 (R u115 Z2832 115) 119),Z3884⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5055,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1209 32),(R Z6314 u99 99),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7501 u21 21) u85 85),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R u119 Z3252 119)⟩,⟨⟨Z360,Z5242,Z360,Z360⟩,⟨(R (R Z1411 u83 83) u123 123),(R Z6582 u99 99),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2315,(R (R Z7664 u21 21) u85 85),Z2315,Z2315⟩,Z3495⟩,⟨⟨(R u74 Z595 74),Z5624,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1599 96),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2476 112),Z3763⟩,⟨⟨Z773,Z5883,Z773,Z773⟩,⟨Z1893,(R Z7170 u123 123),Z1893,Z1893⟩,(R (R Z2967 u50 50) u57 57),Z4748⟩⟩,⟨⟨⟨Z258,Z5071,Z258,Z258⟩,⟨(R u96 Z1247 96),(R (R Z6414 u83 83) u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z7560,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,Z3322⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5277,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u96 Z1456 96),Z6650,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2346,(R (R Z7686 u21 21) u85 85),Z2346,Z2346⟩,Z3559⟩,⟨⟨Z647,Z5701,Z647,Z647⟩,⟨(R u96 Z1643 96),Z6984,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2647,Z3828⟩,⟨⟨Z895,Z6020,Z895,Z895⟩,⟨(R u98 Z1951 98),(R (R Z7335 u21 21) u85 85),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3018,Z4816⟩⟩,⟨⟨⟨Z288,Z5137,Z288,Z288⟩,⟨Z1329,(R (R Z6462 u21 21) u85 85),Z1329,Z1329⟩,⟨(R Z2238 u123 123),(R Z7605 u83 83),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3385⟩,⟨⟨(R u74 Z504 74),Z5352,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1516 u85 85),(R Z6780 u83 83),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2385 112),(R Z7779 u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3642⟩,⟨⟨Z679,Z5749,Z679,Z679⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7101 u83 83) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2775,Z3862⟩,⟨⟨Z992,Z6110,Z992,Z992⟩,⟨Z2007,(R Z7377 u116 116),Z2007,Z2007⟩,Z3109,Z4902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z4910,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1009,(R (R Z6123 u21 21) u85 85),Z1009,Z1009⟩,⟨(R u119 Z2023 119),Z7410,(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3120⟩,⟨⟨(R Z298 u66 66),Z5143,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u74 Z1341 74),(R (R Z6468 u21 21) u85 85),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2248 48),(R (R Z7616 u83 83) u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3395⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5389,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1522 32),(R Z6810 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2390 112),(R (R Z7821 u116 116) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3651⟩,⟨⟨(R Z697 u10 10),Z5788,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R (R Z7109 u21 21) u85 85) u99 99),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R (R Z2783 u114 114) u117 117),Z3869⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4957,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z1142 u85 85),(R (R Z6248 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2071 112),(R (R (R Z7432 u21 21) u85 85) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3184⟩,⟨⟨Z341,Z5191,Z341,Z341⟩,⟨Z1375,(R (R Z6492 u21 21) u85 85),Z1375,Z1375⟩,⟨Z2295,(R (R Z7642 u21 21) u85 85),Z2295,Z2295⟩,Z3446⟩,⟨⟨Z557,Z5551,Z557,Z557⟩,⟨(R u96 Z1561 96),(R Z6837 u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2435 112),Z3706⟩,⟨⟨Z744,Z5861,Z744,Z744⟩,⟨(R u98 Z1859 98),(R (R Z7139 u99 99) u116 116),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R Z2864 u55 55),Z4211⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5060,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1218 32),Z6330,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2142,(R (R Z7507 u21 21) u85 85),Z2142,Z2142⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z380,Z5258,Z380,Z380⟩,⟨(R u32 Z1424 32),Z6602,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2335,(R (R Z7670 u21 21) u85 85),Z2335,Z2335⟩,Z3505⟩,⟨⟨Z622,Z5658,Z622,Z622⟩,⟨(R u96 Z1606 96),(R (R Z6969 u83 83) u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2481 112),Z3771⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5970,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1901,Z7312,Z1901,Z1901⟩,Z2985,Z4763⟩⟩,⟨⟨⟨Z265,Z5094,Z265,Z265⟩,⟨(R (R Z1280 u9 9) u57 57),(R Z6440 u83 83),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2189,(R (R (R Z7571 u21 21) u83 83) u85 85),Z2189,Z2189⟩,Z3328⟩,⟨⟨(R u65 Z449 65),Z5288,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1476,(R Z6682 u123 123),Z1476,Z1476⟩,⟨(R u48 Z2352 48),(R Z7706 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3572⟩,⟨⟨Z658,Z5720,Z658,Z658⟩,⟨(R u96 Z1649 96),(R (R Z7056 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u49 Z2686 49),Z3842⟩,⟨⟨Z920,(R (R Z6054 u21 21) u85 85),Z920,Z920⟩,⟨(R u98 Z1962 98),(R (R (R Z7341 u21 21) u85 85) u123 123),(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z3054,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4919,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1037 u83 83) u116 116),Z6142,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u48 Z2039 48),(R (R Z7417 u83 83) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3134⟩,⟨⟨Z309,Z5147,Z309,Z309⟩,⟨(R u74 Z1349 74),(R (R (R Z6472 u21 21) u85 85) u116 116),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2259 48),(R (R Z7622 u83 83) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3425⟩,⟨⟨Z531,Z5453,Z531,Z531⟩,⟨(R u32 Z1532 32),(R (R Z6818 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2405 48),Z3663⟩,⟨⟨(R u74 Z714 74),Z5809,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1786 u51 51),(R (R Z7113 u21 21) u85 85),(R Z1786 u51 51),(R Z1786 u51 51)⟩,(R u119 (R u115 Z2819 115) 119),Z3875⟩⟩,⟨⟨⟨Z185,Z5023,Z185,Z185⟩,⟨Z1148,(R Z6272 u116 116),Z1148,Z1148⟩,⟨Z2083,(R Z7456 u99 99),Z2083,Z2083⟩,Z3207⟩,⟨⟨(R Z351 u67 67),Z5213,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1385,(R Z6526 u123 123),Z1385,Z1385⟩,⟨Z2306,(R (R (R Z7655 u21 21) u85 85) u99 99),Z2306,Z2306⟩,Z3454⟩,⟨⟨(R Z563 u67 67),Z5573,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1576 32),(R Z6888 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2458 48),Z3733⟩,⟨⟨Z749,Z5866,Z749,Z749⟩,⟨Z1879,(R Z7146 u116 116),Z1879,Z1879⟩,(R u119 Z2870 119),Z4736⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5064,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1232 96),(R (R Z6353 u21 21) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 Z2164 98),(R (R Z7537 u99 99) u123 123),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z398,Z5263,Z398,Z398⟩,⟨(R u32 Z1431 32),Z6620,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2339,(R (R (R Z7675 u21 21) u85 85) u116 116),Z2339,Z2339⟩,Z3528⟩,⟨⟨Z633,Z5671,Z633,Z633⟩,⟨(R u32 Z1628 32),(R (R Z6974 u21 21) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2485 112),Z3794⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5998,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7324 u83 83),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R (R Z2994 u114 114) u121 121),Z4775⟩⟩,⟨⟨⟨Z275,Z5107,Z275,Z275⟩,⟨(R (R Z1305 u81 81) u121 121),(R (R Z6450 u21 21) u85 85),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2204,(R (R (R (R Z7576 u21 21) u83 83) u85 85) u123 123),Z2204,Z2204⟩,Z3337⟩,⟨⟨(R u74 Z488 74),Z5303,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1490 u21 21),(R (R Z6719 u21 21) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2362 48),(R Z7716 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3614⟩,⟨⟨Z665,Z5740,Z665,Z665⟩,⟨(R u96 Z1653 96),(R Z7069 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2734,Z3854⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6074,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1974,Z7346,Z1974,Z1974⟩,Z3078,Z4870⟩⟩⟩,⟨⟨⟨⟨Z153,Z4927,Z153,Z153⟩,⟨Z1112,Z6152,Z1112,Z1112⟩,⟨(R u48 Z2047 48),(R Z7422 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z316,Z5164,Z316,Z316⟩,⟨Z1355,(R (R Z6476 u21 21) u85 85),Z1355,Z1355⟩,⟨(R u112 Z2273 112),(R (R Z7632 u83 83) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3432⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5480,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2411 48),Z3670⟩,⟨⟨Z735,Z5836,Z735,Z735⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z7119 u99 99),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u119 Z2823 119),Z3880⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5044,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1173 u55 55),(R (R Z6302 u21 21) u85 85),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7492 u83 83) u99 99),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R Z3232 u55 55)⟩,⟨⟨Z356,Z5225,Z356,Z356⟩,⟨(R (R Z1408 u83 83) u123 123),(R Z6574 u99 99),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨Z2312,(R (R Z7660 u21 21) u85 85),Z2312,Z2312⟩,Z3462⟩,⟨⟨(R Z591 u10 10),Z5585,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1580 32),(R Z6933 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2473 112),Z3760⟩,⟨⟨Z767,Z5871,Z767,Z767⟩,⟨Z1887,Z7155,Z1887,Z1887⟩,Z2959,Z4743⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5068,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1242 96),(R (R (R Z6402 u21 21) u83 83) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z7545,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,Z3319⟩,⟨⟨Z405,Z5267,Z405,Z405⟩,⟨(R u96 Z1446 96),Z6644,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2343,(R (R (R Z7680 u21 21) u85 85) u123 123),Z2343,Z2343⟩,Z3553⟩,⟨⟨(R Z640 u9 9),Z5695,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1634 32),(R (R Z6979 u21 21) u85 85),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3810⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6008 u116 116),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1934,(R Z7331 u83 83),Z1934,Z1934⟩,Z3005,Z4787⟩⟩,⟨⟨⟨Z282,Z5127,Z282,Z282⟩,⟨Z1312,(R (R (R Z6458 u21 21) u85 85) u99 99),Z1312,Z1312⟩,⟨Z2228,(R (R Z7598 u83 83) u99 99),Z2228,Z2228⟩,Z3352⟩,⟨⟨(R u74 Z497 74),Z5309,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1513 u85 85),Z6741,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2376 112),(R (R Z7774 u99 99) u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3618⟩,⟨⟨Z669,Z5744,Z669,Z669⟩,⟨(R u96 Z1657 96),(R (R Z7083 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2754,Z3859⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z6090,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1990,Z7370,Z1990,Z1990⟩,Z3105,Z4881⟩⟩⟩,⟨⟨⟨⟨Z158,Z4932,Z158,Z158⟩,⟨Z1121,Z6168,Z1121,Z1121⟩,⟨(R u112 Z2061 112),(R (R Z7427 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3179⟩,⟨⟨(R Z323 u3 3),Z5184,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1370,(R (R (R Z6487 u21 21) u85 85) u123 123),Z1370,Z1370⟩,⟨(R u112 Z2280 112),(R (R (R Z7637 u21 21) u85 85) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3437⟩,⟨⟨Z542,Z5526,Z542,Z542⟩,⟨(R u96 Z1557 96),(R (R Z6828 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2431 112),Z3699⟩,⟨⟨Z739,Z5855,Z739,Z739⟩,⟨Z1828,Z7125,Z1828,Z1828⟩,(R u119 Z2833 119),Z3885⟩⟩,⟨⟨⟨Z194,Z5056,Z194,Z194⟩,⟨(R u32 Z1210 32),Z6318,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R (R Z7503 u21 21) u85 85) u99 99),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,(R u119 Z3257 119)⟩,⟨⟨Z366,Z5247,Z366,Z366⟩,⟨(R (R Z1412 u83 83) u123 123),(R Z6592 u99 99),(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨Z2319,(R (R (R Z7665 u21 21) u85 85) u123 123),Z2319,Z2319⟩,Z3496⟩,⟨⟨(R u74 Z605 74),Z5649,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1601 96),(R (R Z6962 u83 83) u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2477 112),Z3764⟩,⟨⟨Z774,(R (R Z5907 u21 21) u85 85),Z774,Z774⟩,⟨Z1894,(R Z7294 u83 83),Z1894,Z1894⟩,(R (R Z2968 u50 50) u57 57),Z4751⟩⟩,⟨⟨⟨Z260,Z5072,Z260,Z260⟩,⟨Z1254,(R (R Z6416 u83 83) u99 99),Z1254,Z1254⟩,⟨(R u74 Z2178 74),(R Z7566 u123 123),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3323⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5279,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1457 96),(R Z6656 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2347,(R (R (R Z7687 u21 21) u85 85) u123 123),Z2347,Z2347⟩,Z3560⟩,⟨⟨Z650,Z5704,Z650,Z650⟩,⟨(R u96 Z1644 96),Z6985,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2648,Z3829⟩,⟨⟨Z897,(R Z6022 u123 123),Z897,Z897⟩,⟨(R u98 Z1955 98),(R (R Z7336 u21 21) u85 85),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R (R Z3020 u51 51) u57 57),Z4817⟩⟩,⟨⟨⟨Z289,Z5138,Z289,Z289⟩,⟨(R Z1330 u10 10),(R (R Z6463 u21 21) u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2239 u99 99) u123 123),(R (R Z7606 u83 83) u116 116),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,Z3388⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5357,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R Z1517 u85 85),(R (R Z6781 u21 21) u85 85),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2386 112),(R (R (R Z7785 u99 99) u116 116) u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3644⟩,⟨⟨Z680,Z5751,Z680,Z680⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7102 u83 83),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2776,Z3863⟩,⟨⟨Z993,(R Z6118 u83 83),Z993,Z993⟩,⟨(R u119 Z2013 119),(R Z7395 u123 123),(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3113,Z4903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4912,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1015,(R (R Z6124 u21 21) u85 85),Z1015,Z1015⟩,⟨(R Z2025 u99 99),(R (R (R Z7411 u21 21) u83 83) u85 85),(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z3121⟩,⟨⟨(R Z299 u66 66),Z5144,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1342,(R (R (R Z6469 u21 21) u85 85) u116 116),Z1342,Z1342⟩,⟨(R u48 Z2253 48),(R Z7617 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3397⟩,⟨⟨Z512,Z5414,Z512,Z512⟩,⟨(R u32 Z1523 32),(R Z6813 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2402 48),Z3653⟩,⟨⟨(R u74 Z702 74),Z5801,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z7110 u21 21) u85 85),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R (R Z2785 u114 114) u117 117),Z3870⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4971,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1143 u85 85),Z6252,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2073 112),(R (R Z7433 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3189⟩,⟨⟨Z346,Z5192,Z346,Z346⟩,⟨Z1376,(R Z6498 u99 99),Z1376,Z1376⟩,⟨Z2301,(R (R (R Z7652 u21 21) u85 85) u99 99),Z2301,Z2301⟩,Z3447⟩,⟨⟨(R Z559 u67 67),Z5561,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1573 32),(R Z6867 u123 123),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2437 112),Z3708⟩,⟨⟨Z746,Z5862,Z746,Z746⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z7140 u99 99),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R Z2865 u55 55),Z4717⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5061,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1219 32),Z6340,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2158 u10 10) u34 34),(R (R Z7509 u21 21) u85 85),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z385,Z5259,Z385,Z385⟩,⟨(R u32 Z1425 32),Z6604,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2336,(R (R (R Z7671 u21 21) u85 85) u123 123),Z2336,Z2336⟩,Z3506⟩,⟨⟨Z627,Z5659,Z627,Z627⟩,⟨(R u96 Z1608 96),(R Z6970 u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2482 112),Z3773⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z5981 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1906,(R Z7318 u123 123),Z1906,Z1906⟩,Z2988,Z4769⟩⟩,⟨⟨⟨Z267,Z5097,Z267,Z267⟩,⟨Z1281,(R (R Z6442 u83 83) u123 123),Z1281,Z1281⟩,⟨Z2191,(R (R (R (R Z7572 u21 21) u83 83) u85 85) u116 116),Z2191,Z2191⟩,Z3331⟩,⟨⟨(R u65 Z450 65),Z5289,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,Z6708,Z1482,Z1482⟩,⟨(R u48 Z2359 48),Z7709,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3579⟩,⟨⟨Z659,Z5727,Z659,Z659⟩,⟨(R u96 Z1650 96),(R Z7059 u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u49 Z2687 49),Z3843⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z6056 u21 21) u85 85),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u98 Z1967 98),(R (R Z7342 u21 21) u85 85),(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z3061,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4923,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1040 u83 83) u116 116),(R Z6146 u116 116),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u48 Z2041 48),(R Z7418 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z310,Z5152,Z310,Z310⟩,⟨(R u74 Z1350 74),(R (R Z6473 u21 21) u85 85),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2260 48),(R Z7624 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3427⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5459,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),(R (R (R Z6820 u21 21) u85 85) u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2406 48),Z3665⟩,⟨⟨(R u74 Z715 74),Z5813,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1787 u3 3),(R (R Z7115 u21 21) u85 85),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u119 (R u115 Z2820 115) 119),Z3876⟩⟩,⟨⟨⟨Z186,Z5028,Z186,Z186⟩,⟨Z1154,Z6284,Z1154,Z1154⟩,⟨Z2084,(R Z7458 u99 99),Z2084,Z2084⟩,Z3208⟩,⟨⟨(R Z352 u67 67),Z5216,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1389,(R Z6528 u123 123),Z1389,Z1389⟩,⟨Z2307,(R (R (R Z7657 u21 21) u85 85) u99 99),Z2307,Z2307⟩,Z3455⟩,⟨⟨Z565,Z5574,Z565,Z565⟩,⟨(R u32 Z1577 32),(R (R Z6889 u21 21) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2462 48),Z3756⟩,⟨⟨Z761,Z5867,Z761,Z761⟩,⟨Z1881,Z7149,Z1881,Z1881⟩,(R Z2892 u116 116),Z4738⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5065,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1235 96),(R (R Z6354 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 Z2167 98),Z7539,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z401,Z5264,Z401,Z401⟩,⟨(R u32 Z1432 32),(R Z6622 u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2340,(R (R (R (R Z7676 u21 21) u85 85) u116 116) u123 123),Z2340,Z2340⟩,Z3533⟩,⟨⟨Z634,Z5679,Z634,Z634⟩,⟨(R u32 Z1629 32),(R (R Z6975 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2487 112),Z3799⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6002,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7325 u83 83),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R (R Z2996 u114 114) u121 121),Z4776⟩⟩,⟨⟨⟨Z276,Z5110,Z276,Z276⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z6451 u21 21) u85 85),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2205,(R (R (R Z7577 u21 21) u83 83) u85 85),Z2205,Z2205⟩,Z3339⟩,⟨⟨(R u74 Z489 74),Z5304,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1498,(R Z6735 u83 83),Z1498,Z1498⟩,⟨(R u48 Z2363 48),(R (R Z7721 u116 116) u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3615⟩,⟨⟨Z666,Z5741,Z666,Z666⟩,⟨(R u96 Z1654 96),(R (R Z7070 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2748,Z3855⟩,⟨⟨Z941,Z6076,Z941,Z941⟩,⟨Z1977,(R Z7347 u116 116),Z1977,Z1977⟩,(R (R Z3100 u116 116) u123 123),Z4875⟩⟩⟩,⟨⟨⟨⟨Z154,Z4929,Z154,Z154⟩,⟨Z1113,Z6160,Z1113,Z1113⟩,⟨(R u48 Z2048 48),(R (R Z7423 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z320,Z5167,Z320,Z320⟩,⟨Z1360,(R (R Z6481 u21 21) u85 85),Z1360,Z1360⟩,⟨(R u112 Z2274 112),(R (R (R Z7634 u21 21) u85 85) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3433⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5505,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),(R (R Z6824 u21 21) u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2428 112),Z3672⟩,⟨⟨Z736,Z5837,Z736,Z736⟩,⟨Z1818,Z7120,Z1818,Z1818⟩,(R u119 (R u115 Z2830 115) 119),Z3881⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5048,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1195 u83 83) u85 85),(R (R Z6304 u21 21) u85 85),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7494 u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R Z3235 u55 55)⟩,⟨⟨Z357,Z5229,Z357,Z357⟩,⟨(R Z1409 u123 123),(R Z6576 u99 99),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨Z2313,(R (R (R Z7661 u21 21) u85 85) u116 116),Z2313,Z2313⟩,Z3488⟩,⟨⟨(R u74 Z593 74),Z5597,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1581 32),(R (R Z6934 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2474 112),Z3761⟩,⟨⟨Z768,Z5872,Z768,Z768⟩,⟨Z1891,(R Z7156 u123 123),Z1891,Z1891⟩,Z2962,Z4745⟩⟩,⟨⟨⟨(R Z244 u85 85),Z5069,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1244 96),(R (R (R Z6404 u21 21) u83 83) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2172 74),(R Z7550 u123 123),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3320⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5269,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1450 96),(R Z6646 u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2344,(R (R Z7681 u21 21) u85 85),Z2344,Z2344⟩,Z3555⟩,⟨⟨(R Z644 u9 9),Z5696,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1636 32),(R (R (R Z6980 u21 21) u85 85) u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2645,Z3823⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6012,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1948,(R (R Z7332 u21 21) u85 85),Z1948,Z1948⟩,Z3006,Z4805⟩⟩,⟨⟨⟨Z283,Z5132,Z283,Z283⟩,⟨Z1316,(R (R (R Z6460 u21 21) u85 85) u99 99),Z1316,Z1316⟩,⟨(R (R Z2236 u99 99) u123 123),(R (R (R Z7603 u83 83) u99 99) u123 123),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,Z3378⟩,⟨⟨(R u74 Z498 74),Z5311,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1514 u85 85),(R Z6746 u123 123),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2377 112),(R (R Z7776 u99 99) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3619⟩,⟨⟨Z670,Z5745,Z670,Z670⟩,⟨(R u96 Z1658 96),(R (R (R Z7095 u21 21) u83 83) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2759 u50 50),Z3860⟩,⟨⟨Z989,Z6092,Z989,Z989⟩,⟨Z1992,(R Z7371 u116 116),Z1992,Z1992⟩,Z3107,Z4891⟩⟩⟩,⟨⟨⟨⟨Z159,Z4934,Z159,Z159⟩,⟨Z1134,(R Z6244 u83 83),Z1134,Z1134⟩,⟨(R u112 Z2065 112),(R (R (R Z7428 u21 21) u85 85) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3180⟩,⟨⟨Z328,Z5185,Z328,Z328⟩,⟨Z1371,(R (R (R Z6488 u21 21) u85 85) u123 123),Z1371,Z1371⟩,⟨(R u112 Z2285 112),(R (R Z7638 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3439⟩,⟨⟨Z544,Z5529,Z544,Z544⟩,⟨(R u96 Z1558 96),Z6831,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2432 112),Z3701⟩,⟨⟨Z740,Z5856,Z740,Z740⟩,⟨(R Z1839 u34 34),(R Z7126 u123 123),(R Z1839 u34 34),(R Z1839 u34 34)⟩,(R u119 (R Z2837 u117 117) 119),Z4123⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5057,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1212 32),Z6320,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7504 u21 21) u85 85),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,(R Z3260 u123 123)⟩,⟨⟨Z377,Z5252,Z377,Z377⟩,⟨(R u32 Z1414 32),(R (R Z6594 u99 99) u123 123),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2326,(R (R Z7666 u21 21) u85 85),Z2326,Z2326⟩,Z3498⟩,⟨⟨Z616,Z5651,Z616,Z616⟩,⟨(R u96 Z1603 96),(R Z6963 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2478 112),Z3765⟩,⟨⟨Z775,(R Z5930 u116 116),Z775,Z775⟩,⟨Z1896,(R (R Z7295 u21 21) u85 85),Z1896,Z1896⟩,(R (R Z2970 u50 50) u57 57),Z4757⟩⟩,⟨⟨⟨Z261,Z5077,Z261,Z261⟩,⟨Z1255,(R Z6417 u83 83),Z1255,Z1255⟩,⟨(R u98 Z2179 98),(R (R (R Z7567 u21 21) u83 83) u85 85),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3325⟩,⟨⟨(R u65 Z443 65),Z5280,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1458 96),(R Z6664 u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2349 48),(R Z7698 u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3561⟩,⟨⟨Z652,Z5706,Z652,Z652⟩,⟨(R u96 Z1646 96),(R Z6986 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2650 u50 50) u51 51),Z3830⟩,⟨⟨(R Z905 u50 50),Z6040,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u98 Z1956 98),(R (R (R Z7337 u21 21) u85 85) u116 116),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R (R Z3023 u51 51) u57 57),Z4818⟩⟩,⟨⟨⟨Z293,Z5139,Z293,Z293⟩,⟨(R Z1333 u10 10),(R (R Z6464 u21 21) u85 85),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z7609 u83 83),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,Z3392⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5362,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R Z1518 u85 85),Z6782,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2387 112),(R Z7797 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3645⟩,⟨⟨(R Z692 u10 10),Z5752,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u98 Z1749 98),(R (R Z7105 u83 83) u123 123),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2780,Z3864⟩,⟨⟨Z999,(R Z6120 u83 83),Z999,Z999⟩,⟨(R u119 Z2017 119),(R (R Z7399 u21 21) u85 85),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3114,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z4915,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1027,(R Z6134 u99 99),Z1027,Z1027⟩,⟨(R u48 Z2032 48),(R Z7415 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3125⟩,⟨⟨Z300,Z5145,Z300,Z300⟩,⟨(R u74 Z1343 74),(R (R (R Z6470 u21 21) u85 85) u116 116),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2254 48),(R (R Z7618 u83 83) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3399⟩,⟨⟨Z518,Z5417,Z518,Z518⟩,⟨(R u32 Z1530 32),(R (R Z6816 u83 83) u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2403 48),Z3656⟩,⟨⟨(R u74 Z703 74),Z5807,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z7111 u21 21) u85 85),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R Z2786 u114 114),Z3873⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5001,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1145 u85 85),(R Z6260 u99 99),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2074 112),(R Z7435 u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3190⟩,⟨⟨(R Z347 u67 67),Z5203,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1380,Z6506,Z1380,Z1380⟩,⟨Z2302,(R (R (R Z7653 u21 21) u85 85) u99 99),Z2302,Z2302⟩,Z3451⟩,⟨⟨(R Z560 u67 67),Z5562,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1574 32),Z6886,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2456 48),Z3710⟩,⟨⟨Z747,Z5863,Z747,Z747⟩,⟨Z1871,(R Z7142 u99 99),Z1871,Z1871⟩,Z2866,Z4733⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5062,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1221 32),(R Z6342 u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2159 u10 10),(R (R (R Z7510 u21 21) u85 85) u123 123),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z391,Z5260,Z391,Z391⟩,⟨(R u32 Z1426 32),(R Z6606 u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2337,(R (R Z7672 u21 21) u85 85),Z2337,Z2337⟩,Z3512⟩,⟨⟨Z628,Z5660,Z628,Z628⟩,⟨Z1624,(R (R Z6971 u21 21) u85 85),Z1624,Z1624⟩,(R u112 Z2483 112),Z3774⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z5982 u21 21) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R (R Z7320 u21 21) u83 83) u85 85),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2991,Z4773⟩⟩,⟨⟨⟨Z269,Z5100,Z269,Z269⟩,⟨(R Z1301 u81 81),(R (R Z6444 u83 83) u123 123),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2200,(R (R (R Z7573 u21 21) u83 83) u85 85),Z2200,Z2200⟩,Z3333⟩,⟨⟨(R u65 Z452 65),Z5290,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1485,(R Z6712 u123 123),Z1485,Z1485⟩,⟨(R u48 Z2360 48),(R Z7710 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3589⟩,⟨⟨Z663,Z5733,Z663,Z663⟩,⟨(R u96 Z1651 96),Z7060,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u49 Z2698 49),Z3848⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6066 u99 99),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z1968 98),(R Z7344 u99 99),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3075,Z4860⟩⟩⟩,⟨⟨⟨⟨Z141,Z4924,Z141,Z141⟩,⟨(R Z1041 u116 116),(R Z6148 u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u48 Z2044 48),(R Z7420 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z314,Z5157,Z314,Z314⟩,⟨(R u74 Z1352 74),(R (R Z6474 u21 21) u85 85),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2261 48),(R (R Z7625 u83 83) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3428⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5473,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),(R (R Z6821 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2408 48),Z3666⟩,⟨⟨Z721,Z5815,Z721,Z721⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R (R Z7116 u21 21) u85 85) u123 123),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u119 Z2821 119),Z3878⟩⟩,⟨⟨⟨Z187,Z5030,Z187,Z187⟩,⟨Z1165,(R Z6288 u123 123),Z1165,Z1165⟩,⟨(R Z2105 u9 9),(R (R Z7459 u99 99) u123 123),(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3210⟩,⟨⟨Z353,Z5217,Z353,Z353⟩,⟨Z1398,(R Z6570 u99 99),Z1398,Z1398⟩,⟨Z2308,(R (R (R (R Z7658 u21 21) u85 85) u99 99) u123 123),Z2308,Z2308⟩,Z3456⟩,⟨⟨(R Z588 u10 10),Z5576,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1578 32),(R Z6899 u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2471 48),Z3758⟩,⟨⟨Z762,Z5868,Z762,Z762⟩,⟨Z1885,(R Z7150 u123 123),Z1885,Z1885⟩,Z2946,Z4739⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5066,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1238 96),(R (R Z6356 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2169 74),Z7541,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z403,Z5265,Z403,Z403⟩,⟨(R u96 Z1440 96),(R Z6630 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2341,(R (R (R Z7677 u21 21) u85 85) u116 116),Z2341,Z2341⟩,Z3536⟩,⟨⟨Z638,Z5692,Z638,Z638⟩,⟨(R u32 Z1632 32),(R (R (R Z6976 u21 21) u85 85) u116 116),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u49 Z2500 49),Z3800⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6004,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7327 u83 83),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R (R Z2997 u114 114) u121 121),Z4778⟩⟩,⟨⟨⟨Z277,Z5116,Z277,Z277⟩,⟨Z1307,(R (R Z6452 u21 21) u85 85),Z1307,Z1307⟩,⟨Z2208,(R Z7580 u83 83),Z2208,Z2208⟩,Z3341⟩,⟨⟨(R u74 Z492 74),Z5305,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1504,(R (R Z6736 u21 21) u85 85),Z1504,Z1504⟩,⟨(R u48 Z2364 48),(R Z7769 u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3616⟩,⟨⟨Z667,Z5742,Z667,Z667⟩,⟨(R u96 Z1655 96),Z7075,(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2749,Z3856⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z6080 u116 116),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1978,(R Z7351 u123 123),Z1978,Z1978⟩,(R Z3101 u123 123),Z4878⟩⟩⟩,⟨⟨⟨⟨Z155,Z4930,Z155,Z155⟩,⟨Z1114,(R Z6162 u123 123),Z1114,Z1114⟩,⟨(R u48 Z2050 48),(R (R (R Z7425 u21 21) u85 85) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3158⟩,⟨⟨(R Z321 u3 3),Z5173,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1362,(R (R (R Z6485 u21 21) u85 85) u123 123),Z1362,Z1362⟩,⟨(R u112 Z2275 112),(R (R Z7635 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3434⟩,⟨⟨Z539,Z5507,Z539,Z539⟩,⟨(R u96 Z1549 96),(R (R Z6826 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2429 112),Z3675⟩,⟨⟨Z737,Z5849,Z737,Z737⟩,⟨Z1824,Z7121,Z1824,Z1824⟩,(R u119 (R u115 Z2831 115) 119),Z3882⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5053,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1203 32),Z6308,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2110,(R Z7500 u83 83),Z2110,Z2110⟩,(R u119 Z3251 119)⟩,⟨⟨Z359,Z5230,Z359,Z359⟩,⟨(R (R Z1410 u83 83) u123 123),(R (R Z6580 u99 99) u116 116),(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨Z2314,(R (R Z7662 u21 21) u85 85),Z2314,Z2314⟩,Z3489⟩,⟨⟨(R u74 Z594 74),Z5603,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1582 32),(R (R Z6947 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2475 112),Z3762⟩,⟨⟨Z771,Z5879,Z771,Z771⟩,⟨Z1892,(R (R Z7161 u116 116) u123 123),Z1892,Z1892⟩,Z2965,Z4746⟩⟩,⟨⟨⟨Z247,Z5070,Z247,Z247⟩,⟨(R u96 Z1245 96),(R Z6408 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2176 98),Z7551,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3321⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5272,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u96 Z1452 96),(R Z6648 u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2345,(R (R (R Z7685 u21 21) u85 85) u123 123),Z2345,Z2345⟩,Z3557⟩,⟨⟨Z646,Z5697,Z646,Z646⟩,⟨(R u32 Z1642 32),(R (R Z6981 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2646,Z3827⟩,⟨⟨Z883,Z6018,Z883,Z883⟩,⟨(R Z1950 u34 34),(R (R (R Z7334 u21 21) u85 85) u99 99),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3009,Z4807⟩⟩,⟨⟨⟨Z287,Z5133,Z287,Z287⟩,⟨(R Z1328 u10 10),(R (R Z6461 u21 21) u85 85),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2237 u99 99),(R (R Z7604 u83 83) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3384⟩,⟨⟨(R u74 Z501 74),Z5312,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1515,(R (R Z6767 u21 21) u85 85),Z1515,Z1515⟩,⟨(R u112 Z2378 112),(R Z7777 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3620⟩,⟨⟨Z671,Z5746,Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7098 u83 83) u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2774,Z3861⟩,⟨⟨Z990,(R Z6094 u123 123),Z990,Z990⟩,⟨(R u119 Z2006 119),(R Z7375 u123 123),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3108,Z4900⟩⟩⟩,⟨⟨⟨⟨Z161,Z4935,Z161,Z161⟩,⟨Z1139,(R (R Z6245 u21 21) u85 85),Z1139,Z1139⟩,⟨(R u112 Z2067 112),(R (R Z7429 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3181⟩,⟨⟨Z330,Z5186,Z330,Z330⟩,⟨Z1373,(R (R Z6489 u21 21) u85 85),Z1373,Z1373⟩,⟨(R u112 Z2286 112),(R (R Z7640 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3443⟩,⟨⟨Z545,Z5537,Z545,Z545⟩,⟨(R u96 Z1559 96),Z6832,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2433 112),Z3703⟩,⟨⟨Z741,Z5857,Z741,Z741⟩,⟨(R Z1844 u34 34),(R Z7137 u99 99),(R Z1844 u34 34),(R Z1844 u34 34)⟩,Z2840,Z4147⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5058,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1215 32),Z6324,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7505 u21 21) u85 85),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3264⟩,⟨⟨Z378,Z5253,Z378,Z378⟩,⟨(R u32 Z1419 32),(R (R Z6596 u99 99) u123 123),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2329,(R (R (R Z7667 u21 21) u85 85) u116 116),Z2329,Z2329⟩,Z3500⟩,⟨⟨Z618,Z5653,Z618,Z618⟩,⟨(R u96 Z1604 96),(R (R Z6965 u83 83) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2479 112),Z3767⟩,⟨⟨Z777,Z5942,Z777,Z777⟩,⟨Z1897,(R Z7305 u123 123),Z1897,Z1897⟩,(R (R Z2971 u50 50) u57 57),Z4760⟩⟩,⟨⟨⟨Z262,Z5083,Z262,Z262⟩,⟨(R (R Z1278 u9 9) u57 57),(R Z6422 u83 83),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u98 (R u74 Z2180 74) 98),(R (R (R (R Z7569 u21 21) u83 83) u85 85) u99 99),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3326⟩,⟨⟨(R u65 Z446 65),Z5284,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1466,(R (R Z6668 u116 116) u123 123),Z1466,Z1466⟩,⟨(R u48 Z2350 48),(R (R Z7703 u99 99) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3564⟩,⟨⟨Z653,Z5707,Z653,Z653⟩,⟨(R u96 Z1647 96),(R Z6990 u123 123),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2651 u50 50) u51 51),Z3831⟩,⟨⟨(R Z906 u50 50),Z6044,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u98 Z1957 98),(R (R Z7338 u21 21) u85 85),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R (R Z3025 u51 51) u57 57),Z4821⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5140,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u74 Z1336 74),(R (R Z6465 u21 21) u85 85),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2241 u99 99) u123 123),(R (R Z7610 u83 83) u123 123),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,Z3393⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5368,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1520 32),(R (R Z6794 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2388 112),(R Z7801 u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3647⟩,⟨⟨(R Z694 u10 10),Z5760,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7106 u83 83),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R (R Z2781 u114 114) u117 117),Z3866⟩,⟨⟨Z1005,(R (R Z6121 u21 21) u85 85),Z1005,Z1005⟩,⟨Z2018,Z7403,Z2018,Z2018⟩,Z3115,Z4906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24332 ok24332)
