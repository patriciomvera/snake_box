import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33378 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1135014318951071772) (lf 130849265975322) (lf 1204363)) (node (lf 3892740147) (lf 819740902544556060) (lf 3892740147) (lf 3892740147)) (node (lf 50033618231379) (lf 9297996781644673400884) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818464106941382832) (lf 17247272986) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 927828394321764490) (lf 6420151563962208682000) (lf 1044950569250865188) (lf 927828394321764490)) (node (lf 4094074909) (lf 7896044219945569435678) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061472918) (lf 7896125300132025040954) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360888) (lf 945863682545041476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1253401) (lf 9298122862643030704144) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 8043699242826365239336) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 954876379156611150) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 882780298318921736) (lf 3547567) (lf 3547567))) (node (node (lf 57727112224777) (lf 9297996766251510611992) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315529805) (lf 8855364991469339918380) (lf 7315529805) (lf 7315529805)) (node (lf 1117024664621220008) (lf 1071945231127920648) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3473761) (lf 8781532961585907662860) (lf 3473761) (lf 3473761)))) (node (node (node (lf 92919001391241) (lf 981891932425502760) (lf 1062957271447273498) (lf 92919001391241)) (node (lf 16577405111) (lf 9298077833243826683932) (lf 16577405111) (lf 16577405111)) (node (lf 51132995625029) (lf 927840487741177908) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 130852689133594) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114908697059465) (lf 702640715162943504) (lf 1126035154961088548) (lf 114908697059465)) (node (lf 1564735) (lf 8043735266125826129950) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 963872583295090746) (lf 14564368585) (lf 14564368585)) (node (lf 1135045111048913082) (lf 1157560357452955718) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 49481915793435) (lf 8043483061248158040088) (lf 49481915793435) (lf 49481915793435)) (node (lf 5772001351) (lf 7527055302971760164908) (lf 5772001351) (lf 5772001351)) (node (lf 778329) (lf 1080980467258097748) (lf 778329) (lf 778329)) (node (lf 3440925) (lf 1107960283042971656) (lf 3440925) (lf 3440925))) (node (node (lf 1417261) (lf 9298113859841822457880) (lf 1417261) (lf 1417261)) (node (lf 1062970472298815628) (lf 1116987274044571692) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507057873069) (lf 141296639705100) (lf 132507057873069) (lf 132507057873069)) (node (lf 3539321) (lf 78068681310222) (lf 3539321) (lf 3539321)))) (node (node (node (lf 42334217805837) (lf 981891933365026870) (lf 1126015363751493658) (lf 42334217805837)) (node (lf 12416639145) (lf 6862945487022662680606) (lf 12416639145) (lf 12416639145)) (node (lf 16443416773) (lf 7822257256844736544822) (lf 16443416773) (lf 16443416773)) (node (lf 69827109511223) (lf 115457378631716) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295474329) (lf 6641602564839673528336) (lf 1044950569250865202) (lf 14295474329)) (node (lf 516157) (lf 7895981175048344272936) (lf 516157) (lf 516157)) (node (lf 67626072694811) (lf 7896161336625625464904) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792886373586534460) (lf 1157562558757945448) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52228882915343) (lf 756688308737998872) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259970569) (lf 7527091331768779194412) (lf 57729259970569) (lf 57729259970569)) (node (lf 1826977) (lf 1135026961321525338) (lf 1826977) (lf 1826977)) (node (lf 3424565) (lf 7748524298456525225992) (lf 3424565) (lf 3424565))) (node (node (lf 7449485359) (lf 6715326497336932417564) (lf 7449485359) (lf 7449485359)) (node (lf 114912858267791) (lf 918829989951537198) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856700463) (lf 1157507577135939598) (lf 62129856700463) (lf 62129856700463)) (node (lf 878287698908119056) (lf 82465788215318) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 25840603766799) (lf 963886881576763476) (lf 130849266090020) (lf 25840603766799)) (node (lf 3959840795) (lf 9297942726354516951070) (lf 3959840795) (lf 3959840795)) (node (lf 135804250415315) (lf 8043744286519220420662) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 141304022384676) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 47282624118807) (lf 7600896307069098344464) (lf 9002956971651933814852) (lf 47282624118807)) (node (lf 2105535) (lf 819747499614322728) (lf 2105535) (lf 2105535)) (node (lf 8389369941) (lf 7896161338824648720460) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747966) (lf 5239505895649074839560) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 270365) (lf 7379508360984463310872) (lf 270365) (lf 270365)) (node (lf 128107668906181) (lf 7896107278036934131756) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 141303753916449) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391821) (lf 1071933684510310412) (lf 3391821) (lf 3391821))) (node (node (lf 7583703085) (lf 8043537106642709839900) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 1080959576537169966) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946281) (lf 88520752578582) (lf 62129856946281) (lf 62129856946281)) (node (lf 878304192119652376) (lf 1125982378402283542) (lf 878304192119652376) (lf 878304192119652376))))) (node (node (node (node (lf 106505) (lf 878300893987373086) (lf 107756703334426) (lf 106505)) (node (lf 64325524299827) (lf 7822257242551085383708) (lf 64325524299827) (lf 64325524299827)) (node (lf 6040502355) (lf 9298059832039456702516) (lf 6040502355) (lf 6040502355)) (node (lf 16443662547) (lf 107762944606234) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 8043465042451602014224) (lf 1108000964973576228) (lf 9346855575561)) (node (lf 8389107741) (lf 9297996769550045495326) (lf 8389107741) (lf 8389107741)) (node (lf 8120901719) (lf 9298077849736501100602) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 1157555959272161348) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210760) (lf 9150666003643397701648) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 46184589230149) (lf 9150512894450206359592) (lf 46184589230149) (lf 46184589230149)) (node (lf 8523604055) (lf 981897976920883278) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 1062924286098096136) (lf 3440913) (lf 3440913))) (node (node (lf 10920940896786848227336) (lf 8043681219631762702360) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 7315628109) (lf 8043735273822407524396) (lf 7315628109) (lf 7315628109)) (node (lf 137454927315179) (lf 1107974028146950152) (lf 137454927315179) (lf 137454927315179)) (node (lf 3375473) (lf 675618011176157198) (lf 3375473) (lf 3375473)))) (node (node (node (lf 92369178460297) (lf 954870334929666092) (lf 1126007667169984538) (lf 92369178460297)) (node (lf 1107989974287310998) (lf 7896161312436369653788) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 12544308438262711230532) (lf 954862085505450036) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 134706483601589) (lf 135250735710234) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7674638256168252850312) (lf 6641539514444890226704) (lf 1062957271447273522) (lf 7674638256168252850312)) (node (lf 8523341883) (lf 8855419026968287068190) (lf 8523341883) (lf 8523341883)) (node (lf 16711884953) (lf 981886981804605498) (lf 16711884953) (lf 16711884953)) (node (lf 1130536563082215610) (lf 1157554860700041298) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 51129237069837) (lf 6346391613663047041048) (lf 51129237069837) (lf 51129237069837)) (node (lf 117661167575234) (lf 783720901618548780) (lf 117661167575234) (lf 117661167575234)) (node (lf 761937) (lf 981902374967394390) (lf 761937) (lf 761937)) (node (lf 3408159) (lf 945830694041829384) (lf 3408159) (lf 3408159))) (node (node (lf 7315365933) (lf 963853891597418520) (lf 7315365933) (lf 7315365933)) (node (lf 7449747535) (lf 9297969756748374245422) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091597) (lf 1157533965281181708) (lf 139104396091597) (lf 139104396091597)) (node (lf 3441021) (lf 1044913185855143950) (lf 3441021) (lf 3441021)))) (node (node (node (lf 95118293049483) (lf 918841538850160698) (lf 1099008059235991578) (lf 95118293049483)) (node (lf 12416622745) (lf 7527046288075924013086) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587159) (lf 7822320307239519846454) (lf 48934106587159) (lf 48934106587159)) (node (lf 69277286588470) (lf 129749620129825) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 116558702772370) (lf 8043555114444149587984) (lf 1108000964973576242) (lf 116558702772370)) (node (lf 1056831) (lf 7527055300772736909352) (lf 1056831) (lf 1056831)) (node (lf 138003676356819) (lf 9298122893429356281928) (lf 138003676356819) (lf 138003676356819)) (node (lf 139104664527069) (lf 1126029660020228204) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52231030431767) (lf 7895981166252251250712) (lf 52231030431767) (lf 52231030431767)) (node (lf 99135754527527676485861384) (lf 819749698637578284) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810593) (lf 1135043453995942008) (lf 1810593) (lf 1810593)) (node (lf 3375425) (lf 9224470989938833129480) (lf 3375425) (lf 3375425))) (node (node (lf 11879702671) (lf 7600770212876601507868) (lf 11879702671) (lf 11879702671)) (node (lf 131406606491791) (lf 9298086850338686091310) (lf 131406606491791) (lf 131406606491791)) (node (lf 61580100878382) (lf 141296773922830) (lf 61580100878382) (lf 61580100878382)) (node (lf 878300893047848976) (lf 945838390623027222) (lf 878300893047848976) (lf 878300893047848976)))) (node (node (node (lf 25290780835855) (lf 117660831432790) (lf 891820483057057828) (lf 25290780835855)) (node (lf 12752224443) (lf 7896017198347805163550) (lf 12752224443) (lf 12752224443)) (node (lf 135804653068499) (lf 981884782781349942) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440295481) (lf 141301337702450) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 100615985504407) (lf 7822320286348798918672) (lf 9076861041537218084932) (lf 100615985504407)) (node (lf 2105533) (lf 8043618178033072422952) (lf 2105533) (lf 2105533)) (node (lf 8389369885) (lf 9298122895628379537484) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 8781280757807751200776) (lf 2105473) (lf 2105473))) (node (node (lf 1319069) (lf 8043591147639215128600) (lf 1319069) (lf 1319069)) (node (lf 128107668906121) (lf 900814491930394668) (lf 128107668906121) (lf 128107668906121)) (node (lf 65978214719560) (lf 1157503178686709768) (lf 65978214719560) (lf 65978214719560)) (node (lf 3539279) (lf 882782497342259212) (lf 3539279) (lf 3539279))) (node (node (lf 11879702701) (lf 7527046286976412385308) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 6863008549512073887796) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695729) (lf 1157532866440626198) (lf 62129722695729) (lf 62129722695729)) (node (lf 878288799225069596) (lf 1071939182068645910) (lf 878288799225069596) (lf 878288799225069596))))) (node (node (node (node (lf 565261) (lf 954870333990141982) (lf 129749620244506) (lf 565261)) (node (lf 11363716799950966136882) (lf 9297996768450533867548) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 120410953375891) (lf 7896125296833490157620) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 141300532297754) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898505) (lf 6346382602065745772560) (lf 1108013059601661988) (lf 44531361898505)) (node (lf 16980091067) (lf 8043699237328807100446) (lf 16980091067) (lf 16980091067)) (node (lf 5973385241) (lf 9298086856935755857978) (lf 5973385241) (lf 5973385241)) (node (lf 69827243499579) (lf 1157562556342026308) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14563877015) (lf 1116971880881782800) (lf 14563877015) (lf 14563877015)) (node (lf 116561655931074) (lf 954855488435683368) (lf 116561655931074) (lf 116561655931074)) (node (lf 8523603999) (lf 1117005965742243918) (lf 8523603999) (lf 8523603999)) (node (lf 3375385) (lf 1125974681820807176) (lf 3375385) (lf 3375385))) (node (node (lf 12416524425) (lf 9298077831044803428376) (lf 12416524425) (lf 12416524425)) (node (lf 114912724033677) (lf 9298122878036193493036) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722466349) (lf 1157503178955145228) (lf 62129722466349) (lf 62129722466349)) (node (lf 3482023) (lf 78068681228302) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294652559497) (lf 1135014320159031342) (lf 1071965570347876378) (lf 900812294652559497)) (node (lf 8120639543) (lf 8855419025868775440412) (lf 8120639543) (lf 8120639543)) (node (lf 14832804051) (lf 8855419039062914973748) (lf 14832804051) (lf 14832804051)) (node (lf 139104664330421) (lf 3355738145) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161207443) (lf 7600770206279531741200) (lf 1126007667169984562) (lf 14161207443)) (node (lf 8523341871) (lf 9150666011339979096094) (lf 8523341871) (lf 8523341871)) (node (lf 6241869851) (lf 1116994970625966138) (lf 6241869851) (lf 6241869851)) (node (lf 68727732084797) (lf 1126015363751493665) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10478164998020239958028) (lf 7600770210677578252312) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729259987013) (lf 7600869300864496861228) (lf 57729259987013) (lf 57729259987013)) (node (lf 729121) (lf 9298276023513268551766) (lf 729121) (lf 729121)) (node (lf 3424553) (lf 1098953083654127624) (lf 3424553) (lf 3424553))) (node (node (lf 130304812884109) (lf 1080947481909264408) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302181903) (lf 9297996778346138517550) (lf 5302181903) (lf 5302181903)) (node (lf 1135039063399416012) (lf 1062926485121409036) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3359103) (lf 1125977980355772430) (lf 3359103) (lf 3359103)))) (node (node (node (lf 112710479126669) (lf 963880284506996808) (lf 1108019656671526938) (lf 112710479126669)) (node (lf 16711622809) (lf 9297933719155262193694) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 900819989488533558) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538359) (lf 134148203511841) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237015) (lf 8855220860888101011472) (lf 1108015258624950322) (lf 1237015)) (node (lf 466993) (lf 9150368779262130241576) (lf 466993) (lf 466993)) (node (lf 137453853442267) (lf 9298239987019668127816) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445872513899808129212) (lf 1126030756914511905) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614550765582) (lf 6862972505321892069400) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 110514274869385) (lf 7822257251347178405932) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105553) (lf 141300398063649) (lf 2105553) (lf 2105553)) (node (lf 3506497) (lf 675616911664529420) (lf 3506497) (lf 3506497))) (node (node (lf 1071961176731410574) (lf 8855148809891132719132) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1071978771065200782) (lf 9298113871936450363438) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 132507191861423) (lf 1157533965415399438) (lf 132507191861423) (lf 132507191861423)) (node (lf 963877532305375248) (lf 1098960780235325462) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 96216999387275) (lf 131954482593904) (lf 1107993268392067108) (lf 96216999387275)) (node (lf 16778756283) (lf 7822239229252087496734) (lf 16778756283) (lf 16778756283)) (node (lf 135804116164759) (lf 1116992771602710582) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950943288) (lf 141303619682354) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 118208171532435) (lf 8043699229632225706000) (lf 9076743949046417866822) (lf 118208171532435)) (node (lf 1450145) (lf 7822320299542938452008) (lf 1450145) (lf 1450145)) (node (lf 14832853149) (lf 981896877409255500) (lf 14832853149) (lf 14832853149)) (node (lf 1056881) (lf 7231763262812585050120) (lf 1056881) (lf 1056881))) (node (node (lf 3020234789) (lf 7896026202248525037592) (lf 3020234789) (lf 3020234789)) (node (lf 8560262142083443753096) (lf 8043699245025388494892) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803273) (lf 88519813054472) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473749) (lf 1071933684510392332) (lf 3473749) (lf 3473749))) (node (node (lf 11879686313) (lf 6862972507520915324956) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 7896026217641687826484) (lf 14027448465) (lf 14027448465)) (node (lf 111225898279995991998988336) (lf 1157555956185153558) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 878304192388087836) (lf 9002902903167637831702) (lf 878304192388087836) (lf 878304192388087836))))) (node (node (node (node (lf 22541666230281) (lf 878304193193394216) (lf 137447141163034) (lf 22541666230281)) (node (lf 65424633258007) (lf 7600977378459460927516) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929206032956583854226) (lf 7896134304032744914996) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329169461) (lf 141302814277658) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072136) (lf 7600761199080276983824) (lf 1108016358136594468) (lf 82209907429036952849072136)) (node (lf 12684992669) (lf 8855364983772758523934) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 9298113878533520130106) (lf 14564384981) (lf 14564384981)) (node (lf 139105067229371) (lf 1157554859894734918) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 50029859676187) (lf 6420169582758764707864) (lf 50029859676187) (lf 50029859676187)) (node (lf 47284235075655) (lf 981877086199955496) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967038159) (lf 9298122900026426048596) (lf 14967038159) (lf 14967038159)) (node (lf 3490073) (lf 945830694041714696) (lf 3490073) (lf 3490073))) (node (node (lf 3959808045) (lf 9298086838244058185752) (lf 3959808045) (lf 3959808045)) (node (lf 130305886822541) (lf 981879285223211052) (lf 130305886822541) (lf 130305886822541)) (node (lf 61579966644268) (lf 88520081489932) (lf 61579966644268) (lf 61579966644268)) (node (lf 3424633) (lf 1062927584632979470) (lf 3424633) (lf 3424633)))) (node (node (node (lf 3020038157) (lf 954870335466537012) (lf 1062964968028782618) (lf 3020038157)) (node (lf 3825541145) (lf 1080949680932519964) (lf 3825541145) (lf 3825541145)) (node (lf 14564368581) (lf 1116991672091082804) (lf 14564368581) (lf 14564368581)) (node (lf 1135041812513849524) (lf 108856349065249) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12147990675) (lf 9150296708473952649232) (lf 1071965570347876402) (lf 12147990675)) (node (lf 12819325087) (lf 1116979577463177246) (lf 12819325087) (lf 12819325087)) (node (lf 8255168603) (lf 918844283602698312) (lf 8255168603) (lf 8255168603)) (node (lf 114852675792889672658419804) (lf 1157555961688080488) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1302559) (lf 9297870665461944008728) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 9297969755648862617644) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827037) (lf 9298239996915272777818) (lf 1827037) (lf 1827037)) (node (lf 3359023) (lf 7748515291257270468616) (lf 3359023) (lf 3359023))) (node (node (lf 1062952877965025420) (lf 6198817663272125448220) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197523471) (lf 9150485876150976970798) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135039063399170220) (lf 1157560353560641548) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3473791) (lf 1062927584633176078) (lf 3473791) (lf 3473791)))) (node (node (node (lf 918820095555379338) (lf 963882483530252364) (lf 108856349179940) (lf 918820095555379338)) (node (lf 67624059232283) (lf 7822203200455068467230) (lf 67624059232283) (lf 67624059232283)) (node (lf 103366625961301253300994070) (lf 9298086854736732602422) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136356019716278) (lf 135247849357345) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 47832447049751) (lf 8043591143241168617488) (lf 8560181070686570725444) (lf 47832447049751)) (node (lf 96718788214909369626001440) (lf 810740300359565352) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 1135017065716875336) (lf 6241869901) (lf 6241869901)) (node (lf 69827243663455) (lf 1157560360539963508) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 999903581619609742) (lf 8043564126041450856472) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502125705) (lf 9297996777246626889772) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925315) (lf 141303082745889) (lf 1925315) (lf 1925315)) (node (lf 3424585) (lf 882782497342177292) (lf 3424585) (lf 3424585))) (node (node (lf 3288719377) (lf 6346436651858344083484) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 9298140893534214635566) (lf 5436465225) (lf 5436465225)) (node (lf 1080995317913600174) (lf 1157555955648282638) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 878287699444989976) (lf 882787994900398102) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 96217938911371) (lf 5756068777307456864272) (lf 1071965570347876388) (lf 96217938911371)) (node (lf 4094124077) (lf 7379535385880762466334) (lf 4094124077) (lf 4094124077)) (node (lf 135804116066455) (lf 9150485882748046737466) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 891820483057057825) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 963857191877664914) (lf 9150512881256066826256) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1614019) (lf 900812292907139112) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 9298276018015710412876) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 675614714251886600) (lf 3416479) (lf 3416479))) (node (node (lf 1425576) (lf 7600896311467144855576) (lf 1425576) (lf 1425576)) (node (lf 737356) (lf 918828890439909420) (lf 737356) (lf 737356)) (node (lf 136355549880520) (lf 1157533965012746248) (lf 136355549880520) (lf 136355549880520)) (node (lf 3391835) (lf 1062926485121548300) (lf 3391835) (lf 3391835))) (node (node (lf 16174686377) (lf 7600869292068403839004) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 7527109350565335220276) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107217) (lf 1157562553255018518) (lf 132507192107217) (lf 132507192107217)) (node (lf 954870333855924252) (lf 108856349065242) (lf 954870333855924252) (lf 954870333855924252)))))) (node (node (node (node (node (lf 1597579) (lf 107212853723164) (lf 134148203511834) (lf 1597579)) (node (lf 3892756531) (lf 7379535384781250838556) (lf 3892756531) (lf 3892756531)) (node (lf 49483795300435) (lf 837768495193604148) (lf 49483795300435) (lf 49483795300435)) (node (lf 9445818463007429755056) (lf 10804936730) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 927837190414786698) (lf 6641512492847125954576) (lf 1062964968028782628) (lf 927837190414786698)) (node (lf 8389107765) (lf 8043618172535514284062) (lf 8389107765) (lf 8389107765)) (node (lf 1777753) (lf 8043699252721969889338) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 1157540566109143108) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945346057) (lf 963849493550907408) (lf 48929945346057) (lf 48929945346057)) (node (lf 5167980613) (lf 918826691416653864) (lf 5167980613) (lf 5167980613)) (node (lf 8523604059) (lf 8855401038958056620110) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 891787497707880456) (lf 3383707) (lf 3383707))) (node (node (lf 57727649128457) (lf 837753102030815256) (lf 57727649128457) (lf 57727649128457)) (node (lf 6241755205) (lf 9298086849239174463532) (lf 6241755205) (lf 6241755205)) (node (lf 16040960235) (lf 1157555955245629448) (lf 16040960235) (lf 16040960235)) (node (lf 3490145) (lf 7748524300655548481548) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110511187435657) (lf 878304193461829676) (lf 1071964470836232218) (lf 110511187435657)) (node (lf 12819292311) (lf 918820094346887196) (lf 12819292311) (lf 12819292311)) (node (lf 64327135158341) (lf 7896161325630509187124) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320661) (lf 141303216979994) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 97316510998665) (lf 6198817656675055681552) (lf 891820483057057842) (lf 97316510998665)) (node (lf 4228341815) (lf 954849990877544478) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 8855419042361449857082) (lf 16711885013) (lf 16711885013)) (node (lf 1135045111048782010) (lf 1126008766681628705) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 49481915809819) (lf 9297861658262689251352) (lf 49481915809819) (lf 49481915809819)) (node (lf 118211393167559) (lf 7600842279266732589100) (lf 118211393167559) (lf 118211393167559)) (node (lf 778321) (lf 1117009264277127252) (lf 778321) (lf 778321)) (node (lf 3473693) (lf 1125974681820889096) (lf 3473693) (lf 3473693))) (node (node (lf 7315267629) (lf 954846692342661144) (lf 7315267629) (lf 7315267629)) (node (lf 8707854109071898083468) (lf 1135001672554086444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 882782497342234636) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375485) (lf 882783596853886990) (lf 3375485) (lf 3375485)))) (node (node (node (lf 86321394720907) (lf 1135014320695902262) (lf 1062977062656868378) (lf 86321394720907)) (node (lf 12416639129) (lf 8043537107742221467678) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 7896044233139708969014) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440148023) (lf 141301337702436) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295670937) (lf 6862963493724590800912) (lf 1062964968028782642) (lf 14295670937)) (node (lf 516153) (lf 8043555127638289121320) (lf 516153) (lf 516153)) (node (lf 8255135771) (lf 9150539933640156676168) (lf 8255135771) (lf 8255135771)) (node (lf 139105067245805) (lf 1157555961956515948) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 52231030431771) (lf 6715389545532692463640) (lf 52231030431771) (lf 52231030431771)) (node (lf 99135754527527676485877828) (lf 7600878308063751618604) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1810649) (lf 9298276037806919712880) (lf 1810649) (lf 1810649)) (node (lf 3506485) (lf 8560235080896750436360) (lf 3506485) (lf 3506485))) (node (node (lf 7449600047) (lf 6862900449926877265948) (lf 7449600047) (lf 7449600047)) (node (lf 131406606491847) (lf 8043708253324154880046) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826438094895) (lf 88520215707662) (lf 69826438094895) (lf 69826438094895)) (node (lf 878288798419763216) (lf 82466727739414) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 43432789811215) (lf 981901280086278228) (lf 134148203626532) (lf 43432789811215)) (node (lf 8254873651) (lf 783713205037154334) (lf 8254873651) (lf 8254873651)) (node (lf 135804250415303) (lf 9298122883533751631926) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393817) (lf 107762944606258) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 87421443301523) (lf 8043618164838932889616) (lf 9224317900536851087428) (lf 87421443301523)) (node (lf 1548473) (lf 7379535391378320605224) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 8043735291414593568844) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 630578717038575624) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270361) (lf 7527082313574408159256) (lf 270361) (lf 270361)) (node (lf 119310502109321) (lf 8043681230626878980140) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 141304022384673) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457357) (lf 1107962482066145292) (lf 3457357) (lf 3457357))) (node (node (lf 3288670225) (lf 756690507761254428) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 9298276001523035996206) (lf 5436448785) (lf 5436448785)) (node (lf 62129856913489) (lf 82465788272662) (lf 62129856913489) (lf 62129856913489)) (node (lf 918841536568459288) (lf 882787994900512790) (lf 918841536568459288) (lf 918841536568459288))))) (node (node (node (node (lf 303113) (lf 878304192522305566) (lf 108856349179930) (lf 303113)) (node (lf 64324987412517) (lf 8043618171436002656284) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 900818889976905780) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846348531) (lf 141300398063642) (lf 16846348531) (lf 16846348531))) (node (node (lf 26939175854093) (lf 9297843639466133225488) (lf 1126015363751493668) (lf 26939175854093)) (node (lf 12685107381) (lf 837756400565698590) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 918836587021303866) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979483) (lf 1157559257807093828) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10330573028833030774792) (lf 9298239956233342550032) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 117111747322053) (lf 927833890671411240) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 9150666037728258162766) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 1071931485487054856) (lf 3457297) (lf 3457297))) (node (node (lf 89464347826477860678565896) (lf 9298059816646293913624) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7315496973) (lf 9298113870836938735660) (lf 7315496973) (lf 7315496973)) (node (lf 1941613) (lf 1125988426656464904) (lf 1941613) (lf 1941613)) (node (lf 3408241) (lf 675618011847245838) (lf 3408241) (lf 3408241)))) (node (node (node (lf 109961364504713) (lf 981891932693938220) (lf 945864778902454298) (lf 109961364504713)) (node (lf 1515577) (lf 8043735265026314502172) (lf 1515577) (lf 1515577)) (node (lf 119311307530437) (lf 8043744285419708792884) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028053) (lf 141303753916442) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252833928) (lf 6862900443329807499280) (lf 1071964470836232242) (lf 7674638256168252833928)) (node (lf 4228309023) (lf 9150566932148176764958) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 9298239979323086733370) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1157555960211685458) (lf 2072701) (lf 2072701))) (node (node (lf 10478020867438799962124) (lf 6420178589958019465240) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 117661570228418) (lf 6862999537914772619308) (lf 117661570228418) (lf 117661570228418)) (node (lf 761889) (lf 9150666042126304673878) (lf 761889) (lf 761889)) (node (lf 3490079) (lf 1044909887320375304) (lf 3490079) (lf 3490079))) (node (node (lf 7315234829) (lf 9298140881439586730008) (lf 7315234829) (lf 7315234829)) (node (lf 5436465167) (lf 810743598894448686) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091565) (lf 945844441829752844) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473789) (lf 1062927584633061390) (lf 3473789) (lf 3473789)))) (node (node (node (lf 112710479093899) (lf 981891933633462330) (lf 1108015258624950298) (lf 112710479093899)) (node (lf 16711622837) (lf 7822194193255813709854) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907539) (lf 7896107283534492270646) (lf 65427317907539) (lf 65427317907539)) (node (lf 65978684325942) (lf 141303082745892) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 116560313385106) (lf 9297933711458680799248) (lf 1126015363751493682) (lf 116560313385106)) (node (lf 499769) (lf 7600842277067709333544) (lf 499769) (lf 499769)) (node (lf 1126021967399051474) (lf 963880279876485192) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 139104664527037) (lf 1157562559026380908) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 52231030431759) (lf 8043555118842196099096) (lf 52231030431759) (lf 52231030431759)) (node (lf 114912455614661) (lf 7379535393577343860780) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777873) (lf 88520082333708) (lf 1777873) (lf 1777873)) (node (lf 3408193) (lf 9224479997138087886856) (lf 3408193) (lf 3408193))) (node (node (lf 12819226767) (lf 7822131141761518780444) (lf 12819226767) (lf 12819226767)) (node (lf 1071978771065200838) (lf 927837189206294574) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 69276682272814) (lf 882794047180668942) (lf 69276682272814) (lf 69276682272814)) (node (lf 878304191582781456) (lf 1044917583901573142) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 42882966880271) (lf 1135026965952036954) (lf 945863679390810148) (lf 42882966880271)) (node (lf 137451705696443) (lf 8043591150937750011934) (lf 137451705696443) (lf 137451705696443)) (node (lf 122609976631447) (lf 9150666024534118629430) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528306077785) (lf 141302814277682) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 118208171548823) (lf 8043681215233716191248) (lf 9076897070334237114436) (lf 118208171548823)) (node (lf 1515697) (lf 9297996775047603634216) (lf 1515697) (lf 1515697)) (node (lf 14832853205) (lf 8855419052257054507084) (lf 14832853205) (lf 14832853205)) (node (lf 1056895) (lf 9224002615577585745928) (lf 1056895) (lf 1056895))) (node (node (lf 1319065) (lf 9297969744653746339864) (lf 1319065) (lf 1319065)) (node (lf 8560262142083443769540) (lf 7600977387255553949740) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 65978214719528) (lf 725162012505718792) (lf 65978214719528) (lf 65978214719528)) (node (lf 3375445) (lf 891789696731217932) (lf 3375445) (lf 3375445))) (node (node (lf 11879702697) (lf 8043555121041219354652) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 7379517383576880857140) (lf 14027448525) (lf 14027448525)) (node (lf 62129722499121) (lf 945838390623084566) (lf 62129722499121) (lf 62129722499121)) (node (lf 878297595318222876) (lf 1107967979624480790) (lf 878297595318222876) (lf 878297595318222876))))) (node (node (node (node (lf 565285) (lf 963877533244899358) (lf 130849266090010) (lf 565285)) (node (lf 11363716799950966136868) (lf 837755301054070812) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8929206034056162730178) (lf 8043699249423435006004) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867093) (lf 115459526115354) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361882121) (lf 6420169578360718196752) (lf 1126027458379579428) (lf 44531361882121)) (node (lf 12685058221) (lf 8855355976573503766558) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 927843786276061242) (lf 8120901705) (lf 8120901705)) (node (lf 68177976049722) (lf 1157540566243360838) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 12416393353) (lf 1134986279391297552) (lf 12416393353) (lf 12416393353)) (node (lf 116561924366530) (lf 8043744278822639026216) (lf 116561924366530) (lf 116561924366530)) (node (lf 14967070935) (lf 1135020364251758670) (lf 14967070935) (lf 14967070935)) (node (lf 3408153) (lf 74770146426888) (lf 3408153) (lf 3408153))) (node (node (lf 15637881001) (lf 918817895323631640) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323533) (lf 963864886713696300) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 675616912134291468) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506545) (lf 882783596853805070) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9597722763) (lf 878304193998700596) (lf 1098987168514752538) (lf 9597722763)) (node (lf 3825639465) (lf 9150566931048665137180) (lf 3825639465) (lf 3825639465)) (node (lf 134704470319301) (lf 9298140896832749518900) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982863572) (lf 8657453092) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10537345171) (lf 7822131135164449013776) (lf 945864778902454322) (lf 10537345171)) (node (lf 8523341855) (lf 9298239963929923944478) (lf 8523341855) (lf 8523341855)) (node (lf 67626206978075) (lf 1135009369135480890) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727731888189) (lf 1126015366369067090) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 12684861581) (lf 7822131139562495524888) (lf 12684861581) (lf 12684861581)) (node (lf 40136939708425) (lf 7822230229749414133804) (lf 40136939708425) (lf 40136939708425)) (node (lf 1056849) (lf 1117010363788755030) (lf 1056849) (lf 1056849)) (node (lf 3506473) (lf 1107960283043086344) (lf 3506473) (lf 3506473))) (node (node (lf 103365905588364) (lf 9298275989428408090648) (lf 103365905588364) (lf 103365905588364)) (node (lf 7449862223) (lf 837765196658720814) (lf 7449862223) (lf 7449862223)) (node (lf 1135039063399415980) (lf 1157554856002420748) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3383707) (lf 882783596854001678) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112711552868493) (lf 1135017070347386952) (lf 1126034055449444378) (lf 112711552868493)) (node (lf 1531963) (lf 774706005782396958) (lf 1531963) (lf 1531963)) (node (lf 65427317907479) (lf 9298077847537477845046) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775308983) (lf 134151224066084) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30238650343447) (lf 9150368766067990708240) (lf 1108016358136594482) (lf 30238650343447)) (node (lf 466977) (lf 7379508369780556333096) (lf 466977) (lf 466977)) (node (lf 137453719216338) (lf 1080973870188331080) (lf 137453719216338) (lf 137453719216338)) (node (lf 9445872510601273245884) (lf 1126030759531855982) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 122606218043535) (lf 7379481339386699038744) (lf 122606218043535) (lf 122606218043535)) (node (lf 128107132035271) (lf 7896044227642150830124) (lf 128107132035271) (lf 128107132035271)) (node (lf 1712289) (lf 141300532297761) (lf 1712289) (lf 1712289)) (node (lf 3522881) (lf 675616913275142156) (lf 3522881) (lf 3522881))) (node (node (lf 1450033) (lf 9150296715071022415900) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 954858786970566702) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407411798191) (lf 1157540562485264398) (lf 131407411798191) (lf 131407411798191)) (node (lf 981891930814890000) (lf 1107967979624284182) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 96217938927759) (lf 1135043458626453624) (lf 1126007667169984548) (lf 96217938927759)) (node (lf 16778772667) (lf 8043600158137004769310) (lf 16778772667) (lf 16778772667)) (node (lf 135804653068487) (lf 1135007170112225334) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445950812216) (lf 135247849472033) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118209782145171) (lf 918813497277120528) (lf 9224317901636362715206) (lf 118209782145171)) (node (lf 2105521) (lf 7896107275837910876200) (lf 2105521) (lf 2105521)) (node (lf 14832804045) (lf 9150666036628746534988) (lf 14832804045) (lf 14832804045)) (node (lf 2105597) (lf 7305550239107557474312) (lf 2105597) (lf 2105597))) (node (node (lf 3557138469) (lf 8043600154838469885976) (lf 3557138469) (lf 3557138469)) (node (lf 6107553869) (lf 8855355984270085161004) (lf 6107553869) (lf 6107553869)) (node (lf 136905372803241) (lf 74775447945224) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539285) (lf 882782497342373900) (lf 3539285) (lf 3539285))) (node (node (lf 11879686289) (lf 8043564128240474112028) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 9297978767246163886132) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991730552880) (lf 1157559254720086038) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 900827138327379996) (lf 9224263832052555104278) (lf 900827138327379996) (lf 900827138327379996))))) (node (node (node (node (lf 40133852274697) (lf 900827139132686376) (lf 891820483057057818) (lf 40133852274697)) (node (lf 11437512784544570728498) (lf 7822338307344378200092) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 8929206034056095482002) (lf 8043708256622689763380) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68177774944340) (lf 129753177489434) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 82209907429036952849055752) (lf 7822122127965194256400) (lf 1126030756914511908) (lf 82209907429036952849055752)) (node (lf 16980091053) (lf 9298086841542593069086) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 954865384040333370) (lf 14564384969) (lf 14564384969)) (node (lf 138005018534075) (lf 1157555959406379078) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 50031738724379) (lf 6862891440528599253016) (lf 50031738724379) (lf 50031738724379)) (node (lf 47284235075655) (lf 1080956278002286632) (lf 47284235075655) (lf 47284235075655)) (node (lf 14967038111) (lf 963886876946251860) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 1044909887320260616) (lf 3522841) (lf 3522841))) (node (node (lf 376876) (lf 927825094578389016) (lf 376876) (lf 376876)) (node (lf 130306960629901) (lf 9150666019036560490540) (lf 130306960629901) (lf 130306960629901)) (node (lf 68177036410924) (lf 141296639623180) (lf 68177036410924) (lf 68177036410924)) (node (lf 3449251) (lf 1071934784021938190) (lf 3449251) (lf 3449251)))) (node (node (node (lf 24740957921293) (lf 981891933230809140) (lf 1071972167417741338) (lf 24740957921293)) (node (lf 8120639529) (lf 1116978477951549468) (lf 8120639529) (lf 8120639529)) (node (lf 16443449557) (lf 1135006070600597556) (lf 16443449557) (lf 16443449557)) (node (lf 1135043461982617780) (lf 108860308766756) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14295474323) (lf 9297870661063897497616) (lf 1098987168514752562) (lf 14295474323)) (node (lf 12819292335) (lf 1134993975972691998) (lf 12819292335) (lf 12819292335)) (node (lf 6376087579) (lf 8855365006862502707272) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658419772) (lf 1157559260223012968) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 17044242358287) (lf 711652312464211992) (lf 17044242358287) (lf 17044242358287)) (node (lf 57729796874309) (lf 810742499382820908) (lf 57729796874309) (lf 57729796874309)) (node (lf 1827033) (lf 1080983765792981082) (lf 1827033) (lf 1827033)) (node (lf 3457327) (lf 8560172030501967134728) (lf 3457327) (lf 3457327))) (node (node (lf 129754989961356) (lf 6346391615862070296604) (lf 129754989961356) (lf 129754989961356)) (node (lf 61029271330831) (lf 900815591442022446) (lf 61029271330831) (lf 61029271330831)) (node (lf 1957999) (lf 1125988426924900364) (lf 1957999) (lf 1957999)) (node (lf 3506559) (lf 1125977980355887118) (lf 3506559) (lf 3506559)))) (node (node (node (lf 918828891648401546) (lf 981896882039767116) (lf 115454224252964) (lf 918828891648401546)) (node (lf 4228341811) (lf 8043564129339985739806) (lf 4228341811) (lf 4228341811)) (node (lf 103367511432038939215151126) (lf 927841587252805686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136356019486902) (lf 141303753916452) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 29688827412503) (lf 810727106220032016) (lf 8781541999571487998020) (lf 29688827412503)) (node (lf 1564861) (lf 6863008542915004121128) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 8855365009061525962828) (lf 8389369947) (lf 8389369947)) (node (lf 69826975227999) (lf 1157562559563251828) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8191210140627843072142) (lf 9297942723055982067736) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595147913) (lf 837764097147093036) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990851) (lf 141303216980001) (lf 1990851) (lf 1990851)) (node (lf 3457353) (lf 891789696731136012) (lf 3457353) (lf 3457353))) (node (node (lf 7583703087) (lf 6862945485923151052828) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 981880384734838830) (lf 7583965263) (lf 7583965263)) (node (lf 131957436039342) (lf 1157559254183215118) (lf 131957436039342) (lf 131957436039342)) (node (lf 878288798956634136) (lf 891795194289356822) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 113810124955787) (lf 5829855753602429288464) (lf 1098987168514752548) (lf 113810124955787)) (node (lf 4094124061) (lf 7527109338470707314718) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571270) (lf 9298059835337991585850) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554777) (lf 891820487016497220) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 963870386017198226) (lf 927820696531877904) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1630403) (lf 7600977385056530694184) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 1117004866230616140) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 7305586267904576503816) (lf 3449251) (lf 3449251))) (node (node (lf 1491112) (lf 7896044216647034552344) (lf 1491112) (lf 1491112)) (node (lf 737358) (lf 7822347323339725979692) (lf 737358) (lf 737358)) (node (lf 136355549880488) (lf 1157540562082611208) (lf 136355549880488) (lf 136355549880488)) (node (lf 3375457) (lf 1071933684510507020) (lf 3375457) (lf 3375457))) (node (node (lf 16174686353) (lf 8043591149838238384156) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 7600896326860307644468) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074449) (lf 2416189466) (lf 132507192074449) (lf 132507192074449)) (node (lf 963877533110681628) (lf 115454224138266) (lf 963877533110681628) (lf 963877533110681628)))))) (node (node (node (node (node (lf 1597587) (lf 878294296917508126) (lf 135247849357338) (lf 1597587)) (node (lf 1482805) (lf 7527109337371195686940) (lf 1482805) (lf 1482805)) (node (lf 5772050515) (lf 7896107282434980642868) (lf 5772050515) (lf 5772050515)) (node (lf 16577896691) (lf 17247387674) (lf 16577896691) (lf 16577896691))) (node (node (lf 927837191354318991) (lf 6862873421732043227152) (lf 1071972167417741348) (lf 927837191354318991)) (node (lf 4094009373) (lf 8855274911780210950174) (lf 4094009373) (lf 4094009373)) (node (lf 5973401685) (lf 8855355991966666555450) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302006923448) (lf 1157552660737228868) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330428900450345598984) (lf 9298140877041540218896) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 5704851525) (lf 8043708250025619996712) (lf 5704851525) (lf 5704851525)) (node (lf 6376087583) (lf 9298122896727891165262) (lf 6376087583) (lf 6376087583)) (node (lf 3375377) (lf 945830694041632776) (lf 3375377) (lf 3375377))) (node (node (lf 57728185999369) (lf 7822320290746845429784) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315497029) (lf 927836089694666796) (lf 7315497029) (lf 7315497029)) (node (lf 16846266603) (lf 1098966828892192776) (lf 16846266603) (lf 16846266603)) (node (lf 3514795) (lf 8781596011980690964492) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261177481) (lf 900827139401121836) (lf 1098986069003108378) (lf 110512261177481)) (node (lf 16577454263) (lf 8043708243428550230044) (lf 16577454263) (lf 16577454263)) (node (lf 12544200349672429731908) (lf 8043735278220454035508) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104664576213) (lf 134151224066074) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697043081) (lf 6346391609265000529936) (lf 945863679390810162) (lf 114908697043081)) (node (lf 4228341807) (lf 8043744273325080887326) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 9150566947541339553850) (lf 16711885001) (lf 16711885001)) (node (lf 1135045110511911098) (lf 1157562556476244038) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1286173) (lf 702645113209454616) (lf 1286173) (lf 1286173)) (node (lf 963883583378350274) (lf 8855220876281263800364) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778273) (lf 1135023662786642004) (lf 778273) (lf 778273)) (node (lf 3490077) (lf 882780298319118344) (lf 3490077) (lf 3490077))) (node (node (lf 3020201997) (lf 8043744270026546003992) (lf 3020201997) (lf 3020201997)) (node (lf 1695823) (lf 7896017207143898185774) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 882794047046451212) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391869) (lf 891790796242845710) (lf 3391869) (lf 3391869)))) (node (node (node (lf 95117487743115) (lf 107214598553654) (lf 1071984262045827098) (lf 95117487743115)) (node (lf 16711622839) (lf 6862963501421172195358) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 8043618185729653817398) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 127550328438817) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295670941) (lf 7527046280379342618640) (lf 1071972167417741362) (lf 14295670941)) (node (lf 516145) (lf 9150359772062875484200) (lf 516145) (lf 516145)) (node (lf 104576584825608357357961242) (lf 9298113886230101524552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 1157559260491448428) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 34636696838159) (lf 6862963498122637312024) (lf 34636696838159) (lf 34636696838159)) (node (lf 99135164195684672269221896) (lf 7822239236948668891180) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1810641) (lf 1117024657439916144) (lf 1810641) (lf 1810641)) (node (lf 3424567) (lf 8781596009781667708936) (lf 3424567) (lf 3424567))) (node (node (lf 7449468943) (lf 7379409283991684235292) (lf 7449468943) (lf 7449468943)) (node (lf 122609439662223) (lf 8855364992568851546158) (lf 122609439662223) (lf 122609439662223)) (node (lf 69276749652046) (lf 141296773840910) (lf 69276749652046) (lf 69276749652046)) (node (lf 878294295977984016) (lf 882787994900316182) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 43433863553039) (lf 1135023667417153620) (lf 135247849472036) (lf 43433863553039)) (node (lf 67623924949019) (lf 6715425577628246376478) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311441649815) (lf 963870384271835190) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440393785) (lf 141300398063666) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 100615582834835) (lf 9297996761853464100880) (lf 8781695121958818873412) (lf 100615582834835)) (node (lf 1548465) (lf 7527109343968265453608) (lf 1548465) (lf 1548465)) (node (lf 8389369933) (lf 9298113888429124780108) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 630578717978099720) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270353) (lf 7822230218754297856024) (lf 270353) (lf 270353)) (node (lf 128106595131529) (lf 9150485875051465343020) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 137449759055994) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490125) (lf 1125976880844062732) (lf 3490125) (lf 3490125))) (node (node (lf 7583703081) (lf 6641602571436743295004) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 1116988373556199470) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913457) (lf 141297310793750) (lf 62129856913457) (lf 62129856913457)) (node (lf 927848735823216664) (lf 891795194289471510) (lf 927848735823216664) (lf 927848735823216664))))) (node (node (node (node (lf 565257) (lf 900827138461597726) (lf 115454224252954) (lf 565257)) (node (lf 64325524299813) (lf 8855274910680699322396) (lf 64325524299813) (lf 64325524299813)) (node (lf 118211795902611) (lf 7600977391653600460852) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 108856349040666) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898509) (lf 684626316653428752) (lf 1071984262045827108) (lf 44531361898509)) (node (lf 12685107373) (lf 8043681222930297585694) (lf 12685107373) (lf 12685107373)) (node (lf 5973385289) (lf 8043708259921224646714) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979451) (lf 1107993268392067105) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10268893321) (lf 1080943083862753296) (lf 10268893321) (lf 10268893321)) (node (lf 954875284611965122) (lf 7896161319033439420456) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604047) (lf 9298239990318203011150) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 1098953083653931016) (lf 3490065) (lf 3490065))) (node (node (lf 11879653513) (lf 900803496814116888) (lf 11879653513) (lf 11879653513)) (node (lf 59928551661581) (lf 954857687458938924) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1157562552315494408) (lf 68727060930637) (lf 68727060930637)) (node (lf 3441009) (lf 7231799294908138962958) (lf 3441009) (lf 3441009)))) (node (node (node (lf 109962438246537) (lf 900827139535339566) (lf 1044943972181000218) (lf 109962438246537)) (node (lf 3825655861) (lf 954848891365916700) (lf 3825655861) (lf 3825655861)) (node (lf 14564368595) (lf 9298122882434240004148) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028021) (lf 137449758998554) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1237139) (lf 7379409277394614468624) (lf 1098986069003108402) (lf 1237139)) (node (lf 8523341879) (lf 9298140884738121613342) (lf 8523341879) (lf 8523341879)) (node (lf 6241869907) (lf 1080966173606936634) (lf 6241869907) (lf 6241869907)) (node (lf 68727732084845) (lf 1157559258746617938) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478164998020239958042) (lf 6641539518842936737816) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1646665) (lf 7379508371979579588652) (lf 1646665) (lf 1646665)) (node (lf 729169) (lf 9298239994716249522262) (lf 729169) (lf 729169)) (node (lf 3375401) (lf 1062924286098292744) (lf 3375401) (lf 3375401))) (node (node (lf 90673421238059478307602444) (lf 981868290106933272) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989319) (lf 7600896323561772761134) (lf 6375989319) (lf 6375989319)) (node (lf 132507057627309) (lf 1157540562351046668) (lf 132507057627309) (lf 132507057627309)) (node (lf 3506557) (lf 1071934784022020110) (lf 3506557) (lf 3506557)))) (node (node (node (lf 112711552835723) (lf 1135014320964337722) (lf 1108016358136594458) (lf 112711552835723)) (node (lf 12416524441) (lf 8043555122140730982430) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 8043681236124437119030) (lf 65426781003847) (lf 65426781003847)) (node (lf 69277219209270) (lf 130852689133604) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 116560313417874) (lf 774698309201002512) (lf 1126027458379579442) (lf 116560313417874)) (node (lf 499761) (lf 8043564134837543878696) (lf 499761) (lf 499761)) (node (lf 122060556427474) (lf 981894678385999944) (lf 122060556427474) (lf 122060556427474)) (node (lf 9445872513900345131196) (lf 1157559260625666158) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86441664369572614550798358) (lf 9297933715856727310360) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 119310502125765) (lf 7527109346167288709164) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105561) (lf 141296773898254) (lf 2105561) (lf 2105561)) (node (lf 3440961) (lf 639588115316588556) (lf 3440961) (lf 3440961))) (node (node (lf 16040583343) (lf 7895918118056491204636) (lf 16040583343) (lf 16040583343)) (node (lf 999913480378695822) (lf 7896161322331974303790) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 132507192090831) (lf 1157532865903755278) (lf 132507192090831) (lf 132507192090831)) (node (lf 900827137522073616) (lf 1062931982679490582) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 42884040736783) (lf 119859854688346) (lf 1044942872669356068) (lf 42884040736783)) (node (lf 137451705696443) (lf 810734802801426462) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116164807) (lf 1080963974583681078) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 141303082745906) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 118209782161559) (lf 9150485859658302554128) (lf 9224480030123436720196) (lf 118209782161559)) (node (lf 1515681) (lf 837761898123837480) (lf 1515681) (lf 1515681)) (node (lf 14832853197) (lf 9150566957436944203852) (lf 14832853197) (lf 14832853197)) (node (lf 1056893) (lf 639585916293333000) (lf 1056893) (lf 1056893))) (node (node (lf 1319057) (lf 810731504266543128) (lf 1319057) (lf 1319057)) (node (lf 7969930299079227113608) (lf 7822338316140471222316) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 61579698176040) (lf 1157507576733286408) (lf 61579698176040) (lf 61579698176040)) (node (lf 3391829) (lf 945832893064970252) (lf 3391829) (lf 3391829))) (node (node (lf 11879702673) (lf 9297933718055750565916) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 7527091336166825705524) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991999184976) (lf 1157552657650221078) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 878300893853155356) (lf 1125982378402398230) (lf 878300893853155356) (lf 878300893853155356))))) (node (node (node (node (lf 1122313) (lf 981891931754414110) (lf 134148203626522) (lf 1122313)) (node (lf 134153036562613) (lf 8043681221830785957916) (lf 134153036562613) (lf 134153036562613)) (node (lf 8043744303020015894674) (lf 9298077846437966217268) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867061) (lf 141301337702426) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44533509398537) (lf 6862891436130552741904) (lf 1071986461069115428) (lf 44533509398537)) (node (lf 12685058205) (lf 9298077834343338311710) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 7896161328929044070458) (lf 5973286937) (lf 5973286937)) (node (lf 69277487677498) (lf 1157552660871446598) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 7969822190145161576584) (lf 5829873772398985314328) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1630279) (lf 963862687690440744) (lf 1630279) (lf 1630279)) (node (lf 14967070927) (lf 8043744303011894837332) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 882780298319003656) (lf 3424537) (lf 3424537))) (node (node (lf 15637749897) (lf 7822347312344609701912) (lf 15637749897) (lf 15637749897)) (node (lf 130306960629957) (lf 8855419034664868462636) (lf 130306960629957) (lf 130306960629957)) (node (lf 68177238007884) (lf 1157507577001721868) (lf 68177238007884) (lf 68177238007884)) (node (lf 3539313) (lf 891790796242763790) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9530605707) (lf 900827139937992756) (lf 1107994367903711258) (lf 9530605707)) (node (lf 3825639449) (lf 9298140883638609985564) (lf 3825639449) (lf 3825639449)) (node (lf 14295916741) (lf 981883683269722164) (lf 14295916741) (lf 14295916741)) (node (lf 1135043461982863540) (lf 107756703219745) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12147957907) (lf 8043492064049366286352) (lf 1044943972181000242) (lf 12147957907)) (node (lf 12819325111) (lf 1080950780444147742) (lf 12819325111) (lf 12819325111)) (node (lf 6376087635) (lf 8855355999663247949896) (lf 6376087635) (lf 6376087635)) (node (lf 68727329366109) (lf 1157562557281550418) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832345229) (lf 7895918115857467949080) (lf 14832345229) (lf 14832345229)) (node (lf 57729796874311) (lf 7896017206044386557996) (lf 57729796874311) (lf 57729796874311)) (node (lf 663585) (lf 1135024762298269782) (lf 663585) (lf 663585)) (node (lf 3522857) (lf 1125974681821003784) (lf 3522857) (lf 3522857))) (node (node (lf 129754989985965) (lf 1116976278928293912) (lf 129754989985965) (lf 129754989985965)) (node (lf 6375989263) (lf 7600959373956556062766) (lf 6375989263) (lf 6375989263)) (node (lf 1080994218401956012) (lf 1157555955514064908) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3408255) (lf 891790796242960398) (lf 3408255) (lf 3408255)))) (node (node (node (lf 112711552966797) (lf 109964250038344) (lf 1126035154961088538) (lf 112711552966797)) (node (lf 4094124059) (lf 6862972508620426952734) (lf 4094124059) (lf 4094124059)) (node (lf 65426780905495) (lf 918834387998048310) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 134149076582436) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836387863) (lf 9297942718657935556624) (lf 1126030756914511922) (lf 47830836387863)) (node (lf 1056825) (lf 7527082322370501181480) (lf 1056825) (lf 1056825)) (node (lf 137453853434066) (lf 9298276015816687157320) (lf 137453853434066) (lf 137453853434066)) (node (lf 69827243729007) (lf 1157562559160598638) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 855771900802154638) (lf 7600842268271616311320) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 114912455614601) (lf 8043618180232095678508) (lf 114912455614601) (lf 114912455614601)) (node (lf 9445732885817342951584) (lf 141301337702433) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3547567) (lf 76968230076428) (lf 3547567) (lf 3547567))) (node (node (lf 3288719405) (lf 9297870667660967264284) (lf 3288719405) (lf 3288719405)) (node (lf 1071978770998018190) (lf 9298122879135705120814) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 131957436268750) (lf 1157552657113350158) (lf 131957436268750) (lf 131957436268750)) (node (lf 1135014318145765392) (lf 1125982378402201622) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 113810124972175) (lf 136352529105016) (lf 945864778902454308) (lf 113810124972175)) (node (lf 1548349) (lf 9297978755151535980574) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 7896107285733515526202) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955258445145505848) (lf 141303753916466) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118209782210711) (lf 8043708236831480463376) (lf 8781695123058330501190) (lf 118209782210711)) (node (lf 2105505) (lf 8043681228427855724584) (lf 2105505) (lf 2105505)) (node (lf 16980353237) (lf 9298239989218691383372) (lf 16980353237) (lf 16980353237)) (node (lf 2105593) (lf 675614712641273864) (lf 2105593) (lf 2105593))) (node (node (lf 28590255439909) (lf 9297978751853001097240) (lf 28590255439909) (lf 28590255439909)) (node (lf 6040436812) (lf 9150503889449974857772) (lf 6040436812) (lf 6040436812)) (node (lf 132506789159081) (lf 141296371269640) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359063) (lf 891789696731332620) (lf 3359063) (lf 3359063))) (node (node (lf 16174686381) (lf 6862999529118679597084) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 819754096684089396) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279994892218925104) (lf 1157560354231730198) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 918841536836894748) (lf 3355738138) (lf 918841536836894748) (lf 918841536836894748))))) (node (node (node (node (lf 40134926016521) (lf 918841537642201128) (lf 945863679390810138) (lf 40134926016521)) (node (lf 11437512784544570728470) (lf 8043699236229295472668) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1744981) (lf 8855364995867386429492) (lf 1744981) (lf 1744981)) (node (lf 65978550091828) (lf 141303082745882) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 79724190736521) (lf 7895909104260166680592) (lf 1108019656671526948) (lf 79724190736521)) (node (lf 16980091037) (lf 927828393113272350) (lf 16980091037) (lf 16980091037)) (node (lf 16711885015) (lf 8043744288718243676218) (lf 16711885015) (lf 16711885015)) (node (lf 138004481663163) (lf 1098987168514752545) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 50031738740763) (lf 7526974227183351070744) (lf 50031738740763) (lf 50031738740763)) (node (lf 5235081287) (lf 1134999473530830888) (lf 5235081287) (lf 5235081287)) (node (lf 14966972575) (lf 9298140914424935563348) (lf 14966972575) (lf 14966972575)) (node (lf 3375389) (lf 1062924286098178056) (lf 3375389) (lf 3375389))) (node (node (lf 475180) (lf 7896161310237346398232) (lf 475180) (lf 475180)) (node (lf 1062970472298815684) (lf 1080958477025542188) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 139104396091627) (lf 76968230133772) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473785) (lf 1107963581577773070) (lf 3473785) (lf 3473785)))) (node (node (node (lf 42333143965709) (lf 1135014320561684532) (lf 1098993765584617498) (lf 42333143965709)) (node (lf 8120639513) (lf 1134992876461064220) (lf 8120639513) (lf 8120639513)) (node (lf 14832804037) (lf 7379535399074901999670) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 141300532297764) (lf 2023543) (lf 2023543))) (node (node (lf 14295670931) (lf 711647914417700880) (lf 1107994367903711282) (lf 14295670931)) (node (lf 12819292319) (lf 7527046293573482151976) (lf 12819292319) (lf 12819292319)) (node (lf 8255135827) (lf 9150512912042392404040) (lf 8255135827) (lf 8255135827)) (node (lf 114852675792889672658288700) (lf 1157560359734657128) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636696870935) (lf 6715371531134182948888) (lf 34636696870935) (lf 34636696870935)) (node (lf 44535120437257) (lf 6863008545114027376684) (lf 44535120437257) (lf 44535120437257)) (node (lf 1827025) (lf 9298276025712291807322) (lf 1827025) (lf 1827025)) (node (lf 3522863) (lf 8781532959386884407304) (lf 3522863) (lf 3522863))) (node (node (lf 1062952877965025420) (lf 6420178592157042720796) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100949364644900102929432590) (lf 7600977388355065577518) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 1157562552583929868) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539327) (lf 8781532962685419290638) (lf 3539327) (lf 3539327)))) (node (node (node (lf 918828892453732493) (lf 1135019269370642508) (lf 127550328553508) (lf 918828892453732493)) (node (lf 4228341787) (lf 8855220868584682405918) (lf 4228341787) (lf 4228341787)) (node (lf 103367511432038939215052822) (lf 7896161326730020814902) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805928128694) (lf 137447141048353) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 47281013456919) (lf 819734305474789392) (lf 9224263857341322543172) (lf 47281013456919)) (node (lf 1564849) (lf 7379517376979811090472) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 9298086866831360507980) (lf 6241869853) (lf 6241869853)) (node (lf 69826975227967) (lf 1126035157578367094) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1318945) (lf 6715425574329711493144) (lf 1318945) (lf 1318945)) (node (lf 128107132035269) (lf 7527172396562072010796) (lf 128107132035269) (lf 128107132035269)) (node (lf 16242262210) (lf 141303619682337) (lf 16242262210) (lf 16242262210)) (node (lf 3490121) (lf 945832893064888332) (lf 3490121) (lf 3490121))) (node (node (lf 3288703017) (lf 7527028272577902870556) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 9150666020136072118318) (lf 5436465169) (lf 5436465169)) (node (lf 131407344681134) (lf 1157560353694859278) (lf 131407344681134) (lf 131407344681134)) (node (lf 878296495538143256) (lf 945838390623109142) (lf 878296495538143256) (lf 878296495538143256)))) (node (node (node (lf 113811198697611) (lf 6198790635077291409424) (lf 1107994367903711268) (lf 113811198697611)) (node (lf 8389107771) (lf 7600896314765679738910) (lf 8389107771) (lf 8389107771)) (node (lf 8191327264458147414166) (lf 900822188511789114) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641238745) (lf 1157533969039278148) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 963870386419859607) (lf 7896161305839299887120) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1728707) (lf 7822338313941447966760) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 1135019264740130892) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 74769206820872) (lf 3482023) (lf 3482023))) (node (node (lf 1491118) (lf 8043618169236979400728) (lf 1491118) (lf 1491118)) (node (lf 1679437) (lf 7896134299634698403884) (lf 1679437) (lf 1679437)) (node (lf 131957033337000) (lf 1157552656710696968) (lf 131957033337000) (lf 131957033337000)) (node (lf 3408225) (lf 1107962482066341900) (lf 3408225) (lf 3408225))) (node (node (lf 32439284441139) (lf 6863008536317934354460) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948497) (lf 7896044232040197341236) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107210014928) (lf 10804822042) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 981891931620196380) (lf 127550328438810) (lf 981891931620196380) (lf 981891931620196380)))))) (node (node (node (node (node (lf 13020315786) (lf 878296495940796446) (lf 137447141048346) (lf 13020315786)) (node (lf 31339638579237) (lf 7600896313666168111132) (lf 31339638579237) (lf 31339638579237)) (node (lf 6040485971) (lf 8043681235024925491252) (lf 6040485971) (lf 6040485971)) (node (lf 16846332147) (lf 107756703195162) (lf 16846332147) (lf 16846332147))) (node (node (lf 927837191354310794) (lf 7600743184681767469072) (lf 1098993765584617508) (lf 927837191354310794)) (node (lf 8389107757) (lf 9150422816960100646942) (lf 8389107757) (lf 8389107757)) (node (lf 5973401673) (lf 9150503897146556252218) (lf 5973401673) (lf 5973401673)) (node (lf 9445854496202495295672) (lf 1157554859760517188) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10330573028833030774806) (lf 981863892060422160) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 5704884293) (lf 8855364989270316662824) (lf 5704884293) (lf 5704884293)) (node (lf 6376054863) (lf 9298140911126400680014) (lf 6376054863) (lf 6376054863)) (node (lf 3408145) (lf 1044909887320178696) (lf 3408145) (lf 3408145))) (node (node (lf 10920724719606218129416) (lf 7896107267041817853976) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 5167947789) (lf 7896161321232462676012) (lf 5167947789) (lf 5167947789)) (node (lf 16846282987) (lf 1157559253780561928) (lf 16846282987) (lf 16846282987)) (node (lf 3539297) (lf 9224317869750525509644) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110512261243017) (lf 918841537910636588) (lf 1107993268392067098) (lf 110512261243017)) (node (lf 16577388695) (lf 927827293601644572) (lf 16577388695) (lf 16577388695)) (node (lf 12544308438262711230546) (lf 9298113875234985246772) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664576181) (lf 141303619682330) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674638256168252850316) (lf 6420178585559972954128) (lf 1044942872669356082) (lf 7674638256168252850316)) (node (lf 4228341791) (lf 9298122870339612098590) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 9298140900131284402234) (lf 14564270233) (lf 14564270233)) (node (lf 9298289549712696230074) (lf 1157552661676752978) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537051025421) (lf 6198817661073102192664) (lf 33537051025421) (lf 33537051025421)) (node (lf 113263121064130) (lf 9297942734051098345516) (lf 113263121064130) (lf 113263121064130)) (node (lf 761945) (lf 9298140915524447191126) (lf 761945) (lf 761945)) (node (lf 3359007) (lf 891787497708077064) (lf 3359007) (lf 3359007))) (node (node (lf 7315234853) (lf 9298122867041077215256) (lf 7315234853) (lf 7315234853)) (node (lf 5436465223) (lf 8043591159733843034158) (lf 5436465223) (lf 5436465223)) (node (lf 130307900154029) (lf 1157532865769537548) (lf 130307900154029) (lf 130307900154029)) (node (lf 3416479) (lf 945833992576598030) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112709673787531) (lf 900827140340645946) (lf 1071986461069115418) (lf 112709673787531)) (node (lf 12416622761) (lf 7379472335485979164702) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254355) (lf 837769594705231926) (lf 65426915254355) (lf 65426915254355)) (node (lf 69277286588502) (lf 141302814277668) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 98966516727954) (lf 7822194185559232315408) (lf 1098993765584617522) (lf 98966516727954)) (node (lf 516129) (lf 7379481348182792060968) (lf 516129) (lf 516129)) (node (lf 138003542139091) (lf 954873080621727816) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180221) (lf 1157560360003092588) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52228882882575) (lf 7822194189957278826520) (lf 52228882882575) (lf 52228882882575)) (node (lf 99135754527527676485877768) (lf 8043600165833586163756) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105565) (lf 1135039055949430896) (lf 2105565) (lf 2105565)) (node (lf 3522871) (lf 8781695088973470040072) (lf 3522871) (lf 3522871))) (node (node (lf 11142328850567662002190) (lf 7526983236581629083676) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131405532684431) (lf 9150512897748741242926) (lf 131405532684431) (lf 131405532684431)) (node (lf 69276749652014) (lf 78067741761550) (lf 69276749652014) (lf 69276749652014)) (node (lf 878296495001272336) (lf 891795194289274902) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 43433863667727) (lf 1135024766928781398) (lf 137447141163044) (lf 43433863667727)) (node (lf 8254873627) (lf 6862999530218191224862) (lf 8254873627) (lf 8254873627)) (node (lf 122609976631495) (lf 9298140897932261146678) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440295513) (lf 115454224252961) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 118207768879251) (lf 837748703984304144) (lf 9224416979728653418564) (lf 118207768879251)) (node (lf 1548449) (lf 7600896320263237877800) (lf 1548449) (lf 1548449)) (node (lf 6241755165) (lf 954875279644983372) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711701987074490430) (lf 7305541231908302716936) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319071) (lf 7896017195049270280216) (lf 1319071) (lf 1319071)) (node (lf 128107132035209) (lf 9298059827641410191404) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 1157502079175065608) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359055) (lf 76969169682444) (lf 3359055) (lf 3359055))) (node (node (lf 7583703057) (lf 6862963500321660567580) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 1135002772065714222) (lf 5436416017) (lf 5436416017)) (node (lf 62129722695761) (lf 882787994900373526) (lf 62129722695761) (lf 62129722695761)) (node (lf 981891931351760920) (lf 945838390623223830) (lf 981891931351760920) (lf 981891931351760920))))) (node (node (node (node (lf 303117) (lf 918841536971112478) (lf 127550328553498) (lf 303117)) (node (lf 11363464596172608782372) (lf 9150422815860589019164) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 133605361377491) (lf 7822338320538517733428) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 108862456250394) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854089) (lf 5829873768000938803216) (lf 1099005860212703268) (lf 26939175854089)) (node (lf 12685107357) (lf 900806795349000222) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 8855364999165921312826) (lf 8120901717) (lf 8120901717)) (node (lf 68727731871803) (lf 1157560357318737988) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12416393367) (lf 9298275985030361579536) (lf 12416393367) (lf 12416393367)) (node (lf 112163609419970) (lf 8043735271623384268840) (lf 112163609419970) (lf 112163609419970)) (node (lf 6375989279) (lf 1080977168723214414) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 1107960283042889736) (lf 3522833) (lf 3522833))) (node (node (lf 15637815465) (lf 8043699234030272217112) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114897932) (lf 8043744281021662281772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930605) (lf 639588115115261964) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457393) (lf 78067741704206) (lf 3457393) (lf 3457393)))) (node (node (node (lf 109962438312073) (lf 981891932828155950) (lf 1062958370958917658) (lf 109962438312073)) (node (lf 3825655833) (lf 963856090620674076) (lf 3825655833) (lf 3825655833)) (node (lf 121510330785989) (lf 963869284760207412) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641074869) (lf 141304022384666) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1728659) (lf 7526983229984559317008) (lf 1107993268392067122) (lf 1728659)) (node (lf 4228243487) (lf 981871588641816606) (lf 4228243487) (lf 4228243487)) (node (lf 51133398278171) (lf 9298276008120105762874) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084829) (lf 1157560358258262098) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85837127663781805736280076) (lf 6862900447727854010392) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933166964805) (lf 7527082324569524437036) (lf 48933166964805) (lf 48933166964805)) (node (lf 1056857) (lf 1080981566769725526) (lf 1056857) (lf 1056857)) (node (lf 3408169) (lf 1071931485487251464) (lf 3408169) (lf 3408169))) (node (node (lf 130304007577741) (lf 9150666008041444212760) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 8043618181331607306286) (lf 7449731143) (lf 7449731143)) (node (lf 139104127393965) (lf 1157552656979132428) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539325) (lf 1107963581577854990) (lf 3539325) (lf 3539325)))) (node (node (node (lf 95118293082253) (lf 918844288233209928) (lf 1126030756914511898) (lf 95118293082253)) (node (lf 16711622825) (lf 8855211861385427648542) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 9298059833138968330294) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775538391) (lf 141303216980004) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 116560313417880) (lf 7600842263873569800208) (lf 1071986461069115442) (lf 116560313417880)) (node (lf 499745) (lf 8855220874082240544808) (lf 499745) (lf 499745)) (node (lf 1126021967399051474) (lf 9150666034429723279432) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445872513900345000124) (lf 1157560360137310318) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550798350) (lf 774702707247513624) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128106595147973) (lf 7600896322462261133356) (lf 128106595147973) (lf 128106595147973)) (node (lf 1777825) (lf 10805583898) (lf 1777825) (lf 1777825)) (node (lf 3473729) (lf 639588116256112652) (lf 3473729) (lf 3473729))) (node (node (lf 16040452239) (lf 8043492070646436053020) (lf 16040452239) (lf 16040452239)) (node (lf 1071971074416623758) (lf 8043735274921919152174) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192090799) (lf 891790796242821134) (lf 132507192090799) (lf 132507192090799)) (node (lf 954870333050617872) (lf 1071939182068449302) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 87420906365067) (lf 1135039060579942512) (lf 1071964470836232228) (lf 87420906365067)) (node (lf 137451705696443) (lf 6863008537417445982238) (lf 137451705696443) (lf 137451705696443)) (node (lf 118211661586583) (lf 9298276005921082507318) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528305946681) (lf 141303216980018) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 100615985488019) (lf 900799098767605776) (lf 8781596043866528170054) (lf 100615985488019)) (node (lf 2105529) (lf 7600959370658021179432) (lf 2105529) (lf 2105529)) (node (lf 16980353243) (lf 9298140910026889052236) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 639585917232857096) (lf 1056889) (lf 1056889))) (node (node (lf 29140078370853) (lf 7822239225953552613400) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769480) (lf 7896125292435443646508) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 65977744687144) (lf 74769005494280) (lf 65977744687144) (lf 65977744687144)) (node (lf 3424597) (lf 1044912086343516172) (lf 3424597) (lf 3424597))) (node (node (lf 16174686383) (lf 774704906270769180) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 7600878312461798129716) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991999184944) (lf 1157554856673509398) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 878301993364799516) (lf 8781532967083465801750) (lf 878301993364799516) (lf 878301993364799516))))) (node (node (node (node (lf 1677860873) (lf 1135014319085289502) (lf 135247849472026) (lf 1677860873)) (node (lf 1499191) (lf 9150485866255372320796) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 918833288486420532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305913909) (lf 127554154201114) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907429036952849072140) (lf 7379400270195359711248) (lf 1126029657402867748) (lf 82209907429036952849072140)) (node (lf 16980091061) (lf 8043708244528061857822) (lf 16980091061) (lf 16980091061)) (node (lf 8120901657) (lf 8043735281518988918842) (lf 8120901657) (lf 8120901657)) (node (lf 139105067229403) (lf 1062958374515998790) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 32437673631771) (lf 6346382606463792283672) (lf 32437673631771) (lf 32437673631771)) (node (lf 47834058006599) (lf 9298140890235679752232) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 9150548947436481200212) (lf 14967070879) (lf 14967070879)) (node (lf 3473689) (lf 891787497707962376) (lf 3473689) (lf 3473689))) (node (node (lf 1044936280432255112) (lf 7896134288639582126104) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 121509793800333) (lf 9298140892434703007788) (lf 121509793800333) (lf 121509793800333)) (node (lf 68177238007852) (lf 76968028749836) (lf 68177238007852) (lf 68177238007852)) (node (lf 3408249) (lf 945833992576516110) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155085) (lf 918841538447507508) (lf 1126008766681628698) (lf 1155085)) (node (lf 8120639541) (lf 981870489130188828) (lf 8120639541) (lf 8120639541)) (node (lf 16443416787) (lf 1080962875072053300) (lf 16443416787) (lf 16443416787)) (node (lf 1117027414004367540) (lf 141300398063652) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14295441555) (lf 8855148803294062952464) (lf 1062958370958917682) (lf 14295441555)) (node (lf 12819325103) (lf 9298275992726942973982) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905947) (lf 9298077857433082495048) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727329366077) (lf 1157554862176436328) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990895282853224588) (lf 8043492068447412797464) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 48933166964745) (lf 8043591158634331406380) (lf 48933166964745) (lf 48933166964745)) (node (lf 106390194915959185433296928) (lf 9150666044325327929434) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506477) (lf 7305793433487435923464) (lf 3506477) (lf 3506477))) (node (node (lf 129754184654988) (lf 1134990677437808664) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449731087) (lf 8855337970971087274030) (lf 7449731087) (lf 7449731087)) (node (lf 1135037413930401964) (lf 1157559254048997388) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3441023) (lf 945833992576712718) (lf 3441023) (lf 3441023)))) (node (node (node (lf 774704907479523466) (lf 954875284275494988) (lf 107756703334436) (lf 774704907479523466)) (node (lf 8254890043) (lf 7600842271570151194654) (lf 8254890043) (lf 8254890043)) (node (lf 103367511432038939215151174) (lf 7822347328837284118582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136356019716310) (lf 141303619682340) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 47832447000599) (lf 6862999522521609830416) (lf 1126035154961088562) (lf 47832447000599)) (node (lf 401441) (lf 8043591156435308150824) (lf 401441) (lf 401441)) (node (lf 6241869909) (lf 1117002667207360584) (lf 6241869909) (lf 6241869909)) (node (lf 69827243728991) (lf 1108019656671526945) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 999903581619609750) (lf 7895990173451506008088) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 128107668906183) (lf 8855274919476792344620) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990891) (lf 141302814277665) (lf 1990891) (lf 1990891)) (node (lf 3408201) (lf 76969169600524) (lf 3408201) (lf 3408201))) (node (node (lf 3288719401) (lf 711654511487467548) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 9150566940944269787182) (lf 5436465229) (lf 5436465229)) (node (lf 131957436268718) (lf 1157554856136638478) (lf 131957436268718) (lf 131957436268718)) (node (lf 107212048416784) (lf 82466727821334) (lf 107212048416784) (lf 107212048416784)))) (node (node (node (lf 113811198713999) (lf 138551552360572) (lf 1044943972181000228) (lf 113811198713999)) (node (lf 4094124085) (lf 819742002056183838) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068439) (lf 8043681238323460374586) (lf 135804653068439) (lf 135804653068439)) (node (lf 113643749955257345633878072) (lf 141304022384690) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 819742003801809042) (lf 8855364976076177129488) (lf 9224444009022999085138) (lf 819742003801809042)) (node (lf 9445588753034933305504) (lf 9298059825442386935848) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832803997) (lf 1080976069211586636) (lf 14832803997) (lf 14832803997)) (node (lf 2105585) (lf 675614713312362504) (lf 2105585) (lf 2105585))) (node (node (lf 12282355881) (lf 819738703521300504) (lf 12282355881) (lf 12282355881)) (node (lf 639052) (lf 9298077842039919706156) (lf 639052) (lf 639052)) (node (lf 136904835670185) (lf 1157532865501102088) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424599) (lf 945832893065084940) (lf 3424599) (lf 3424599))) (node (node (lf 11879653521) (lf 7527082315773431414812) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 7379535397975390371892) (lf 14027432081) (lf 14027432081)) (node (lf 132507192107241) (lf 1125988427595989014) (lf 132507192107241) (lf 132507192107241)) (node (lf 927848736091652124) (lf 107756703219738) (lf 927848736091652124) (lf 927848736091652124))))) (node (node (node (node (lf 40134926082057) (lf 954870334661230632) (lf 1044942872669356058) (lf 40134926082057)) (node (lf 12416639127) (lf 8855355975473992138780) (lf 12416639127) (lf 12416639127)) (node (lf 48933972369477) (lf 9298086853637220974644) (lf 48933972369477) (lf 48933972369477)) (node (lf 68177573347380) (lf 130849265950746) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 97316511015049) (lf 8043483056850111528976) (lf 1126034055449444388) (lf 97316511015049)) (node (lf 9298010295745849426076) (lf 7896161313535881281566) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384921) (lf 9298122885732774887482) (lf 14564384921) (lf 14564384921)) (node (lf 1135045111048913114) (lf 1157559257941311558) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 49480036745243) (lf 7600761203478323494936) (lf 49480036745243) (lf 49480036745243)) (node (lf 5771952199) (lf 6862972516317008347180) (lf 5771952199) (lf 5771952199)) (node (lf 778333) (lf 981901275455766612) (lf 778333) (lf 778333)) (node (lf 3391773) (lf 1071931485487136776) (lf 3391773) (lf 3391773))) (node (node (lf 475182) (lf 8043735262827291246616) (lf 475182) (lf 475182)) (node (lf 990906280989720716) (lf 9298276000423524368428) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507057873101) (lf 88520081571852) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506553) (lf 1125977980355690510) (lf 3506553) (lf 3506553)))) (node (node (node (lf 42334217707533) (lf 107214464335924) (lf 1108000964973576218) (lf 42334217707533)) (node (lf 12416639157) (lf 6641584558137745408030) (lf 12416639157) (lf 12416639157)) (node (lf 16443482325) (lf 7527109351664846848054) (lf 16443482325) (lf 16443482325)) (node (lf 69827109511255) (lf 115454224138273) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12147990681) (lf 8043537100045640073232) (lf 1126008766681628722) (lf 12147990681)) (node (lf 12819226783) (lf 7600833269868454576168) (lf 12819226783) (lf 12819226783)) (node (lf 6107586587) (lf 927851482857455688) (lf 6107586587) (lf 6107586587)) (node (lf 114852675792889672121417788) (lf 1126027460996972648) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882915351) (lf 7895963151853741735960) (lf 52228882915351) (lf 52228882915351)) (node (lf 57730333745221) (lf 7379517379178834346028) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105567) (lf 1117012562812010586) (lf 2105567) (lf 2105567)) (node (lf 3391797) (lf 9224254817156718952456) (lf 3391797) (lf 3391797))) (node (node (lf 1433647) (lf 6641539521041959993372) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 8855355985369596788782) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574767) (lf 675618011645919246) (lf 69826572574767) (lf 69826572574767)) (node (lf 878285499884830736) (lf 8781596013080202592270) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 1171471) (lf 112163273293900) (lf 129749620244516) (lf 1171471)) (node (lf 8254906427) (lf 9150368773764572102686) (lf 8254906427) (lf 8254906427)) (node (lf 119311441748167) (lf 954863185017077814) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 137449758998564) (lf 2039929) (lf 2039929))) (node (node (lf 387339256781275159) (lf 7527109330774125920272) (lf 8781596042767016542276) (lf 387339256781275159)) (node (lf 1564833) (lf 7896026211044618059816) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 927853681880711244) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634747998) (lf 1157562559697469558) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 270367) (lf 6862999526919656341528) (lf 270367) (lf 270367)) (node (lf 114912455598217) (lf 7822320301741961707564) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 134151224172660) (lf 1908841) (lf 1908841)) (node (lf 3539273) (lf 1062926485121351692) (lf 3539273) (lf 3539273))) (node (node (lf 3288702993) (lf 7600815248872875294748) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 9298239972726016966702) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 1157562552718147598) (lf 1974385) (lf 1974385)) (node (lf 878297595049787416) (lf 1071939182068531222) (lf 878297595049787416) (lf 878297595049787416)))) (node (node (node (lf 783713206245908618) (lf 6346364587667236257808) (lf 1126008766681628708) (lf 783713206245908618)) (node (lf 4094074925) (lf 7822257243650597011486) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571222) (lf 7600977394952135344186) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360920) (lf 945863679390810145) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 963870386419851410) (lf 954842294296150032) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1613893) (lf 7896125290236420390952) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 7896161339924160348238) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 74770146344968) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 8855274908481676066840) (lf 1384489) (lf 1384489)) (node (lf 5436448837) (lf 8043708252224643252268) (lf 5436448837) (lf 5436448837)) (node (lf 136355079848104) (lf 1157554855733985288) (lf 136355079848104) (lf 136355079848104)) (node (lf 3440993) (lf 1125976880844259340) (lf 3440993) (lf 3440993))) (node (node (lf 3624304691) (lf 8043600157037493141532) (lf 3624304691) (lf 3624304691)) (node (lf 1728595) (lf 8043618184630142189620) (lf 1728595) (lf 1728595)) (node (lf 9445818464107209818288) (lf 8657338394) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 1080971123422527516) (lf 129749620129818) (lf 1080971123422527516) (lf 1080971123422527516)))))))
set_option maxRecDepth 524288 in
private def p33378 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c3ab8797020e0d0c33a80d108aa18f423f8c64a3ff18a42c586f518e21bdc63686f318e61ba42a882f505e647fc500816109d20a248fe86c105a208ec11e87a50f5a2b844bb86f90dfe1e2c39285f502620f941f4803718a2237401380aaa3ff1bdc37987410b6216cc314858b0dea31c463686e923fe19dc3cb87990f3e1be437d86ff0f4a1e3438c920312ee058c085801523ea2374902c1e707d217d2901c6f318e61ba406080bf18be2fd4270920185061b028ffc23d046e25dc05f8bf4a3fb0a2427486770d8247ee3cb91f98f4e1e928fbc0c312ed47d62a882f505e6014c05551e580263a128f0c6f50dee15ea8ebc6092235311e37b86f30e8216cc37a8c7118e6211417782e905c2475c2ae860f22ba2fd430a91e523c118a63a088450c52311c8ebc6090ab9311e31486f70dea31c43a086f318e6211417785b322ba2fd430a855d23ae183c8f28c46a32717c402f9192a3e7001c0269166a3df1e6c3d451ed8e021c6a314c6290dee31b437a8c710ac231443a0858b0de631cc37482ef0b6616c48ae8bf50c2a0a0c8f682ff0616317c24784e10d821ea437d876f085147b637a8c710dee31b42b08c510ac62b842af85510a9a151c2218371004e033c02a91dc8c531d042c5884523da157437a8c710dee31b42b08c510ac62b842a8855f0a9a0dc40138977092e08f401288dd07d2079c0b280150c221bcc63986e90a8e0bd417491ef0c522fd4141810b0e261c5437c86fb0f4a1c24360809b09d200dc8f8c137140147be37a8c71092e08f437b8c6d07d2079c0b286110de631cc62f84e102161c4c38a86f90df61db438484290022026a8f6c6f70de61d042d88c6d0dea31c42b08c510ac62b842af86e90a9a151c29f82f305de0bfc185863318be181430384cb032e31a4012835111ba11ec0b283e9231631928f5cec1097a3a9a8ecce6b04c63b023a0c5850aae162c37a8c710de631cc37482e905c247ac5fa86350c2a0a0c11b8edb23b2169c62a84e50d821ea437d87410422098c8f0c26b188d476637a8c710de631cc8ec91eb17ea18542ab86350dee16e41cc91e2a3b3155c37b86f50de615442a382f305d206cc2dc839f23b2110431951d9a3c247628f5c5570dea1bcc17782e923d618cc10a51eb8b0a1bcc63985470a7e0ba417080c5140209bc2688c4718d2046c8f4c68f1c5d478637a8c710de631cc17782e923c1479e62d850f14ed479676d82631ce1478e7458e578026395a8f0c615042a2fd28efcdb3034a392a8eec54705ea0ba409b51db815a055a8eccdb705e60ba472b81b3034a2d228ebc2e905c2183c13551d59d4a0ebc76a4ced8dee1bd4676858d1a6d474e37b86f30b0616c28e8c6591d8d473e23791c2a39b13c409b51cb857205628e4c5730d0d27b68e4827d04f227b28e4c9e7050e28428e3c6ef0912140429b51c585b219d48c8874ca3870bec19551a987e646a28e0d18f026146fe29f83cca37b0b8429f8158a3770b8c8aa51898a6e462421451b78a6e46dc37151b98a6e45148dbd17b0ef546d637c873f042546ce8be91468f631ec43d987a2a36305a414782b505ed46be0328063125546b6303855ca3570a2c13451a986160db2301c6f707f2180a6d3cda51b4e0bda8d3c30b09e60e7a8d2c6f70c0524c6498806112a9468e3a582d8a34306fc0cd519f8bc217228cec415082e183c268519b85f20c428bed17d05b146663028658a32f182c32b51958e021e1a8c9c5bb03a1464637d8798a31f14dc38f87a70ef9462e26b918aa2af455c095518b8a02462a107c2a3041d46360b484fb00aa04da8c5c485080214dc21291898efa461e3d3876c8f071bfc3c18536a30b130c09141ad850e06b28c1c1372303012c00347378a760f320d6c4e50b2606b41c787370ecb1e143b2517f845a191416c914522fb1d248bdc7b30f6145d625f908a841f09dc11681fd05b245d410751798f4e1cfa8bbc21305b245d639f87a70e9545ce2528684a2e31304203516f891e10a28b6c5850b6d45ae2208214a2d315dc343516783e20a4c0d94e5f9cbe398417b516582d6453c2a682f6a2c704c4109872122c31e6c3a0515f8c1615728aec293042916962d2855ca2b70a4c0f882f682ab059c0aa51598b0a15728abc72505b21bfc3a85155856a09a289dc2f92275454e0d0819aa2a30be400344a782d6129c08a514f82d604528a6c28922851b9e37585090dcd452e0578006a293161c2ae432585f60c928a3c6eb0a1a1b9a8a2c6eb0dcd450e37684e905b204c43a591418f4e1c7a89fc2d90f1e1e443a7513d8dda1bc42cb513b886a10623bac7b30ee91d9e3d98766a2731bdc3798d130b7e343289bc55105ea0bcc02980a6a26b02740405133874a0dea898c3b106f544be37b86f50af20cb418e512d8b0e44ae37b85d4a25311341905127889a1022892c6150401448e1a78578a24302b4003511f8172001a88ec20b0401446e37a86f3086e18ca88cc2fd086a0c4a88bc37d06f144261d7837a964f1bdc3799109164d44561c28378a2271bd42368656a2230984101510f80660274041510d86160e72885c07b000d442637b86f30b22164c5ef4b27964e16345925107875e1722882c559220700cc003510185d20b8413450ff9c4612fc75550fd8ab2155c237841aa1f716442c98d38a1f30f940f285650be5) (ReplayFast.packedGroup 6 0xa2436087ad0dfe1c94097826f09a2322c08d8cf098e31bf43c74c6d808a001a53bc6f319fa1bd467d861319ce031451182890b1613a43748161006e04c439286ff0f5a1afc500c6890de633f42a3853f05d20b8413784d119161a3c67848dd85e60ba40d947419af235dc1988d7c8c531e443ad43438dee31b43148c5107ca1bd463885610de631cc8fb8b490b1e1ba40f085f50f1e1bf43c0874f0f1a1bec38a919306863b1430a8bf511ba25dc11e816314ee124c06281070e8228028fbc34323cf0bcc17481b48e6b1c0439a48dd94ee1bd4638834305e60ba48fb91e7018603045fa8a01046e23740de51e794ee1bd463886f323ce31ca8fbd19314ee1bdc63686f518e20d0c3798c731692163c76291e78c2a479a8c9c6f70dea18a42bc919291bb00dc37b8c6d0dea31c43148c510ac2124c3798c730dd247f4904858d11ba014c62a51938c2229dc37b8c6d0dea31c43148c510ac2124c1a186f318e615442a38eb70b1e16345a48c5523260e8c01b805300aa23745009209047a08dc4bb91e781862fd28c9c44114ef18a4422831118be151c2a883430de631cc37b8c6d0c52314453b839d18a9316e05a800695c31bdc37a857894ef16341808e868c530d0c37b8c6d0de631cc422862915c231542c68a77062600347434a778aa218a400a854d14ee0dbc2af8c5b05fe1bdc6368ae118aa0f843798c730b1a139437a8c71108a1ba417a82f323ee00dc1c787610ec61be437e878b0f5617d416681e70d82237430a80a917ea02f48814a7798b60bfc1a186f718da1bcc6398ae118aa16346ac83e109ca18a400a86e905e60b840be91f7006e29dc1c7920b0ec21be4383877d0f1614dc8f388dd03ce464c04b51e78aa20bd417980a900ee01cc8f351f795c2315431480150aa20bd417991f698b72b8462a8629002a154417a82f318b647de05591f711b9316e31480150a9a15441b691ff14ef1bdc63686f318e62b8462a858d0c5200541a1855105ea0bcc0008033237a38740548dd714ee237409d80631bde316c19180fea3ff18a400a854d0aa20dc42af86f718da1bcc6398ae118aa163437a8c71108a001c90880bd0c2a2fd2570c629002a1bdc37a85510a9a47fc570830b0af60dc2570c6f718da1bd463891ff15c2158c11d83430de631cc37485510a8e317c309848f09c219dc3cb86f90eda10a417f839ca3ff47fc1a1920f1d8a484c1a186f50de618ec10281ff1cd9484e1a185510a8e4432908c6f518e21bcc63988450dd2482c00380bd01762fd4500823723f9483e1a186f518e21bcc63985510a8e184c8868c5ea3ff0d0c2a8854723fe0e72906c0bd000d482e37a8c71108a125c4bb80b7000d48263798c73051213a437b8c6d07d2079c0b286f518e21ba417a86770f2e1e6437c86fb0e3e1c243bf812f012e14dc0a0805f237a29da8ffc6f318e6482437a8c710dd20bfc1858c5f0c26123c27091ff0abe19dc3cb86f90eda10a28ffc629002a47c617982ef032d18a637a8c710dee31b417982ef0c52157c2b18ae123e2065a8fbc6f718da1bcc639858d06860bcc1748db3007e48328f8c6f718da1bd463886290ac62b8401288dd004e25dc8fb91ff0a8e0bd4174920b241e48445a4803b23e148461a182f305d206f2907c6f318e60d0c37b8c6d05e60ba46d9858f241b06f45a4520b8dee31b41f486f518e2125c0b180372407026c623c7090df61c54085474181a21bcc63986e90a7e0bd417084e9051214dc16c814902ae29da314c3430dee31b43798c730aa2151c623858f0b1a2d2462a920924061d041d1803700a6015446e8a0102ca079c27482890c521c1c37c871f0261482637b8c6d0de631cc2c68c550b1e2d241a186f518e221142a682f305de0ba411e91f712ee453c0de80ad240f013400352038dea31c462f848f0de631cc30986f718da311c2c68c550b1e2d241a186e905e60ba433b87990df61c2490391f511ba079c90152078dea31c462f848f0de631cc30986e90cee1e6437d87090dee31b4623858d18aa163c5a4834305e60ba48ff9203837a18a601b805311ba05943144c4786861bd463886f718da1bcc63986e91afe3adc1ad836523fe480c3c686fb0f3247dc6238c5f0c26123c33b4c478dea31c41a18d7f23ee3adc1ad83650dee31b48ff92030f1a1bec3988e87188e125c4bb802715c2004c0c551f7847608f4570802712ed311e1a18d7f1d6e0d6c1b286f718da47fc901878d0df61e6438a8d590dea31c43798c730dd219dc33a8615188e2fd408491f6a4070d0c37b8c6d0dd215442a3853f0bea17bc1f083db07d216ec62a8c5b11ba0e8c04e83d2a3ff07940f38ae1004a2372623c0d10c7a0d0c2a6853f1d6e0d6c74c848108aa31923a0c3430dee31b43798c73061631542c68d7f06ca3ada314c3e901350d0e31487410b161bd463886f718da1bcc63986e90a9a151c29f85b30b62311c1a185270a5a12242478493092e319462f8c5112ee0c2c22186110182030c500863505121814360847f0f4a043437c91f50f1623743abc1e70be90d0e62386f70de61d042d886290b161bd46388c730dd215342a3853f23fe1844309861518be2fd422180c3018a0bfc1858977140231440b184e905120d0c37c871f0f4a04b435f84cd098631a21a1c6f718da0f9437a8c71047a058c374854d0a7e)) (q (ReplayFast.packedGroup 6 0x2d4003925715720e7c92dc0332379495e2a8854724ae00541cf86f50dee351401b804d008e04c45d089110e4607841f4809b24b31bf438552578dea1bdc6a286e90aa215342a3853f06da335c24683e5073e00dc01991c1079a143c68852558dea49143b6918314760a2492484e10dd215442a386c10f5a1bfc3928131006e0e7a756ce9f0dea02bc056924b1d5a37cc2278d32a3071bd443a854705ea0ba40599182a4931bd40b08163147626d491380bf1aba186461c476da48a107437a855105ea0bcc17c8399062249243b6816302ca26d4488802301551db692486f50eda12146998491136a14b429082f9083a0c4492283990a8e14fc17a82e9026e28ec92a84cd09a2103c8ac5255a4961bd42a6853f1a7e4954240847d0c1a106292ac6f50dee351437485510a9a0bd417980d1021a03b407580ab06de0d0c55c89110abe0aac08c81e70bea0534929c789249f1ecc393524b8a9a14fc05780ad08f91db637a92490dee351492282ff09c21ba42a8853f24961db4929924f0a6d494e92282ff2492492c1cc854705ea0ba4291813709c21bd437485470a7e494c69f84cd09a20ffc34484250d7e47be8f7876ea4a7107437a86e90a7e0bd4170918b0a0a34cc55c815701d6494605680c8a49f0f6c1f48d1112220f2c1e68077249b160c2eb476d89c21bd437485470a7e1df437c876d0f4a109435f83ff0d12132c25e8d3ea4971bd41748289050e28ec8c68ba0a4931074922839905fe0df427086f70dea1bcc37482f305d2184c24784290eda1dbc37c86fb0efa1ea436082cf249218cc2ab81b30b6549263748e9f06ee0e9c1d68536a48b1074922924785f20c4a922cc6d0de61bdc2dc885f0dea474c92286130c3230e4177915ca48b154429f83cb0a9a3a7c7458ecd06020ebc65f912f06d5490e3798ec50dea35246928617246f47fc61d521d8216337c0984c6d98da1bcc37a8cf70dee18cc2ab85b1243a47aa918c2f5238603e403d91bca43b1bdc3798c6d0dea18cc2ab85b12462217a904c6f50de6156c3194c6d90be1bdc379854d0a7e107421b8c6d05f6156443888770b62163474c8ea9247a11ec763844d10d131b621b8cf70dee1bcc2a8853f05e60ba4636921d0b7248242d891d30b0a02f491b81b2a4830994101521d90be33dc90e523d8dea181432b84450809333637a8ccca47737bc73682ef05c208a47638219068548ce37a8658999b11e432b4c6d99ee15442a68c6d06d633dc9088ccca45b043405680fa98db217c67b8ccd18da48768f3921723d748f47434c6d8dee1bcc2dc9209018602f45e08c6d005533de17c8cf6999b217c37b86f50de615442a685470a7e0bcc177921d06da33ec91d921919a6335c91685b10b0a155c0cb911b15f2132c2b191eb199948b62a6855106da48cc67d82f305de065c91652198e820d0490c523f9d323aa42268ec6a477487467d854d0aa20db437b86f505e60bbc6bb8e7d1d0a0ce46698cd70ac6065c57c52338dee1bcc66c858d19a5487642f923b246648c474352178dee1bcc90b921d1a8d48f60098e4aa46748cc1c2885ea4770bcc17d86f70dea1bcc2a8853f05d216e490485b123a616142ab81b3223618cc05e9237800e00cc1e891c3088a48dc0098e611c8648e625e8408a46f3a0c7058e910983130420452359d0e48ce0068d7ea4631bcc918858d0b22479c5d152318dee1bcc6a391e7242d48b62a8854d06e21bdc37a922d1d6e3514669922f8ace2c6a916c5510a9a0dc437a8eb71d0e35fc1a0922919ad48ae1c28e8ea453158c57c52278dea1bcc06080bf0c75486e2a8854d06e21bdc37a89b1136a486c4c65225803a35f2911c6431a5d488637a86f31a92190c69a521f8dea1bcc31a80c50c6548762c88ba2a42f1bdc90b521b8ac21d04742921986663a5290bc58d0b262e7290ac6f50de602ec05c863a99f71bdc37a85510a9a0db42bc4cf788820c4a42fc6f319fa280437b8cf710be163c8f38b7890bf2804725885f19f60c4c90a4cfb9402392c67d921580263a1a67dca010dea33ec3798cfd22d6305c30a84411d8945ae17782e922d5484e1b2830ea4231bdc37a81950af5483e380870ea4170bcc50086f319fa1bdc67b82e9037a2de42c791dea3b300646be5193827637528b1c23d188d33c60b091629973125c0854a778aa20bd417980250155280637a8cfb0dee33dc37982e905c216e453b8a010b6216148b3857b160609ac2b191d91915280637986f70dea33ec67e8c17241218542d8858514023b6a5e0c6f30dee23742dc4a778dee1bd467d8cf7006e29dc00a9193178233c460b823724123aec6ae85610ac632e45818025004e23cc4c981e707d2125c90152098dee1bd437986350aae16c2678c0370de61bdc53b80152326162c37a91ff0b62155c2c2863319e2031451151ff85de47de1748214a3271bd467d86f319fa18543098c1719ce03140618a231326058427482890262125c11e810b19bf1c7c3d3871294ef1bd467d86f319fa337c30a8a77182d337e37986f70dea33ec67b82f305de2f040cb8b030ac616c42c28a011d812f0637986f70b7200dc2c58cf70dd2154429f82f305c2157c2d891d30b0a33c4511804f11e605940f383e90bea1e4c37f870d012e017c0e883d11782019466f4cf18de633f437485470a7e0ba4170816109d2) (ReplayFast.packedGroup 6 0xa0c6ae8ccb1c4e1c9408c86ff1a761eb426786890d79052e17a86f30dee351c37a8d450a7e0b84019815b156a052c51c88758182489c02580491a42217c2dc8b9d0c261e662c98ec48297057c01b86f30dee351c37a8d450dd20ba4274828919961c7c37c874b0f322e740a58b1b0476077416c82ab054e0d0c8aa8cac82971bd437b8d45004e0084669890d03be052a3ccc6f30dee351c274815f006e332c38f86f90e0e00cc00a82f305d20b84022804d121a217c1f1809b03b22f840e891d30369052e37b86f31a8e13a41f386e9092605843be85370a1634bc3a5870705121534177809b012e005400d814b13620b648a7823101da0d0a3b6c161023214148c7812e8ec71ba42a885470e3e1e9466586c1006e162c1d146fd8f3e12de3c28718866f076c2fa40bd8dee1bd42a8854d017a0db42bc854d0aa202f41b688750eda1bdc37a854705ea0bcc3a0885519a6335c6638443015e0cdc75d86151816030c90d91f115f22ae447780ab220602a219bc0bd0a9a15441b687410dea335c17982ef018b065c8ec40bd8dee1bd42a8854d0a7e0be405e836f061e0c441cc8435018a335c19b84b71af21bf46c185830eae0f342ea46fd8dea154429f85bb075e0f2c68844b78dea151c29f83391d26133470884bf1a7d0cde17986f50dee35142a8854d06de335c17a80ab1222079c0b283e50dd2151c29f8e951afa3a9c2fa833700361e2c3c789b50df21bf406180c10e3e1e0461c8a3b050613a409684cd0a6e12dc69f47618aca4892062c2f90aa2153405e836f061e0e6437b86f30a7e03141e5858311ba16ca3abc6f7039e175a062c6f7018a103e2c185d4818b02f42a8854d06de0be417982f5061e0e6405582ef032e0312189ce95075e3ae2062c5510a9a0dbc8ec8e951afa3ae41d78cbf1616007447d40bd8dee1bd42bc876d0dee1bd437985510a9a151c29f80bd1a4646a421a885f0b62474c2c283cb099634441b98d3e817b157c43a876d0dee1ba42a8854d05ea0bcc177840f017a03145008399235202ac6908d1b11fe05941f481e70bea1e2c3c6878f0df21bec37e87a50e2a1e643a7831318521d5c3b18761047a08c44d1834301da453a3b0c6e90a9a14fc33a863d09020344083876113451d8e374854d05de125c33789a3229e1d8605f80eb01da28b4551834305120aac16c47578dd20c4c61487610d820b2c1448677145a125c3ab47618dd2149c2748677145a08f43abc0bf13450c4e30a823723c6149c33b40c58abe0bfc17c88750dee1bd437985510a8e14fc17a82f306fa16e418985b123a610d42c283cb0af6132c8f987610df21e2c53680c50156459c3ab86151d3e3b341d7912e8eaf1bdc37488db0eae30da062c4e50dea1ba42a6853f006e0e3c3b186fd0e461eac8f18ccb018a11f423d82270cb1031661780c5145d332e144813094db154429f83cb0dee1ba416b8d531ab617d41d78d0e817b1db443a840f0abe0bfc17c86f70dea1bcc37485510a9a151c29f82f505e60b848ae91a9086a217c2dc85b123a613942c283cb0af6132c8f987610df21df43c591c70156011401b838f0ec6001c37e80ad017a1eac0ab91e3186a29b40af8ccaa38f122437b86e9238e141c29b816505ae17d448651c79a1223ec0b28cca8ec347cc27286e90ec21e948f191c7071e00dc1b99167184147ce37b83e107ae343a8e3c6f71a7630d41f09167006e0e3a8aec44505f21bdc37485510a8e14fc17a82f31a420c4c1cc80ab11fe05941f481e70bea1e3c37e87811996347c2668671815e105a207c55f0dee1bcc374854d0aae16c42d991a923ea348447f83e903ce17d43c5878d0df21bec3d28799081e471c68d440f8dd2153429f82ef081e11ec31e865522ba0d0c61482310c2a19c2207c6e905de103c68f915d09b630a48f1c6152401471e37482ef091245746148615046e19da665c4db238d21d63b686f70dea1bcc37485510a9a151c29f82f505e631b443a82f908820e641888d211a4618cc055836f0c0a181c30488ff0abe11ec265816507d2079c2fa8d1b1a3e1e3c26d86fd0f02471a43ac6f50aa215341b68cfb0e8221d466b4741a4321d0473e83391d0921d667d82f305de065c2a6855106da33ec8ec8e85001a35f23b6c6f50de615442a6853f083a1db443a861323c60db48f9863319f6181430491f108f6476474a8e851afa3af47538333089a332a8f9c54d0aa20db437b82f305de361c7458e9f0666334c8f98af919f6065a8f9c6f70dea05fc2b185811d75478e43a86130eda491420e85510a9a48441b591e30dea1bcc31d9209245249548f9802b226e02748b351f3816a47ca92ac5510a8e00b489b809d073d48be37f81630e32042a914c6f70dea1bcc31985570b65476637b91d90ac248ba8ecc6f72452334a55cc56323b121d63b68ab910e934ce927877a90eb1bd437b8d45248a154429f8d33249221d41ed83e91a22244404e83cca49315442a3839ea30714dc756c7150f361dfa699c6f5136a1bdc6a285510a9a0bd4179836d19ae0f9443a80ab1222006c67d874090eb1bd443a9245006e34cc02580070172485461c86191d5934ce37a89b509224924270841d0dd2151c29f8a3b01920a24057924b2382133469985011a7d2ae692486f510ea1db492284e10aa2151c17a918314760a2492a86191872))) (q (q (ReplayFast.packedGroup 6 0x348404880e71362125c3b1469b8716366a075c1610e95039e04886f30dee351c14484e902c202d437485510a8e0bcc17480e7025a1c9437f87ad0d82162c0de80ea8123022c06880b50dee15442a3853f05ea0b840ab8ab5022e04646568d3b09a2133434e869b012226c4073911b086a36dc745839f070e217a1c6c08b01a21bcc37b8d47051213a437a8d450dd2151c29f82f505c2184c247838d02ae2ad408c8d3b09a2133434483ff0d7a1e663d4871f8df61c7a1c6c6f50dee351424786f31a8e184c14484e902c202d437485510a8e04b439087250df61bfc3b787ad08521b0417f839f10be31b41c68db68ec7058411e874b8216337c096474780c6375a39fc2e905c209aa05ec58b01791c7e3b7842681231bdc170853f0116034417a8157156a21c42a680d501a634bc1a1840b012211fa31dc28909d21af48fd867289130ba417981b30dee1bcc42f85b9242e477a048c6550ab9022e37986f71a8e13a404586f90dd21bd46a287a50122162c8f18c3705121b0430891fe8123022c37c871f0122122437b80b505d20bcc0de81ab1739122637b80b505d20bcc0de91df173903ae1d0921710bd024637b86f31a8e0a24047c4e9011b0584098408b8dee058437a8d450e26022c4d88497047a041a045c6f7011630dc3cb86f51a8a1bcc17782e1011a039c0618df31a42123c0478231068608a43028632811f0bbc0738df305c21bd437b8d450dd219cc31e82290686475c500408d816a1bdc2a882f505e60234486810d0155023637a86f71a8a03ac69784890efa1ca43798d4709d2058405a86e9011e0b0c118834301d2043455a850b0a6e0544048808d1acd023e3cb86f70dea35140758d2f0912023c3a586f31a8e0a240b086e905d20b8416c80e70ce6190c1a180e9156a0a9c43a408f8dee0b440f18b1b0dea1bdc6a286e901ce0434047867681d71bdc0458c370f2e1d2c3798d470512058405a86f51a8a1ba42a882f505e603ac0768ab5068608c415582d901ce043406180ab1a42243424781e30cee031658d808f8abe47c2045c74b0e521c4c37986f71a8e0a240b080b50dea3514374855105ea0bcc30a82370e7e26c406285210912123c2498d2f1a42334c31d80eb01da2ad41a182ab05b2054402f80a7121a022c047463b816a1d8c6f9408b8dee153417782c503c6022c58d8151004e2ad4075914e811f1bdc37a8d45018a124c66984891a5e1484389873f136208dc3a587290de6351c1448161016a1ba46ca80eb01da2ad41a182ab05b205440f1808f1636009c6b340c58dea1bdc6a282370de6351c30a86e90f2e19dc389873f13621d1c37986f71a8e1bd46a28615040a02d40628df30c761d8e6368441249103162af86f50dee35141028125016a154417a82f305de043405680ab121a00f490580c50aa215341b8830b01991d1e2af86f50dee351411b86f31a8e185414484e9016a0bcc1778d9519e204346b3819703022c6a39fc23702c2125c08340b58de61bdc6a386f51a8a00dc05a89b102c6125c11e873f12221cfc37986f71a8e1bd46a28763186e18544388799000e02b490a8df28e7f1bcc37b8d470dea35143b18c370c2a236c55a80b5136208f424b80370dd20bbc17080d101a60d0c114863d0ce61e5c37c871f0e8e1cfc51c474782c613a4665473f8dea1bdc6a280b5136208f424b86e90de6351c3b18c370c2a034446d8ab501a60d0c17782e1045218f433987970df21e9439f828310e20ba41088799000e485405d8e271a42138435e868904ca1d1a3ccc6f30dee351c37a8d450ec630dc30a804900962e742dc885f18da1e62536c11923d128be0b1921c8ec70bbc8fb86f711b62ad437a8d45016a26c411e849702c61bcc6a386e905de0b843088c6d145e29b455c80d3068608a431e86050ce61e5c37c921f147213a41448762957337940098de894db1bdc46d8ab5016a26c437a86f305de0b848b589b50c661814114834301a62802517cc6d0c221bd437b8d45016a26c411e849702c61bcc6a3887101a202b408380070e26012c37c8a39019213a414484410ec528b637a919894031bd437b8d450a9a14fc6fa847f244526d637a86f308661824319474d85b204243a687158f361c5246dc8ef0dee21c446d8006922328e42748ccb19be041a47fc74d05b123be17a925a91b714fc17a82e123b51d1e1368cac8e071bdc2a891bf0bb5052e0b1920281c71c543cd8708816b00dc05a80e301a21bdc3798d4710e21bd46a286e90aa2151c17a80070066052c8de8a39156a0584274828919961c8439286fb0dfe1dbc3d680e70e0623bc360834318da162c076839d1a5e0bfc220848908523482073c6f30dee351c37a8d450c26185469080c3186d038e06886f70de6351c37a8d450dd2038c05980e701ca2ad451c8d2f0686196c244864304620aac7158e75022e449433987a1043a1c0638087468e071bcc37b8d47051213a40b086e90a8e14fc15588db025e1c7439287030dfe1c9c3d6814d0d7a141434484d11a75236e37b82e905c2236a477c6f705ea46f455a82e905c2389c46dc11710eb09a465640b585e60bbc17482e1016a45920a5c6f30dee351c37a88751a8902d601b86f710e2052c00382f50de61bdc6a386f51a8a1ba42a3853f05c202bc05b80b50166055c6908c370c7628e455a84e10c26) (ReplayFast.packedGroup 6 0xdc58e89b70476125c51d87a51a4a2e745d1804f147a278c1409236973b1bcc67e804d01161bdc0d085910b72490a3d2c6f3147633f437a8d49092e00dc02688770a9a151c22180af000e010c0228a3d1746139c3d24a3b8de61bd46a48497006e013443b854d0a8e011c0298051000e2e8c51e828513c63494057844293c7138c517452d802a1bcc37a8d4901160bd42a882f30a5a14a41f483e1122633f405380250046014c0288037163a26dc5d18a3d04761e961428a2e8e4f1c6c0f2808b0de61ba42a8853f1baa3a545ce87270be60f6c1e68d128e4f0054379878f0f221c9c4db810d13c51c9e38b879d1aae3a5437986f51a921ba42a6853f047a125c33a81090c7a115406887a483cb022c37981e503ce2c7401289128e371bcc51d871b0e4d2e7637985510a7e16ec1dc83d31a251c6e57086f30dea3524374823d19b2124c00a8a3b01a2058c084808b07ca1c6c3aa878705ea14fc1708b9d0a6e2e84636c15915752e866ea81411c312e7604586f319b20f9400a86f51a92124c0688163047a042438d87550ebe0d24080887705ea154417980ad0056001c0538047070633f251dc6f70dea278c0ca85809473372437991e71746069c6eb49e38de614fc17082f502b62aec6ea8ded0276386246ec6f31a26022c5f385c10de6344c37b8be70bb601946ec48db8f2621d63c2870c90e3079c1f480968f4b120469a478b8dea195a3b0c6050cad1c2e37988ef00662aec8c98e18862308ec11e8b1d004e26da048cea71bda113c69a404d8e164844379804d0622024437a8d49011615442a6836b19b215848f28e468e4f04344db43118e16013404886f310ee022c37a86e90a9a151c29f82ff136a110469292290c660c44303860506ca133c23d8d411a6a100491f8d551d4e179c8c5470b809a024437988770aa21534385836f19b21d04392c44106211c2e02680910de62e8c37a854d0a8e14fc67d89b50882349491486330c0e181423d8d35247e133c6a084011a5d1bfe639865b1425013602688dc8df704e4321850f815a03e2026c6f318da015451e804d0df504ae0b280630a1e025c382870b0f661e443938723029e0b0409546fb8de621dc00386f30dea0bd42a3853f05c202bc05684cd02ae350455d81190c862e7470a46f981161bcc2a8854d05e60bbc0cb836f163a1d8466c409198da024401b86f30dfe0004477804b008e1be45d1878b0e4a1bec3cbc1a71c8d1e2e63686f70dea1bcc2a8854705d20b842bc834f04d20e74659891114722432392c6f3157628f42a3853f05d20b8437d8eb71c3248a44388585022e10dc13684cf11b51bee3798a3d0dea3524636808b0aa2151c29f82f305de0ba417085630ac22c7466c819706a2009c1ce80c910e2161421b826d099e243446d46f98c22022c37a86e905e60bbc37d8a3b13de22840f082870b1e05941f487970f4a1be4383878b0136481400a855f0ac6065c4f146fb98da184404586f50dd215442a3816109d20a240988c390e42162c2c786fb073a2e843b782ff088245bc5c646ff85f6184404880370de61ba42a3853f05ea0ba41708007242a02bc056815719a632b45d189ef0512058427481310e4a1bfc3d686bd0d1209b42678874995b0b8429f82f502ae022c3798cad0b1e28f455d86430c0a343a321c6f30dea35242a6853f05de0b8423f82291a6a0d0c32180d91be9343e37982e10a7e0bd40ab808b0b1e2aec37a8657088a343c697c1a71c85343e6878d23834e3802687c1190811334e37a86f3245221c490685570c6932b637a86f324763aa45cec605173930e62748ccb15da1b0261bc46f01f1024e37b86f30126217a5f0c2fb06a20c3a509c6f32442284c69a4b9da47a107431946fd82c608f424b81070dfa19da58dc4e905121b040968aed8f5a2ae63c2872494db18142ae4a1381ae37d21c6c38d146e284c08e89d6871b0e345458119195128e637986070d45280618583a2921b243413382611ced26c608e8e2e92231bcc2a3853f09a213342c2860f0d41243671782631c09236e6548a8b0232385425e8e2e90eb1bcc5d18a53173229b45ad48718dee1bcc2d940c58dee1bcc42f85b9242e03123cbc6f3147a1ba42a3853f0d821aec26d868909a228da3b1d13f0be91d2e04586f51962158c576438d8236045c55740e784ce0672062c2f305d236cc0dc80b5816a228402088cc816b00f401f89ee812315442a382f305d231b41d0839f088206cc914408b8dee151c17a82e9016a022c09b8a38811702d437986f71a8e1bd46a2855105ea0bcc17782e905c2022c06880e70156459448689b10122217c01e8d6700322c6c6368db70c2a30dc8b380938b72485c6d940918dea1bdc6a282f305c20ba4177808b01a2039c8b289b1047a125c2a882f5016a02ac48686f31a8e0a2427480930c26348404891a719a6006c07540938126154405a85470742162c37a86f71a8a0bcc17082e905de022c06880e722ca26c411e849705ea02ac48686f31a8e1ba46c391fd00320312049c551016a151c1cf83a10b161bd437b8d4505e60b8417482ef011603440739165136208f424b82f5015624343798d47051213a40b086e90a9a14fc30889b50d821e9437c877d0f2e19cc31e847f1a5e11442298dad1af6024c29b40e78de61bdc6a3828909d21bd46a28015071a)) (q (ReplayFast.packedGroup 6 0x57c1eb8067041b14dc699815083cb122c06a81068263059401e84e7026103160b08285007604c2049c6ed09c2186436040918c120bf405784370831013611e84970a6e3ab4083401d809a007401986f310ee0bd42a3853f05d20b8400380ad015e09a40ab8cb315762434321860b099a1a8a026c5470aa201341cf86f305ea151c17982e919fa2f040dc8ba30126010409b8a3c809b1bcc2a3801d01220ba417a8033026e28f42a882f30dea1bdc02681e50156244c045816100be1ba42af80c50b1648143c987850e1a21c401d8ba3007a33f400084890a9a08342bd91a922ce0332062c5510a8e0bcc17481b907420312106cae1009907961b2857881231bcc43b8007009a122437982f50a7e0ba417080ad015e492c0ab8abb0c861e2c305826d121a32ca026c01d00be1bcc37a8d49011615442a6804d0622349424780910ac2158c66c8b1d06de0094013801503ca244c4db816507d2458c04c4091841a013437988771d2a02440034311809a0c441d1820d0de621dc00343a39d2a1bcc048c0ad015e492c0484311809a007402f86f30dea352404585510a9a15842b18cd9163a0dbc1858025002a07940138cfd122626dc1f0812b82ca04aa106c04d003a017c37986f51a92022c17a85510a9a151c1748033026e28f40b0820d0ac2158c66c8b1d06de009400a81e5004e244c4db83e9025708f424b8c4701310136026808b0de61bd46a48cd90ac20832026c3510de61bd46a4808b05e60bbc0cb8b1d0ac6083200ec6f30dea352404582f305de04ac00e804d091237542b0856319b22c7411bc351032d013600e812b009a1bcc37a8d4905ea15441798311047619d411b891301520d6c5704237803a353404586e90abe08dc51c80370b1621c446d9204862300746e6804d1bb61bcc2a685470746374a11bc01d1b221bcc17a85510a8e0ba409b8a3d007a0e7c67e411583660e7c2dc401d85ea14fc17081590de62aec00e812b0aa20bcc17a823706b602a448980631a260c8c177854d0622045405680ff00c22f9c0bb91e0862304ac00e8237069e01342a6854705de0ba42128443042a0c42212c6f3136e04ac17a853f05c202bc212846f02b203e2212c6f30aa20bcc17a812b003a08dc1ad80a9122614fc170815b157601840318be71a260c8c69a842501aa284c6b68c73003205dc58e43118de630ec4db823705ea157c02686f51a921ba429f82e11a4a185c37e80d102b62aec09d8e26846f007409586f30dea352404582f50a7e0bcc17782e1041a158c58e8197004a009c48989b7046e056c55d806100c62f9c689817706461bfa11bc08b05e60bbc0cb812b06a21bcc012891303ca14b400a86f51a92009c4db8497047a052c18886e902ca042c38c87850f2617c42dd887705c202b4003823702ee23741919230846f07440be420d809a3aec72386f305de0ba410a8e6b041630ea00ec12b062a1bcc37a8d49011633641f28561092600741a3875b0f221c5c5708d57041a26dc11e810a841b1bcc1068c3b01161bd46a48cd90ac200745708d571afa0f94249812b062a0d1c3ac879b0efe1ba417a853f05c2043406180bf02b637b46928a3d1576051c2718536841b007404586f30dea352466c856115c235f46ab804d1d76391c1f2849302560c541a3875b0f221c5c3ae87850ea221dc37482f50aa214fc17982e1046e185c106810b1a4a26dc05b810d000e056c6f6870b1576051405382d903ce244a00ec6f319b21bd437b82f50aa20bcc17780150152244c00e8b1d0af2065a33acddb1baa19846ee4489869e2b82212c60d0f150e8e22184231a490c4601b86f30aa2151c2c591dd074628f401e8cfc84771834889412b8de6154417982f5047602a448986f70dea1be4188812b0af10c4617982e10de6154417a823b0152244c29f83d303a22372095c6f70de6154417982f5047602a448986f906221bd42bd855f05fe04ac04583e903ce05946a486e90a9a14fc17485bb0e0617cc0bb81b30f1e31cc5d18791046212243ce87170ee246a4692848f0cea19dc31e92210c2e120423d8c3b01a20ffc0838425136e138c05f8a3c86231bcc2a8823b0dee1bd42a6836d19b215e43a0412b8de60bd429f82e118da1bcc1888a3d006e022c2a882f305ea08ec054891307d2079c37b85470a7e0f3468980630256046408b8d41196613446e883af0d3a17546ec46fb892e0fa40f381650ac2006c04d83490e1e1d543af43118de621dc17a853f05c2056455d86fb000e02cc18889b68df71bcc2a882f305ea08ec054891301161bdc29f804900960f345d185b919fa344c2c8874686231bcc2a882f305ea08ec0548913006e022c0f383e90dea352424b823d0296006458e810105c214fc0ac8abb249602bc37d865b02ee0f3446e423b8de61bd46a4808b002a08ec2b0856319b22c740f28027004a26dc489823d092e0fa40a5803701161bcc37a8d490476158466c8563163a009448980270aa215342af836b009a0c448ff91dd019d0c4601b86f305e60ba41858cfd007e06cc5d1423b8de61bd46a4871b06221c6c39386f30f4a244c0b2801504761e1438c86f51a92278c58e8027197226da4f1c17f23c108ee379871b0e4e079400a86f51a921ccc0ca8b1d047606223d2c71b0e4e0d9400a804d0de61bd46a482f50aa20bcc05380250046) (ReplayFast.packedGroup 6 0x189472985549c0f381c8e0c1a71a1d381e0d3819d03360a940df913d088a1134223844b1c0e161c0bc817f00260f5433091c1217645bc85151c184c246fc8b7901a87ab0f542b551bf84c233ac8194e078016161c19491c302f20cb41d2817f0ade15b41bd837702ea198433485e90bce12fc256838504ee46fc7038752a37f45bc1a88f0ca37b46a47fe84bf21f20dec222844d074a470c83b4d0f833a066c12981bf1a1d46be10b817ca353069c684c19d1a12066a8d3d0f9233b0dec2229142a33312fc8cad133064d464e0e781789a8b066c1bb8599037e35128c7c32d231b0e94193517f82fe45ce0df8178a2df0be48d65169884610128b1c2f90ab9457608680c8a2b71e0c3dd5157865a0c9a8a6c5690bbe17528a1c3a5238544fe0d5838b0b3544e68e1912f874a0dda88dc377065a444e1be830ea1fb0e2c1bb4d0984a606fc2c38d090bba12ac89950f9897e102275dc3b106413ab62f88e8b98e21dfa723c4091c5712ac3544e27855a45fa705c161238138160b091568e070f9c381463b8dda18ea026c163009930e60b08c3899e30a046784ccb8dda47f23b6c4dd0ed92c6e17e919c926305848a147a782c22c6a3cdd1af12611e460b0914c8e17124438544378de210da0f2c16303c90c4626f831087471bb41d143378de20cda3c3c161199502f605e801c8f0b1bd48e44781848e456a3aac6f522d119de3778676825f0584097412d82c204b2371c6eb0dc51b9637586e48dbf1bac36f46e18dd61b82339c6ef0ce51aee37686ba8137059404d409782ca025a2f7c6f10bdd17b637885ec8beb1bc42fa410b82c6042a083c163020d04160b181048213058c08446bd8dda1af2360c6ed0d811ae637686b88d7f1bb435f45f18de217c239ec7550e791d763c2875c8e571e14395473b8f221cea3bbc79b0eed1dbe3cd876e8eb31e6c3ac47458f361d123bcc7a70ef114de3c385368eff1e0429b477d8efe14da3bdc77d0a6d1d463bd853685b31d4416c474f8e9e0b626fac2f9220505360af814c829f057c0a7409982ca02620a8c15f02a137ce37a91728df31bcc37c46ff82da1bfa296c16d0a59024e141809290e305944384de58de24812338c2fd0ce136460b491cc9b0f059c8e54d6d8ee244e2055c16d015502a60b680a8861f0be418740a782da029a09bc169026d056e0b3815a82af059c0ab46018dee18022ffc6f70bfd17f637b85fc882f0bf420b441585fa1052209c2fd0825359e37890f8861b0be4186432985f60ca2193c2fb064d106617e841888370bf420d46d38de61b4a343c6f50d0d1a1637a86848d071bd434146818dea1a0233fc6f50cfd357605890fc82b3059c0ac46d18de61b42367c6f30d9d1b3637986cc8dfb05b437e4d5585f2484a6a9c29923191cc63cd87309a9b16641bb8d458bbe0e942ec475385b214dc8ca87529a1f343c2044d3b834e066a699c4bf06f51d263a482d89a5f0b643aa87529a5300cc04e805a9a1f12ac684c5870d4a1aac2cb83d58bbe175a195c2fb078e0caa1e7c3d50a7a0f3a67dc5470aa20e746eb8dcd070a1c6a3d9d21119f51ce63d987389a0f11142044cbf8dea022c6888561197d28f636a869493c7278c54e8a3c991f022c37b86f3191d28f63798a3c991f323c3468d0c99db3a6c7508e951d4a32b436a808a99d7082c0ba4cdd88aa0c8252fca5f00c6234a65ec13b00d932b674d85e11d31327e330864a95df1bdc5778c9f0ace158c65d4c9f8dee1bd4685856519792b2e37b86f515962f1c2b18bc4973b327c7674ac78dea2b1a577c6f70dea2bba568cea5195a3b7a567c3b707623a6a563cacf173a2b442b08ac699a71bdc3798bc50b1e2f2265cc1a7033932b62268eb4993f3a6c2268eaa992712f42618e1499231bd40458d3f0ac62c62636c5470a7e1342623c6f70de6022c69c868d19451c3637b870c963b1bcc58e8a9d19421a2c64f4bc39c322f06261837a963b1bcc58e8c9c959f1bdc37a8ace977334445e385bf1a152ed61d28ba1837e176a5cec5630aca2ee2567cbdd159e159c5db4b25842e080a584c6f317962f24583c68b06f52bbe5838b090ac22bba2e5c6d50b952c8e37b86f5178e2f142b08bb4963b349c3468d28953b1a44347801c947b278c684868d1a0d28ee6768d3c94733b0c1d78e989427454c2d949e38de63234649868b192126c6379885f19121a2c64148ef870a382a46ecb250b7a2c8a393c9e7007a230a17ac2f300be0b840e885470a7e0ba413784d10e4e0bd45d68c8d038a1d6a17ac5470a7e134417a805f237a0edc3ad8a8300ce2eba393c5470a7e134417a805f237a1bcc3a381c5076e1c9c5e58bc917861a344d848db8d162d623d2c1ab03391e766da838b1d851e3e5aa868d172d1e2e6de838b1d951dc62e185c101151d6e71184c31da91d1e71182671da91c9e37b8a9d153216fc52b472599de33ac2c78b708e37217c37b86f319b616f45b5858f19b91c6647786f70de62f1454c8d0d00c223dc023804519b6164c5c0470f873216c2386cbb5197e16fc65d470b82c208e408547038036077c01d814a8c4b18942ae46ff83e6029a37ec3fd03f602a237cc29d0da1190e1f984ed0aa9185e2ac87248be71bc42f9452d87f6029a21bc1db0be11096379824b0c5a1a0a1d1c2890d7d0e3e2c185dc86230c041ef838e84db)))) (q (q (q (ReplayFast.packedGroup 6 0x15b40068ffd06b63bf212dc44b1c1a436487c811f0b161a2412d855f23d248c40d18379096a12b4202841f084640046fd8dff2006161c8d682fb1ff20e9c3bd877f23f231c42f99222a37f161c8d6444b8896047c70690f91fed44f60c9821f02f5436670690f908960e1408f8ff6a11f199c1a24e0d9c1a113408f91d91c1a41ee2229138a0ef415c79bc00d1e25383608f844b089a0e14834844523860e946998ff688973cdc706844b1a9b0ebc1bb444ba0ee43e408f844b1a9a3fe283bcf37023e112c6a691fe9e6f43d41be811f0896353422692471ff210749134efb8af239561f785fe8897047c17f8e0d1caa112c77d90f91ffa0ddc91085c3037e46bc3264efb823e0bfc7068e5508963b9c2c890f91ffa0df42028409083a0dcc2e481bf02f205fc79e832d0619112e2268447089641dc71c8e3b068a476272ace551df643e4706811f06ee0e94193832d1ffa15b62f0922122fe15b277dce5521e93bce330907a9dcf066c0ce81bf04a605f410b864d0b8616fc8e0837a9cab11148e183a506ee1114194832d23860e94706811f1caa16441bd85c5097e18fc2b48ffc9cab1114194832d23860e940cd837b037e12fc0bc8ffd02fe3cf2728d08f1ca239541a24e0d9c1a047c2c5825b1a9a47cc87c8ff89c1b047c2c5825b1a9a11348e48ff89a9b0d3c8fd85c7864e11146a642a58b0e45ba136d1e30d45047e0d38f37033606741299209023e0e1413682a5088a11348fe901b04c2428a136c1a70336047c0ce825304da0a960df817d042e48da136c1a7033648241c281bf227a171c222844d088e09b473c82a521b109b61c291c3065205e41d2832d02fe0dec79e84bf203d047e0d3819b24120e2c1be81c5023e35548728445089a11448fd800b1de63bec77380ad1be9047e0d3819b24120df487281a7033648240d3819d033606fc0bc817f02ea09dc2288447089a003c12991bf05fe070c89e85c707120e047058e0d097e047c136837a9c1b40b47068344a37f06fc0bc817d02fe085c8df8445246f193420485bf238312ac35186ab0b2d46fe00591c306520e94196835106f612fc7838f3d8bc215b279bc1a70b16096c8df8f37033606fc8e08179032a004c0058f3c9e6f069c222844d00263cdc8fed1c306520e941ad837b097e47f279bc00b1e6e06548d08178a37f069c8df923186f20674352859aa45308648f051bf8b16096c0d3837d21ca0df4222844d23f646fc923841d2062489e25f8406a37f11148fd844d06fa35542c3916f033606740df91bf04c248960058f26a37f05e40bf91bf2015488e2cc859503521af2910c5e106f2067c2ca86a58956094c352521f86a2466a90ec34b064d486e1a78326a4331654352c6ab0d471a942ab86a2a42f0d3c36ec327074a444c1bb4629838a066a2e3c4b507660dea1a2c5e1054a171c0d181a907120d122e3c1c30dba171a152c5e1033a066c2cb8599054a0704272827d068b0e043a9877f0cd218a42b4856b030a0d12909c3af0641482e1d7831aa4130ddc2e08598a40b003477e52038e560b62900c4ab06f547fe22691d8a3fb002c7804ef180163bc28fdc34f065147de2028305063d47ce68791d2a3d30e141bb4d4d874a35328f2c49d0d05478e25584089a9b0ddc1be8d4d0619478610581fea3bb0cb420e919aa3b70bec2ae51d986f212fc7fc51d39a9a466a8e6c4ab06f1472e8ad86e4a39312fc8e3c379080e46f61be9177883a491a87ac37d21cb3534923504586620c7a2efc64b0bbe3d1e10b8e4782fe05ea715c6610c39387e1d883769c0f343c1874d4d883a10126a3c241045134261c284bf06f117a62c386a88bcf12a4065433b872e491a12dc25b0676179c6849079089a17a2687c32d063d34262f385e9088a470c1d2837b097e40022f4d0f92001179e34481a7227a06740cd81bf054a179c684817d042e193432586610cce004c20285e908113426226876ba172098481845e782fa05e410b817f02ea004c13b85e70c9a192c20284090cc2199c2f4c4b5095a10a4372917b0ed5179e222844708960ca48e1832d074a15bc2b6837b0cd217a42f384bf095a387c3a9433ba11a0cec87a844d21f2411219dc013001643947a3904506a2466219acef7001a3f6212dd1bd1c0e161c12d90f91a12343c0d181a91a4206fc0e7819f1a8e085c151817b02fe177c33086670cd2400c7c78ff922de44c437784b5095a0cd46a6856d06620cec71c87529a9b1bbc7234335a0d238d47d1875307620cd418d45df8ad6177c2c8912f0ba9351e129864d0c960aa43308409096a3532690c1790bba175c1f78d209a1f096c6874d09a37a096c87c8e070b0e34246a381bf033e094c83d86612006181c8b78ff7070a38ac1bc507b8c96085c0bd817f0ade15ac19685911ca744bc1934e478bce1d4c0af816500d2371a6a6c6890c9a192c72386eb0dca19a430387bd1ca234ba6a3c1790bba175c1df8d2183f2469212dce07089a348412d81bf033e3fe4130905884b7381c2268d211a8e06a40d18e391c76161c0be8179042e05fc82c83d503fe080c330866904b645da6a3c587033606fc0bc817f07aa198483d916f20d20e146a64d21888a381c2c382fb0652470c19683a5077e0f0c1bd8377080234240d085910b2615a42b686610c7e05fc90b81790ba234846a384a109ea) (ReplayFast.packedGroup 6 0x11442024e4d876e39160e285c58b8a066a71dd11906fa38ea720cb2502f538ee1bc84ab015e183c89d4e398432080a70ac587089536b61d891e89b5736b46d582f69c27385470982f68ebf19842b746a58356066a333c1f50bfd191e22691f28bbf0e9488745c9834206722b6c44d063d123e1f7832687ab45f43724345a21e3d8219ac4bf234d08c61ad857c83530cb42228328831f2c940be411f831e047c35283d5066a0d140cd819f034606a4129856d24420ddc1bc83af075212ac71c8e3b20d248642de848f0c1e096c20c8445083a19343238309054608c4249800d1a5e1d7c1a3456d870a16448839068868b0cd41ea818f0d4a06fc0e2834506ee48241d283af03563e947b59069221e003478b434587aa0cd40c7811f0d4a0e141a28fbf20d10cd61ea818f023e1a9419a819b035615b42e2c3770b2217222b6c3af076e15b219ac3d5031e047c35281c5066a0ddc90483af035615b67d28f6b1bea123e05890da866b047c057838b07aa07140c7811f0d4a0cd46fa8fbf1ed50cd67df8fa4831f15b40c7811f0d4a0f540cd819f034606a412985c524420ddc1bc83a507660ea425591cf064e470c90c832d088a1bc42de864d0c8e085c151823102f6123c0ca8335043241da247d06d1c8a0c2469784d7091e14da2e2c19b03560bf41c28591068a3da42e483b71fb115b60df817d042e0f542b683d5038a063c08f82fd0d4a0e2c1c28f691f4600cc003834581623ef20c7c11f0d4a0f540c7819b035617141bb9221074a0edc90d83448b8b0f540c7819b03560bfc18a811f0d4a0df42c885c9074a0ecc1db921b064e470c1968445068a15a477986671c1a39421a2c0af0689063e1ea81bf02fa085c0c7856d86ee0e942e191c3088a19320c7c63d023e0f540df817902fa15b40bf81c505fe0c5430786a50b76162c1c5818f0abe178479e856b065a124c3308327074a0dec2e284ab0db610642198e50831f183c1a2834f23f6486c931840b031d15b612080b11c9a485c7a1418f8c1e106412d842b08660c8c8778345031e3bea1a2cfa91bea3dba08fc6a507aa047c1a29075075e47a488d906a868b1a9408f83d5068a41ac1c291e9074a0c9c2ef832d0ada42021a2c3d50d4a047c18a8e3f1c820bfc77392172102178491085c9074a0ecc1938345065a199c2b44ee785fe0f54352811f062a38fc72081bf02f205f40bf82171dce1114325864d0b861b6c1bb9217211e4202773d1fb065242041968f3c8d4b1a9405783d50d4a45340d3819b24120e141c581c5037e067477384450016478c12d514d8d4a0f5405781a70c1e3b9c2228435082d3efe1d7837b0956096c22292129e8708a416e81969c9b0d4490f840d06511a961ea81a7033648241c2819d023e39341ea811f0d4a1dac0d3819d205609848594e4da14a098480e476b875e446a352c3d5034e066c0df811f1dce05e4222817f001647ec194832d06a23cf47a143d59f7e1dac1ea914d0ed63efc726907907aa46a4352906ea3530bf48f483b11f5a3dc6008800700663dc28c0c36523351a963b58fbf1c9a41e41ea92370d4a3eb2726cfbf0ed60f54307924920de39348a6c0b120023f7c92b90609c9b393c72684350c1e106477484ab0696465286dcfdb1ff2495c82c4fd9a2063e8a7decff71fb2495c82b4f81837e067a774c60f0832105c22f91d89a1f0efc90e476b9f7e0f5477480130ed6436c17e800f1f0202bc003923700663ef23b5c0af086a069c0ce860f082e1114918837d061a343c3b54ee99f7e069c1ea80130016003c0ce819b037e05e40bf8175040a3ba4855826120453ba621a82fd243e360c6c08ee9015e48ec8c080cca1df091434150df877e0d4c1934fbf87aa351630782fd229119a6307867087ab047c7df908507aa41ac8f483a524be3db433485df1a8919a608f83d520d6497c7b691e9074a19a46a2d07507623e9c00681cf221e3c62334c11f21020f548358587070a35140d481a306f247a41d28e3f1c82162c19391c3065a1114184914d1de6348426b86670cd206fc213819f1ff61dcc12e8d2ea10f05e42ba85d88bbf0c9c1ad926687ab161c08f916f210e0f54840921720ea446c1d283b11f4e073c2ee43d58cc20f540df81cf033e066c7d385df088a437c83a83b1226201b408e8ffaa1bf470c19483a5065a0ddc2c885689f7f46a47df801321bd3efe8d481a70336002c0df8f4521b23efc877526f8762446a7dfc00f22363e141d283b1221e3efa936c133018d0f560bc817f07a949ae10b8648a4d30d44194511ba2360c72933c00d1e311a966fa8f7103560e2c89f819d0d4a0de2932c25309561a8a931c419061a49862559116a4bf161c0d5838b1a8949768888ffaa4b7111418f5257843244428e0c60f23814956219919a81e303c40ab5249870a47a41d2832706f20cb42558309083a4702922c0af08621062921c42f067548ee30780af086a19c420c830d08be0d2c8ec5237876244c419084ab088a096a8ffc4352335478e255837b074a47fc8f1522386f20df492351ffa3fe443c7ac82611ee547fe7c982611f6547f61fc84a106d5478e78082611e49476626384c90aa947060578418a1b30d4419383a506ee0df45f04e0d8866491a225c60f0ab9096e307841a823f112c70690d921f2047c12d91e9074a0ebc7fc8327065a)) (q (ReplayFast.packedGroup 6 0x1954934839e876b1bd43798bdb17ae2f641d5c68d2249022686d8d5b0dee1bcc2ab85b30b6202f42c586f50dd215442a3853f13c60f446ec913702fa05e419391c3088a2c2406891cf01da03d475580890bde233c46a88d3110223441d583b5092e1acc2f6855f159e0e7c1a891f08d671e4c3c184db081117be2c590db0de61bdc2ab85b10b66154429f89e307a2376489b80bd02fa470c58480d101da03d40448d5b0dea1ba42f783ab076a019c43d88b7117a22e445d82b1047a125c35945ef8b16436c37986f70aae16c42d985510a7e278c1e88dd9226e02f40be91c31612034407680f50112473c7558445064e1bd447b88b111f2221c47d81db047a125c3cd87110f1204242f780090abe2b3c6da479b856614448bd924f0dca13040a646b383b610dc3c487930f2a45ec359408986fa1e6c044806506ed02266ad86f70dea1bcc3748a5707560ed452f8063047a125c52e8a6103ce17c43c984b70f0604242748089137a01546da4a578dee1bd437986e917962f145e48bc707d2079c2f887890f261e548bd8a57047a125c28882b30d6734bc3c186b30dc92c2617782e104512b3e37b86f30aae16c486d85510a9a0e641b88acf1c9d278e37986f70aae16c41be912f13c52b3e05e90db06a22ca24f1c0bd0dee1bcc2ab85b30b620c9c8e1817d02f21c3c01291f48e1f14fc170808501ea055a05ed0db16121bdc29f86f30a8e0bcc17482e11c9e02f46da81b3034a16cc2c2875b0e8e13441378b54817b2c2486d89e3159e376405e87b30aa214fc1e5870e93c7436c05e87b30dee154429f83cb0de60bcc1748c1d03660e642d892470e1e16144f14c1d8dee1bcc2dc8bbb86fa0dda584c6f70aa2436c29f83cb0de60bcc1748b09036616e419b837d1a9a38f40d28da896131bdc05e855121b614fc1e586f30f660e642d892470b0a1c3c5dd8dd11d4a0edc0e28b089777154429f83cb075e278e29f82e905c23e9413789e311bb0bd46ef470f8a7e0b840198df502fa441c04343378dee237205ed0db017a2eec2a8853f07960cdc60e8dd90dee1bcc17a80350b0a1c3a60ec337000202f45dd8df51839340e1be85b8983b436c5d6cdb5001e393a565c4370e1b31c43dc4337a1b602f45dd870d1bb2154429f83cb066e0bd2386cbbb0aa2436c29f83cb010e0be41708007220e05f219bc2f90dee1bcc2c285b30aba0684307860b1d562e742049265033902f605e8771075e436c2a3853f05d20b847088be523aa134413784c304ce2eba05ecbbb0dee1bcc17982e9017a16142d885b3073206ca05ec3370aa2436c29f83cb0a9a02f4386836f02f207140e0855121b614fc1e58d6d002a00940138acb160e1bd40458d1111f6266c1f4812a96471c540854acb838a005417982e91a06377c2df910f1b7a06cc73081a517090cde2a8854d21b614fc1e580bd0e1a0dbc00a86f70dea1bcc3748bcb178a2f245e38337159617940128027119e25540b2823d092e2f9439f8bad04fa0aa4563d22f05b10cde2a890db0a7e0f2c19b40bd8aa2436c29f83cb065a3a841d780bd16460cde5848be51d8102f675083af17760bfc2a890db0a7e0f2c6b68ac702f202f40458c1d1a1502f62c586f507ca16fc19b8d110f26124c3ae8349002a02f2685cec105d20b848d44ac78aa2436c29f83cb1ada3a841d7832d17762b1c19c8cbf0b7e30745838d038dee0bcc1748d8d038a377c8878dbd036639840d28b80983b1bd437b8d0b05f21bcc2a6853f0b0a16c42d9916f0aba0e64307860b22ce11ec60e8d030c2a18fc76c4ea1865a2eec17c855121b614fc1e586f70dea3a548d38b23197e16fc68591e30b0a45bc2ae8e9f0c16198475051e385d20b8475291a984d6323a8d3c6f70de61dc45ee856101162f7c5f28ea522371a340cf4be58dee1bcc2c28a1297bb1dc437b86f517ba16f45f24bbba23615342a8836b21b614fc1e5870d0e821bdc37991a706fa16e40d091e3075e46a474283871776443c90f819aa35315342a8836b21b614fc1e5911b0e1a1d0459191a9243d478e2a6855106d6436c29f83cb22361c343a08e951cfa47cc5918387076e2eec8878dd0a34f15342a8836b21b614fc1e5911b0e1a1d0437b86f3234e478c2c29219221e284c90fc54d0aa20dac86d853f0796446c3868547038a47cc6e583311ba948662a886f70de6151c1cf85b0a3c73a9474883311d81469e2a6855106d6436c29f83cb22361c343a086f70a8e469c8f191f316120edc6e8910f073e217c5dfc5bd177d47ce2a6855106d6436c29f83cb22361c343a081c5235237428f1c54d0aa20dac86d853f0796446c3868741075e0cc458481c51baa46a68878114a34f353473e511ba1b6446c727514d8b0a1a7a88dd0db1653004c74441158dee1bcc2a8854705e60ba408a48dd976e23745944bbb85e60bbc17482e11b5e36a41988da6976f1dc437b8b810b7e2e12563cac70ee22bba386c6f70e1a1dc45db85bd1775441e0778156a1b71bdc926508f8166001a840c2450d093f660b2877f0efa496438a809905a2042a7dfc137052a032a7dec4f7051e04da7d2c4eb09a13dbe0c9817a94432a5408b8a209ed70afc0ac4dcd869a466a2ccc5e10b31372e6e58dcd0aa93da61bb837d22313d860df91ae9e8706fc0cc818e9df711349094ef38d7a3b9e8fc91a29ca3) (ReplayFast.packedGroup 6 0x10742a8854701121bcc37a8cf9073a26d430d8ecd07071bdc1bb8379074a2a747c085da86231bd4379856110e60cb4044859b0bde0c44763823b0c1a3a642ae865706623a1c8cd840d061e44141be8e1f1bad0c4619685610bde00dc2cd840f03c21bd43798d4907ca02242a885470dae1b542f88793062233e41ce919b136a107430d8ec486231d940448d590dd20c4430d8ec5136a3a1c19f83830f0517be04486f50de615442a383a11b6633e41c38589861e3a1a207c6f50de621cc6a48089081e166c2c48ec70daa045476145898d120224306855d022a16222cdc68901121bd437985470a7e3aa426584bd1a79103e2f0859b06fa0e1418782f59d1204563cd80f18dee066c5da837a81571bcc3508253033d022604488cf22ae02aa044c089037e03c417a8be51d4903c608a840f01e202ac196866d06260ebc1988e89061e0e645d641158aa214fc1e583cd0b061d5a078c0ab065a2b82055c089037e1bdc3798a1305ea045405584890b0616148ea866c815703c447d85ef0156045404482f305c20744019807d1b5e0c9c1a880091af903c62f78910815717bc48888cf0112045417982e1081e470c19381d106a2045417c85510a7e0bcc170800711ee0e6405580f0822b02242a8854d05e60b8448389e30cda0e94207832703a20dc408a803305f6001c8e1853f05c20274078c0f10101278e2f78907122319b41d2840f0625241e3d986f50dee15e41ad85ed0dea1bdc2bc835b002624160068d7491ef1bdc37988f70b7117be2f786f70de616cc47bc1a1234202222f7c5ef11ee022437a82e905c2155c2c28659042e05dc135890512221d2a482c2f305de0ba41708e771db607fc1058e5e91ef157c04486f50de615442a6853f05d20b843028a2d0cae18cc20e88f70b0616140bb826b120a1d2c91e8eb5047626d41b583cb23aa2bba482c5470a7e102c26548f7945a02242a3853f23ae05dc48288f70995241637a86f30c0a18cc20e82e905c21a7c135874b11f348f475a45ef91f217bc47dc40f119f0e94336c089037e1bdc37988cf06ed17be17a88fb1daa17bc33648fb85ea23e475a88fb23ae3b6a47dc2f511f23b7c04481bf0dee1bcc330819b0ade15a40d0817f0b720df41bb83a5081e3b540bd85bd24d5103e37b840e91f302240df8be491ef161437b86f30c0e16c4930869e91ab160c2ae474b91aa1d2c54e8c9091ab1bdc37a86f311aa2a743458cab195e158c57548d58de6311c3ad8563162e1a34574475b8dea1bcc3a3cd3d0d1a3292387c6f51a7e2a74658470d953a1bcc63e868b18f50bd604481bf0dee1bcc0cd819f03422a7417a45c98e1a17c21d9ceb906623a6a05ec3310639022637980bd0b0a022434f84ab0cda172205ec3b3017a3a440098e608cdb1bdc379837b06f21dc446745e3833e1dc41bd45c9817a022486d86f31daa1614350869f04a612ac2e486f70de60bd688b85b8817b436c2f180bd074a1a2437982e905c21d1c3ad826f122232a45838ca6817b436c34485e3017a0bd46ec40bd817a470c193817902fa0bbc170870f14ee00cc04380f50cda08a2467c19b0342340a443d1f90ef5178e4438089017a18f436a817d0d12151c29f82ef05c208a42f180b108de134420d45e38d120ba4170826b0a8e14fc265890d192632a21d9c8d502fa085c2f183b3119e0ed473848cf811222c637a86f30c6645ac31a45e385c20bbc467863d02fa08a446a85e3017a0bec044855d0b0a0ba413590db0dea1bcc2a3853f1cde098c47b8cb1195e1a2c65284cb239e0e9445848f784c6151c29f86611d9a26d42658eab097a102431f8ca891ab05f405e82fb011215742c288d39cee085c468c90d04050ece467863d0765233e05e82fb011215742c286f5110e3b7c11d865711733ad422290f91c5d22de87a8376910f46bc33683b51ce919b604480bd24661bd432b8445042e08ec91c83b51cd1178e05e82fb011215742c282e905c209ac24486f51d82178c75e823b0cae3a9c2f2c4452471178e05e84891cd63b0413190db1d721b545d98771116106a60d4856e87c32f7437b86f517710ece05e82fb011215742c2848907c202f417d80890aba161437b86f307663b7c3308bdd06ee19241be85b90342066c2df8569065a0c3a1d9c6f70de6221c6b088b10ee22f741d9819f0cda19ac12f85e30d1a16f45ef45e38dd2022c00e85e50bc61abc358875291631bdc379837706f60df454e85c90b71221e33086d50c910f863748d571d7a3b0436a808b003a1abc35886490c9a1994331844522860ddc1bd85cb07c212e40e181c10ea51e6e54e819c8cab195458445ef897e38ba044c6f30dee155c2d880890bde1dc45dd45ef8de61bdc2ab8a128bdb38dc0058d76886f09a435143b584c6080a044d1af017a436c2c586f70dea151c29f80890c7a08ec30586051d563b542658e6f1d9a12f41da85ed0bde0ac421b83ab081234dc28483e91596451221bc2b10c7a1bdc3798c671a7219541f48d27086e14243c486b3a2f645122f7c6f5003a34fc30a81fe8bdb436c05e808904763aac3058ed5097a151c29f84cb0dee1bcc2ab85b30b6215442f789070bda0d0a2f7c0bd0de61bdc2ab85b10b66022486d823b1d56182c76a84bd0bde39bc34682028bdf151c11d853f0c16132c3798551120a319c2f6d1f500a6))) (q (q (ReplayFast.packedGroup 6 0x196e04e81b500b50c6637b86f3063112e604486f70de632b474d8cf519b60ece356877124424752078c0f11d360ecc207c1a71c7903c66a683770762376488781bf0336069c72740ab815612e42af85510a9a196c1b780ab1d3e0cfc18d86f70de614fc1be838b1b6e03c41e58ecd063317841d78d0d0b260c648cf40f19d3e1bcc2dd926f1bb600cc04e805b0342103c0ce80f124ca3b6a32dc0ab067e444c25cc4b91d3d15ae2f083af197512e637b8377074a0ebc76683830baa161c76d433f8636068c2a8854701120e742a6855f06d60cfc2b586f3097212ac0ce8253153a1a8c1d5456b8dee1bcc458433f81120bcc174856b036a2d7218dc1a3063615342a8855f0cb60dac04480ab1d8a068c37a86f30a7e111419f82fd0ec2195c763866119ae33542ae83111d9615bc2c38a3902fe0f2c577476181121bd417482e10c1a183c7638ecb04d639b4330826318f10cfe22280891d0e3b1437a86f30a9a151c754923f0886108c32b860b1cda330c6638cc5067e3b2a32dc08903461bd4736831b088a1d8491f86570c16196c765821707691d862a3853f086a02bc58d431b81120c7c74c40ab811202ac74c831b136a23dc48380890dea11143b0923e920f02244da8ea90dea1bcc703830b081218cc25e86071d9523de055831b136a466c20e80891d5248f491f8404863702ac04491ea8157068c2af80890dee1bcc2a8854d0a8e0c6c05589b5073a0dac2b588b18b22164c668456b8dee1bcc65a858f196d02ae37a86f303460c6c2b58633083a02ac32b8445247a0c7c74940ab83460c6c2b586f50de618cc2b5841d0abe1bdc37985510a9a14fc05583cb11ee17844588d0d1976164c1b5830b19b523de7558b9d080922c60d38589875e38f2055c6f70a8e14fc17482e101560e942ed912b037e161c265826b033e162454e83830b22311a2c4ceb515a21012055c6f70b12161c05581bf0bad162629f854d08f61bdc37982e905c209ac1bb85910b260dec6968cab153a2b422b5c6f70de6153429f82e905c2155c30286070c1211ec135856b0baa175c1d281bf06ee0dec0cf85910b262a745688d2c8ad7151c29f84cb0abe02242a883cb19da15ac2f083af2416323c568456b8a7e153423d856a86371bdc2a8854d0a8e14fc17482e10636155c30286070c1211ec265826b033606fc2eb83cb076615ae5ce8b1d1da90c6e8eb86f50de618cc20e81a30dee15ac08a819b033a03c40df82530956176c35183a51d4a0ddc18d83ab0b122b422b5c6f50de618cc20e81a30aa214fc1e583b311623a241c283088767066c18cc08905e60ba40da8bb684db496c32b41e18c7e0c620d1c6f703c215ac13681a30aa214fc1e583b303c20f840df80890dee1bd437988f7147217846a192210b26066a47bc8cf07c10ece2a8826d0a7e0f2c0f0832d0abe02242a38e9b07663b0c74483391b060c3c1be83a111ee23ee08f8ece91ef1bd430586591c3e3764887809d02ee00b20f0c26d03c20cb447b86f706ee0e948ea85db037e24340cf426d865a07841368e5311ef0224765837d061e0eaa136c26d116f1bdc2b5c5870bae44ac1d288ce84db23dc2b58eab04da0cb419383a5065211148f488b71d1115ae13681a3065a17848c6919f22fe15aa47bc26d023e183c47c823b04da23dc2f08ece91f30bec8a448f784da0bec307823b03460cb42b5855d02fe161c767918d22e6467a136c32d064e0e9413688cf837e21ce379819f24ca0dea3cdc2190c9509b6044832d06521114379817d042e39b43cd8ea90406094c136479b85de0b8411d846f04511d9637991010d451d6e1be8be107551d0604482f305de0ba41708ecb034e397a249c741161208ec249474188de124a387c63d0dc519b6305847e8347068c255856103c219b236bd1df034e06ac6d0466d85d20bcc04481b50dee1bcc17782e104d21a8c7658e5f121a069c5ab45ef8a8e0ba401981368b37154429f85d300fa0f422cac1c5178916264da88f889271bcc2a3853f05d213341f2d1550d45068e0d1832d232a022474c91170b11068e2b0808b09260cb42af86f70de61ba42a8854d0a8e14fc17982ef05d20b842cd85950b2e0df41ef830f07ca068c0d583850712369c1bd83a50a1a14dc90783270e8239f400a91310136372c04e890a8b370cb41bc837d0b260c3c25cc38503360dec07887711d110eae1c28e9083c30eac0f0808b0d161a242a3853f05d20b84268826f188d0f961c28d5087571bcc37b81e10d120ba417083ab04de32aa1d5c6f30dee07843448a9d18da34e219fc68d01121bd437983ab04023b1410286050c690c46345868d01121bdc58383a50bc6067c5d08ec283c30cb42b083110112166c6ac83e50dd217bc1be84e50cda3b0c08a81e10be21e4c2c48e99061e3a1c19f8783097246522c4c32d01120cc42c4466d8112154429f85bb0cda28e41e58b07197d19b634482e905c24634583837b095609ac38745ef81120ddc1c183a5064e28e22cdc5610bc2163c356858d0b361a34345840f0d120ba4170826b0d12022437a85510a8e14fc643875b073a26d4265459b8d1202242a885470a7e0ba4170885f073a103c4da826b09961c3a207c1151d990c462b08689065a022437a86f30aa2151c29f840f062217842c88cf9073a466c2cd84cb1a7a12f41c18eaa8b37) (ReplayFast.packedGroup 6 0x1a8c6ae82531bde0e9c10142f581120bd487c8e1c85eb08dc0448ecb015611148e183a50de621cc1bd81bf095605f4351821704a6080c736426b8ade3d1c3254237811202ac11b848905ea09ac2a88547011202ac11b8489073a0dd436a86f70dea15e41ad8313120a38da1bac3b310bd0c4e11b85510a8e02240558489073a1a2429f82f305d20dd40da8311099608ec18943118dee1bcc1888b71172e16345ca4375815608dc24486f70dea15e41ad84bd06ea08ec6bd800d1d050dd6055823709120c4e0098e8e8623068437b86f321f61c92135c31104d60e1420185510a8e0224055823709120e7434486f30a7e0bcc17481b506ea2ddc0d3840f0476132c1898e4284d7100c11b82f301560c4424486890112151c29f82e905c23a3c71b823b09963a0c732826b036a12f413181a716a9100e37a86f7046e15e4055835b091217b437a86f7046e15ec2bc80ab062215442a3808909120e74379838510be0dd467c86410c7e314c67481770646004c2ed8e4e86eb08dc17980ab06220e143568e570aa2151c0448489073a217c34586890a7e0ba40da872523ae132a189c4bd19dd0c4611b80ab0912022417ac6f70dea15e41ad923484db0c441ba423784da0bd425581a30d1202ac17982ef06261cfc3a582370e190c4e2a8854701120e7417a84ab153a130c344873f136223bc70e42f58d12151c29f84d105ea0de2188c3a51a0e470a17ac26d0d120c4c39f8c4708060c442f083850b220bd2201c08907661e74654431386f20df488c80ab01120df418983b31d52491c20e840286270df4188917706250c46044879d06221a4a189c4b906260bcc17782e905c2099c70944b98156100e8ce8402862706742c9869284db02ac5e183a523861114136831309720df4923841d086a100c75344b984da0de2189c26d01123adc34485510a8e14fc17482e1073a3a141c28e1904de13441338c8284db130c70c41ad84ce067a079cd8d00163982055c0ab0aa214fc0d683cd07960bcc17782e905c248443ab858701e636340058e5e81e7154429f81ad07960f343ab85870e7e31b417482f3011206d407986f3121a2d5446d8b5a81e706b418985510a7e0f2c1e687570b0e073c0be87410e7e03cc2ab86f505de0b84114924b0cad03ce63686f5016203cc1138c9304da2c742078ca90c7e3292189c0ab0aa214fc0d683cd01121ecc6fa86d6815706b405585510a7e0f2c1e687570b0e3b040e7817d042e0ed473541ad835a0c4c25c808901563adc37b86f305e60ba40da8b830b2a2e02189c0ab1d2a1bdc18983b10bb6073c6ea44b9815612e20d6c6f7242206b42ed912b0b0e06fc0e787610e8216240d388b08b1316245e08e008ec30ba41798089036a1d844838d69076235e23b0c0890dee1bcc1bb8b81170a2e0c2c68760920f002c2c4ce3d076237220d6d211035a241c2c483af001635e2483d211120d06b690881ad120f360c0058e4e835b484404481ad1c96002c6bf41ad8f660bfc17482f3011206d4379837706f60e2c1c084ab035a094c54e86a30e822edc0cd41ad833e06740ea8d6d034e06b2207c089081d23de6538117146923b6237841a919f02bc89d48b1833e02243cec2671c390eae04483ab1d951a963528cf28f2f130c1bc47258dee1bcc392478785e60bbc17482e10f0e0e2c6d383850f0f022474383871b651d8688d8eca8e3716f41bb46a58dea1bcc67c858f16e919ae1c383768cb746443be45958b1a0dda2b5c6f70dea1bcc17982e919f233cc2c781b516e912e604487971d6d103e76381a71cb50ece045858d00390e9e04486f5042e08648e8438388a2102219fc53f05c2055a18dca8114de035c49743198d162a2a136c0890e82099c6918e1c822b16442c78c8881e33b3c11d8eaa8157068c2af86f706360cfc055826d06320e9c2ea858701e20df41c181150766377a08ac11507670ec418e4115822a069c6e440f18dee17542c385db037e0ecc70f80f11bbd0ece37b83ad839e176a1d3c31903460e9418e4383806602242a8854d05e60ba4187865b06dd0c6619f826d01560c6c2af85510a9a14fc1c1837d061e0dbc1d383a5079a00cc18c809d1d4a016c0d08114874f1bdc2ea85871d4a103c08a438381561bdc89785d50b0e0e0c75243198dee0e9a136c0ab063609b41d283770dee0e2c18c8dbd074f161c46785d68633022418c426d81121bdc2ed85d5037e161c136878b06331b5c08a426d8d4a36f4078c379153a067a055c0ab063602242a885470a7e0f2c07883a104da12e41c58da884db0bcc1748089037209b41d783190e3509b617982e9011206e437a86f30dd236d43ce8d5b06ee06ac42f83a7075a2ddc2ca8b7481e3154429f83cb01560cfc18d81a30abe1bdc37a86f30a9a00dc078836f061e0df41d9856b1ab60ddc1d383b1075a19ac1368cd50b1e1ad45b2805500a6285c47688710e0e45043c3426d8abe15442a6836f1ab60c3c1be8377074e0eb433586f305e60bbc33085631d9e09b40cb8af684db1bd435691d50c1609b2335c6f70dea1bcc374808b19a2333c2cac6ad0d6a1984335915b0dbd0ece04486f70de632b474d8cd1076632ea078c0890dee0bcc17080f106fa22c46568e9b0ec237440e883b70b291d8604482f305d21d82458c37d01120bcc1748319063a0ec46ec87618066)) (q (ReplayFast.packedGroup 6 0x12e41ce80ab0dea153429f814706520c9c8cd83e5081a11fc3058659092602aa1f2c5510a7e0f920a3c2ef015615442a3808909720e7424482f306a2065c00e806d028e0c8c078912d05e60b846fa81d102f1051e05585510a7e470c0a383e59bea22dc1e841478de60ba4000817b028e0f9225cc01d05ea02242b5433f9d8236340c08e6080db0bd404486f70dea15442a382f305d20e840de86a480ab14441598752803b015404580af003a01b411b8e2f067e08dc75a833501550cfe11b80ab04763b7c3208237067d10de8bd86e4874f28745488117190503c6057806d85d2151c379853f05c202e202ac055018601b4078834385e60ba404481b90aa2151c1d082f50de614fc88086a3095613341d381150f0e0d0c92341158dee1bcc2058437022a321221bc6f70de628842c78a93022e287a205cb4d13d2045c52443a785ea1a6c1bc4343886a1e1a078c2371b7a02243c585470a7e1344717855107420bd417982e905c206e4137831103560cdc08e8b4c80db015406182370dee151c29f803301e222dc39f8e2f09a2377c09d806d0686176c0df91530e820cda1a1c8b70b3608dc469817c867f234473b43379376293408d8a4480db1bdc2eb912b037e0e9403641498c1e02e2078c03305ea02ac19b833f029203c219fc3370a7e1bcc2a382e905c20ffc05c43378aa214fc1e8823711b905260558551006614fc1e891c305c21bd437982e90292181c31984370a8e14fc20584cc829300cc00e808923ce0bcc17081d10aa214fc1e882f5015602242a3833702920e9c1db839d1ba6122411d867482930bcc17081d10aa214fc1e882f519a635b42c9837680ab030c00e82f5015602242a885470a7e0bcc17482e100aa05242f787651b22012c02484cd07fe183c47c83d103a20cfc8e1840b248e103c19b83a7068633ea1d3c771164e0e9a207c2f5015603c608f80f0874f1bdc3b88bbe86871bcc09d87190b1e2a6a19fc2f305c207442a8853f07a20bd46e28e23076e071466983368293052402a414781560bec2a3853f028d052605582fb0de6151c29f91010d46051e8a584cc8173133421b405580aa151c29f84d105d204dc11b8e2f01860bd43798147029202e404580330096377c09d8a510b222a5205cc2370de602bc05c92151d6a39dc76d84bf1cc2082c6194149828e151c29f84d105d204dc11b8e2f01860bd42c6858f0292022c057921501763ad476d84bf0c262e220a4c0330096377c09d8a48828f151c29f84d105d204dc11b8e2f01860bd437b86f3028e00cc0258ddf02762acc5498593149d051e11b86f70de6051c69c808b097e02bc75a4147846e1bdc04580af0172485475a8edb097e18546184145811215442a383a11bea0e72061c0d1067d022e05582fb000d015604491e6803b034429f82e1003a055c02a401d8aa2151c04482f506ea0e741d08037011600742c7823701560bec17982ef05d20b848b28351233602dc06080c3028a0a24274808d15721eb435e8615240e2cea0a2d20713dd015604485510a8e0bd41ba83a1006e022c00e858f046e1ba41d38055029224ec492894f02be0a24274812f00a61c8c55c9141111a49643d681e707d221c435e8145028e0b64337877a829301541d380890aa2151c17a8375074200dc1ce808b003a163c11b86e902c608f424b8149068605140a3840f09720a24274812f1572450416c85eb0ef512e64f780531141103e17a83b30807018c1bb434385fe00dc52989d700a60a2427488bd025e1bec55c8a8f0f5a0c2c35e86131545052602a83a7011215442a382f506ea0e8401b808b003a163c0a48a5313ae014c14484e9117a0c4e097887124b21c8a0a4c497047a058c2a8854701120bd41ba83a1006e022c00e80d10dd2034c06a83430806014c18981e707d221c4384925923220524326867282931adc35a874f02921dfa189c497047a15442a3808905ea0dd41d08037003a02ac48188a10caa0a24274812f16121c8431e823b232219cc18986130809100e2a8854701120bd41ba83a1006e022c00e858f046e02ac17d89ef051213a40978723157249643d688710d7a23343098615008e2e349068b3a80ab15442a3808905ea0dd41ce82ff074200dc045801d0b1e034405586f50de6012c02a805114a6253c46680d301aa1bec1a18b9316d21954191830b0c662e140408b8d00c6184c6ed43a78aa2151c04482f506ea0e8401b808b003a163c05582fb0dd20e9c0258d5300a2294c4a788cd000e057c09d813d047a079c43880b910ea2cec14182d8874f15442a3808905ea0dd41ce808b046e02ac1d389b50806103c33085e11db63b3430788f8881f100c05585510a8e022417a8375073a122411b811f1d81100e055823b07fe15442a3808905ea0dd41ce8489011608dc76f8ebd0c1e178447c80f0874f007411b85470a7e133420783a70c26100c2a8854701120bd41ba839d0156466425f830b1a3d103e17a83b301a202ac2a6853f0c7a11fc89c43a78a8e14fc266801d046e0e9c25f84039d5e0c4c3058eb4874f28dc4d6823d092e18ea189c0ab0aa2151c04482f506ea0e74244808b046e3ad475388f90bc23aaa17ac0891cda02ac11b8ecb05ea3aa430788f91d860c4c2558e1d04c2178a0c7c1bf031d0c4e0448e6d046e3b2c17a8ea90c1e02ac17d855d0de6) (q (ReplayFast.packedGroup 6 0x15cc8d247578a920b9c34486d102ce05a41c687550e96282c653828915061444159816d11c61bac2a982f10b7617fc65185bf03ce0fa4036816b12fa05b447181671506057417882df03a2017c3ab8c4502ee2ba400c8239013249643a7475781a608bc90181508eab059c0b486910d1a022a3a5c16702d21a2c044c08915111d066cc838b1c3517ae1f685ea8e7f05840b2815f111e008c4e247258a2611f238cce7304163962386c24b0c5e1a1a37dc2270b290fb619483ed23851bde09d80da8deb182c379c5850d511ba62c286070d861a9a36fc42b2335044e08980288daf0d3c2be46a582da05a402c469d82da05ac015469b889e1022040c16d02ce020234ac16702d602c461b467582ce05ac07c8de08583041c38a88fe84e70b041618273011919ce28882b3029d19be14486bc8cdb1074067407787e201da32cc247047e05ea0ddc35b064d06de0db82e503751956017802909360fec078464b800607dc0f580828c87079c1f485f281c708f424b810901c602621e6c2fb07da0f3231dc4a109320ca2313c4d309a2145423391c28c2b00cc0e5807f057a05f2301c603091e4692309c22302f917be22784048bdb090c0bd45eb86e20ca2277c4ef0da101de0f68077014d178e35186a90c0e1b4a2ecc1ef2349045628981148bab146c7b545cf910e1af22cdc4bd080d16560e7817c8b2342d419990a68b130fac1e8456b8cb2197424e86868aab12f41bd4551882e3e9420d454d832a05e208ac49b0229151e84086510ab903d615e80f50a36056a29fc2bd0a3a0f3c1e8815b07da03d419444b989861a52249c44f0641122618f8e0e882305b40b58028881b0fbc2e881ef0c010fd61fa860087cb0ae428b815687c343bc32891588767194c87743ab893a1a121c0c5270a5e14c434682a91de50dd605884710c1a105a1a1c24f0ea90cfe2458106862313a48fc91410d7e099c09742f7810a0bd628d80f5057a055a179c5a10b9e17fa177c5ff05d31b442c391ad0da50b8623c91c284e7337c083427189521a1a11dc627052e15742c386d0846f0e6418741a38bee17520c9c5f70bb104d62a18135086203340648249229d05260c9822102f5007600e8ee8828b00748ec4115803a190a081c01d0f0103ce00e91b081e300742aa40c3803a0bda05cc27105b609ca055c1a719d5022e47b8aac81130464508406d97622ecc3458bae803b02ac0368237003a0bd43ad80f2803b007411b806d1bf202ac1bb83a52386473c45c406d811603c417a80ab05f602242a3853f05e60bbc17482e1000e02e401981b900da0e2c34d8787248e10d42668dab097e0c42036c0ab05f603c400380b90206157445b82f305d2022401981b90bde0bd4045837500da1bdc06191cf1aba01ec34e81151b36388c0d58144818701b405580f105f6001c05c8103199a22dc17982e9011200cc0dc82f501160dd437b85470a7e133418890ff028a06ac06141458e362dca081c6f30a8e14fc17482e1029102e645b80b881870bd408f8db8817302ac03685510a7e0f448e782e10de6151c17480b8811701b407880c3028a02ac2a882f50a7e0f4404591c308f2047c6ee40c38aa2151c044839d07420f94896408b8156154417a853f07a2068c8e1847911f501b6078801d011622dc6f880c300da05140d18dc08187007445b8df105ea02ac17982e107160e146ca8de9006612241f28dc103a237b41db85e10e3101b600e80f1011622dc6f885510a7e0bcc170806d006637041e881d1076e07145de406d8a7e0b840ab854705d204dc1a1401d8dea1bcc00e823b0756040c698806d081a022a036c01d02061bd437980c3156e02ac06883ab047634c417982e901120bd403686f71a8616445cf81b907c223e41708033008a0cfc0e8890f1bb201845f14103875608ec17a806d070a0df400e80d101560bec04486f70dea0bcc174858d0b2634ac5cd83e1037223e42ae810317c23a2419f840d2209040e05580d107561bd400e823b0dee01b417a858d1a560bcc17480890b262e6c0dc83e111f20e142a682ef229e10440818d771b060cfc2068df48207058c06886f5003a1bdc03682f50b1a0e241c083b3046e1ba408180c31562034c2248c6b0c7a2c22224c511056646da1d5c06d06fa007417a82370dea1bcc2a3853f0756491c21a8e2f09a23ad425f8a3a88231bdc37a86f3135e16344d9440f85661b9211dc2f500da0ecc11d86450c7a007406886f50de60bbc170840f0b1a08a4637440f85ea01b41d9823b0c8a18f400e80d10dee1bd417782e1045231aa11dc44500da0df400e80d105ea08dc05586f70dea1534177849309161124208823b24563b7c2448be1081e3af48a785e1135d104675a84111d5d124e11b8445092602ac8e182f500da0ecc284838907160e0400e86f50de61ba42a8853f0f061dfc3dd92590dbe1b8c2dd82c505660ac41e8805f012e12e42c68be300ee243a25cc6f70dea2ac403a89088927358c6b084118dea465a207c0ab07fe183c47c840e881b1bcc2a3853f05d20b8405c84110ec90f862a6853f0c1e19b219fc5bb003a154429f82f305c20f440e883e083470edc5dd41478b7a47a2036c01d046e02ac04486f50aa2151c17982ef05d212e41ce8489036a01b4760874103462d941a88197067e2b12036c0d1003a01b42a885470112) (ReplayFast.packedGroup 6 0x15242c385e28d6b18443da91f90f7605740b484db0d7a1e0c141849113ea18bc50445cf82ce05a41c686eb089205b41798119112a1fc4282876103c2154c178816b0bfe46942dd855f05d21b9404486a30f6e1eec3de84db1d9246442e787650eb615c43c389da8b9f05b40b4889502ba08f424b86770f061adc1ee8d2f140e07642e889f0889305a40b388cc85e7059c0b482f3150623340b482f31416059c541884b0aa60bc42e78ca30bfe0ba447b828909d216ec0b5897d0892329424b823d0f1605b447181e102ba0e3428886e50f761ef43c18d2f07ba076464685d1175d103e288840e85d30b9c2a482e88b9f05ac179897d0892329424b823d0f1605a4505816d11c6059c541815d05ce0bc44688143050a06d45aa414382860fa40f3875305b204a443a84b710e204ec083414383ce050a160c1e7092e08f414485cf0287050c09f82c08b9f0a2427483e903ce125c11e8753027a0132224c78b05e605ac4be8169141605b44718167150607842a782ed02ba0b9c2a486db0d6a08e411a8ae917fe1d6c651838d07d214442e786d30d060d0c47b863d18ee13a424a84488b9f05ac4be81691416059c541815d0c2218bc3168c9711ee138c24885ce8f17059c0b4870b8dd60e3235ac2f311a21b6c35a816b12fa05a4505816d11c6059c54181e10a9e0bb40ae82e70a920bc416c91a310ea12dc45c91f918ee1e7457480190e16325c3c586d30d0e23dc2b884e90746328c1f4858f01362d5401b81bc8f3b0bcc46886db0d6a05b447181e10eb61e741f48ca291a3059c5418169119b0acc1c646db82d20bcc505816715060b9c2a4828105122ffc36d88f68f3b05ac4be8169141605b447181671506153c0ae82d9234612dc8fc88b918ee0d0c3c58c9709c612443ce8752917312dc24a88728f17184431588f709d21af235ac16d11c6078c0f38ae90eb6328a179c1e102da059c0ae81690cce1ad408b827b116a0bcc290852f0a4e124424a849715422a34555878b071a1ecc45b8d2f03c6079c521888d155122de2a78167047208d45218a6b0c5e0d0a3d9c54f05da059c3de87af0dc618f434186110c5622e23c5c16702d20aa41c642f382ce1ad408b816905e6290c1c68667047205b40b38117116a09ec0ae86eb05521eca179c1670d6a045c0b688b50cce07840ae816905ce15243c582f3058608bc11e823514e62aac535875b15520fa41c686430c7a194c55285090dc61eec3c186ad0db718b4369464382ce05a408b838d02da22d41f4827b0a9e0bb40ae84250d0a43bc3568aad0d46157c3088edd0d7a1eac3d68c710f061b6c32142f384ba1ad408b878b02da059c45a81e102ba05a417385530a920bc445b81df03b2079c19b8a5b15520bcc2ff888d0b7617445468a97071a178c1f3850d0da21b94356915a91731af455648b78d6a045c0b3866702da22d40ae878b04f623fc38a88b1802e042a446c55305e215d48d248738036042a3c5c1670de21bbc554875b155519b60b4816b0cd91ad60b482e70a9205ac35a8a350da61e2c42fc62d0c56033a3d9c01903c62b1a3c5c16902da227c17885530d6a28d43338a33047a125c3c591a51462079c3778167139e0a9c0f0815d071a144412a8d2f0f7a1b942de837a8f1705a451986ef0a920b9c36886d30c22059c4e782a702da227c3fe815d0aa60bc42af91bf0cee17fc3d08a3103ce34bc13c81b513d51ad60b38169139e0a9c33386ab04fa1e2c519823d092e1a8c35a479d827e041a35ac6ed02d205b444f8167139e07840ae855305e23b241c685110d6a157c8d28a3103ce17841ea46b582ce05a44e785110dda05b444f815d0f3a28c40f383e91a5e1d4c3d086b50ced1e760b38169139e1444376816d113e05742a982f10bfe16ec37287b70f761ef48c88d2f0cee076435a89f30f0617441ee8a248f1709f437686ab02ce05a44e782a702da227c33381e10a9e0bb40ae855305e21a8c1c68ec90f16469434286871d7e28c431e86110bc2079c37087b50f7a47e469786bd046a13844fd878f8c5e28aa3c5c1e102d205b444f869d1b16006c00c8a150aee278234ec16d02d61a742bb80288f0f00c400c8d8a8f031df422dc77708b51dc60b681671156079c542476582ce05a45438119141d02260b3816901111d860b3816902d6246c08c892e8eaf28cc08b8aaa8d5b045c2748aac8ccf059c0b4816b126e045c49041e18a920b9c34486d102da059c0b4855305e205ac1c686eb0eaa1d2c54188e3194e282c4be851109d21d5c0f081df03ce078c0ec878f19462ba40368667234a15cc2ba85d1194a31dc646849700360f9c0318fd883c305a4505854905ce1a243688ca709d20a240b38a830a220acc0b5897d02da238c375815d0aa60bc43b082d91a5e1ef43d091450c7a1d9465191a50abe0784652857118ee0f9c24a875283c305a4505854905ce1a243688ca709d2059c541851102d625f40b688e30dd6057431f8497193a1e0c33b83e707ba1ab463b81e1191a0c8c74b476582ba34bc3ca816b12fa05b4471854f05da0fa432187530abe125c3428ca48ec3059c5418511056605ac4be816d11c61bac2a782ed02ba08e4117823d046a2ba46228ca517fe1d6c65183e90ec21a14386863d0ca6325c8a28c9d090a456a3b0c55f0aee17cc63b8793092a1e0a3adc55305e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6840d58d990626015a040c08f028e154c2a4812d0742100c0408dc2825b023c0b4814705ce0bc418c81b913d22dc45a684dd0a0a0a9c13d8403029e04b439443198d4a0c4e01984031b850bce33c857885df19e42bd423b834e37f2040c033225e02020f0c3b706ed06f611e84972389051e17781e1011e059c17385490db6178c3518e21037a2a2c2df814714a906f60b3808f03c20bbc36d82e7037a05b417882df04f60bcc26e823b117a0c640e8805f062600dc01d81b914a50c660b382e705e2298c0cc81b514a508ee70d823b1c41051e71082f105be07440a3808100661d0438d41479c3638842f08e170a920b9c36985410aa60f2c0a3834f0c2d051e70d81471c110bce70d8e2102ce08ec55742e985d20bca177c167011e38b417782e902ce023c71682f305df059c0478e2d0a920b9c368831884ab06fc0b68167074a09520f0c08f02ce0b9c2a481e10da238b41778319955a2a243488aba85df059c0f0808f1c5a0bbc179c31915050bbe0b382e98d1e1a3455741e183c2023c0b3854102da0b9c2a982f10db617fc5428a9907a20ba452e807f033200cc0dc8a4e85d305b40b4807d06ee0df402c874083c3023c0b385530a920bc416f83a50db617fc7108aa9156a170c52e837303a207845494255810a09520f0c3a100660202096d141025906f6047816702d2154c17889c3139e1fa40f089d10bfe0ba40de89d483c3059c0b4808f1c36078471089d7047716fc2de85c483c305a40b381e10476275212ac0651b8508ee2a482e70da2161c369816902ce1fa40b5823b05dd07860b38169139e270c04786ab037b1a3c3518e2c811f153c176816d02ce05740b482e70a9205ac0f082f3011e047408d8915111e06f44e886f103ce0fa425882550b760e3436d82a90da21b944ea87b50f7245ec26d827d23f231c43a886bd0be6125c308855f0d0e274a224cb230ef90e068fc86be84ab12c40b482f3011e04740b681670236223c0de89d107d2079c378816b122a078417385530a92095436989d509b609f41c686a305523b242c689c70702124424a89cb221a27121c0c16702d605a448a854f02ba1d443a9917b045e08f437189c113a618f48774255896205a4179808f023a05b40b3811b111e06f44e883e903ce1bc40b5891503c20574308825513aa136c13e86bd0f5a1e0c24884971396274c31789bf071a08d41c04255896205a4179808f023a05b40b3811b111e06f44e883e903ce1bc40b5891502ba1124316863113a6272c11e849709ae1e0c1c682a904aa0b62224c54905ce12c40b482f3011e04740b681670236223c0de89d103ce1bc40b5891503c205742a982f105be26fc13b8235071a0aa416c8d2f10ea1ef437285bf137a074402f8871006e0e840dc89c7007e0cda177c625019d06f6179816702d2173c179808f023a046c22482ef02ce05a43f4855305e217fc17489d509b61bb40b6888f02d624540f0815d0a6e47b40de89c5003612ec4e9875b00621a8c6c544bb82ce05ac0b48915047a042a0dec44902ce05a40b6888f02d624540de888d13a626e411e8019021511260b3816b02d2245424a8497138a06f44e942ef811e059c179811d023605a43f4855305e217fc17489d504fa1bb42dd816d111e05ac48a81e102ba148c1ee83e7139227142e881bd071a26f44e982a903b208f41ea408f85e607840b6816702ba05a417385530a920bc43b084491016270c455878b011e1d9411e84bb0a460fa41ee8a8514fa17fc2e882ef0b760e3452a80890562076414483d489771e2c1798761011e1d9424b816702d211244e184dd02ba12c429b823d02da22ac00b91ed021512c625d82f2811f1e2c0b3844905e605a4258858f011e173e281838c8b1f059c224816913860bcc3b0854f05da1244245849514fe2a0453c838d037a1dc42c785cf0d0a1a1c38686530c56299c5378089050608d415689308b9f06f43b88167096205b4455855f0aee290400c823901361c2439881888b1f059c0b688ab02d2270c2a98549006e00f45008a7a837b154c17881bc8963059c0b688ab0aa60bc41f483e7150a29e40dec5712349023e179816702d211244e184dd02da22ac3b0815d0aa60bc43c1877b0a6e1eb48a091ed011e2a148d2875b0ae2290453c823910e5023e179816702d211244e184dd0ec2078417385490962184436980890746163c19b816702d2270c14481bd006e023a0dec2e705e206f2258c16702da22ac0b489c305ce15243378a890da618b4533823511611126179816905ce15240b584490da612c442f87648963152417384490da618440b6816905e6046444a85cf141a0fa40b3838d0dd614143b08553047a125c258856114061a740b482f30232173c506850502ce0e34375816d112a0fa43b0849703c205743c187bb081e196e2df819e8963057433b84b10cb51a7626c84d7140a443450444498d6a05b40b482f3023222542e78a0d07d2079c0b3838d0dd61124282876103c2057404486a309b63b2476985e11d7e1a743b2823d092e1d4c3c186b70f3e19da34ec16d02d2225434e8d8b00360064501857713b51ad60b6816905e6046444a85cf141a0fa40f38167071a1bac22485050ec207842a782ed02ba0b9c2a485bb0dca1ee43dd8c710be6157c36d86d10112136c3c184970eca1ad434346db85ce) (ReplayFast.packedGroup 6 0x52c43a8491092e1e4c64b808f0bea157c386456f82da238c0b5801712f9143e36083e3110d12ee0f383e90ec512c60b4816d113e282c036808103be079c4f585ab062512262d4874a88f70fa47458de484ab01b420180810dd218442c5816702d205ac1c6885f02ce05a44e182b30a0a05b444a87610a9e0bb40b580890e96136c35c87a30f5645ec63886e30dca18f42dd86850abe379450685730ae209544ed440381021ba4308806d0b16153c176816d02ce05a40b5811b023a223c48a838d0d22140c15483cb13aa09f435d87a30f5645ec63886e30dca18f42dd86850abe37944e885730ae209544dc43cb82d605a442f431982ce05a4036838d139e0a9c333861102ba09643aa82650c5a27ec11a91a322f20842189c16702d228c408b8aa8829f059c0b4806d071a153c17686850cce02040b6816b0bee15cc2b8803104d6053c00c801f11d509ae0b3816913c2045c5214257829a095a12fc0190472026c0938d2e84af153c176868502da238c0b5897d010217dc2b9857115d209560188019029f362c6c486d51b0105362a982f10c0a19e446a860081d7160c536408f80da023c652408b80da059c0b4808a812b0aa4371408f82ce05a43ab408580da059c0b48c4514de04644fe406d810201b42c280850c161a9c35586e905ce0bb47128dfd1c060854105866d0c3d0216042806d0c1e02040b4808f1b32161435380950832107435586e91c4a05ac06382050c3d02560b681690002015c2d78058810b0bb42a7808100da1ba43418e2905ce0bc416f8e13029a053c6f08451012a02148728e08810b059c0b4808100da023c3748e251a9e153c2a4816b05fe02142218ce1133a345c54f8c951a2a28a41bf849704f61db204ac2df05ce059c0b482ed05e2384c0a6814f1bc238a4228854f010201b43748683011e36647128d4f02da15240b583990812382422184ad096a021468b88fd153e3254514899d0cca198c153827b01d6382c04a8e04829f05a40478d99010205b4068814f00b20e646fe80131c11053e0008674829b153c2a0847f0a9e150423d8169010201b43748e29011e3664712854902d605342219250829b0e6411b8be1065a0d3c6b88e171bfa051e33081810add023e040806d0dd2389417682e70aa6152417882df006e051c1cf808f0c1e182c7098e29029a474c2a98549073e0cb412a414d82ce05ac12b414782ce020403686e905da0b9c17882df02d605340a3860f0c16384c714814f22ee101412bc44508a2143c6f04255837a385c1a78488837b1984135414f802238220a6ce250a9e152417c82fd1c12110c1c3808510ad051e03691590101023e3798080810b0bb417382f105be107421191c11c2501b60a6831900da021471680810a9e0bb417385490d9e38940478e290d0604b470b86610e8e34fa096c5830379023e042863d1c4a0b9c2a486cf00da38b418c80810b0616ec6a7854f05da023c0a385d703b217dc343812d02ce05740b58a8312fa329c6548ca5056614443589145047a45f2047c12d175d01b61738549011e1b3c716806d1c06098c7018e2505da05b41738dfd042a082c46b406d810a0c6471685bb00da389404085831a9e153c1768403029e1a1c0dec5f70bad053e0ec816702ba05ac12a825f04ae1a3c4db8abb1a92141403081bd029d09560ec816702ba05ac5458983196632c42828061055e053c35881bd847a480a036c1671c4a153c17686910a061a2c0368a89056201840a7872b0f76451431e86830625021618c8e2d05ce15240a3814d0d9e06f412a808500da1a4420140859c421504176816d02ce0b9c2a982f105be07146e18085079601fc25e80011c261834236841a84ab388471486d504aa100e036868f17cd09560b38e210a820bb40b682e70aa60bc416f81c51b8602141e5817d097a384c34a8228837b38840de8e290daa2f6c12a837a837b38947108d4f0a9e0bb40ae855305e205ac31e8e0304c601b44be8ca719520ac40ec85bf0d62328c300855f02f206f43c28ca4862705a47108d4f0102162c0ae816b194e28444c08caf09ba198424b8e17062617dc6554319837e38b470181b984c6067a0a6c14702ce38b4040858b02d6184404783190c0a380c7148263150625f465481b90566144436a8ca307d2100c3c4924f029a034c101440383ce17c20dcc169141602042c581b916aa16ac2d68ca7190613a4144803d080506e60b48a0b0102162c0dc8285007616a465384e908071b04576812e8633023c04081470806212c18c855d0b3e16840dc8b54880704b471643a18b3a157218cc0811952328c425855d0b06196c710431383ce0fa4756423b8daa1932047ce2d05da0b9c17882df011d06e60d0816d02d201746cc803f007628120a3c1b9028e38b20dcce2d05da05b4173854905e20b7c0dc86cf011f12f40488e128103023c70d823b05ce0bc40da8080837306e4347868b11cd06e647286911225051e0b688e3025b098c7014081837200dc040808f02d2051c0b6805d11862324448837d054e141409684dd04f604bc38e924f029e078436d8e20837302040478e1b02da0b9c2a9854905e236640dc81ab07421d04462412d82da0b9c2a486d11c5a1a3c4654081811e051c040837d02da05a43a0805d034201640198dc300c2066a040c169011e386c0a3816d0102)) (q (ReplayFast.packedGroup 6 0x4c404780e3027e1b8c1c64131822e05a40468a0b02ce273c153815d0296053c16c82770261053e0b4806d02ce1c2a0a5c16b02d202344908235026304a44fd4117824e05a40468a0b00da059c4e782a702da227c08b851f02620e340a5825701321c140a7917b0e1d095e0b58169124205b400b889e829f04c40b4808d1416022c13e86ed02ce273c153816b124202042c5854f05da0574383887523f20b6435d823d0c221a0c047414b82ce05a404689cf02da227c17882df00be01844f981d1011a05a40b389cf02da227c0318a2500c227cc036838d0262049c50580810b1616ec2e8840f0b920c4a098c169011a282c133806c822f05a40468a0b0116059c03681170261050e0b3816900da022c0468117141504c60b4808d141609f4376812702ce273c153816b124201b4040858b0a9e0bb40ae86bf0f461eb43d7917b1a5e08f411a808f13f60e3428886e30f0618f4248878f0d05049e0b4808d1416059c4e782a702d624840b6889f0ffa01b4040858b0a9e0574299852907c60fa41d383130b5a167c2d4808b13da049c35f87af1a5e08e4117823d13c227fc04785730a8d049e036816702d2045e346838c811b01b40468131022e0974093411782da059c036808d022e22d404081690de21bb41898aad0b5216ac548805d007a352a098c16d02ce01b40468117116a079c189808102d2077c19b85ad152216ac356808b04f6162c17483a30f5a2ae4098412782ce01b4046811704f6199c0ae816905ce152409385210a4e124424b84951542023c54688b7071a34bc3d986890eaa18ac367412782ce01b404681170cce02042c58169024e08bc11e823514e6023c535838d0252022c35686a30eaa0e8c3d687a322f6050c2848aa50ca6053c3218312828705b40b3806d011a045c45a815d0f060fa437183130c7a053a094c0810a9e0b9c2a484250c5a1bd4367412782da059c036808d022e22d413d86670102162c2a7815d02d2154c3a78d2f23460b6463887af228212dc45c8a8d024e04a40a187530d5a139c27183a702162a842d4801506160c4c1b8855f0975050e036808d022e059c13d80810b16147c0a585f10626050c0b6816700da023408b88b5010205a42d580c5066d052e02f816700da023408b85410aa616ec1dd83d1152d04a60ae808d04f6468c0938d2f0f5e1d3c92c816d02ce01b408b88b50102162c0b48129012e147c01d803d066e0e9c2d7814381160ba435f412782da059c036808d022e22d413d80810b1605a41f183e9074e0c4c2d485ad01160cdc01d8310811b01b4040816d02ce05740b4855305e205ac541897d11c6049c046814b04ae023c3778497071a0acc0a18ca304be157c30085bb05aa32342068baf03b201843a7873b038d0b560ae806d02ce2a0c0b688e302d625f412b808f0dde125c0a5812702d202041c682b30286328c288808d0b160f74031812903be2d542d5808b09d21e0c3d686c082531d3c3a992590252025a160c60b22b109ce27486c084bf1bbc2c58ccb0cee329c3d085ab1a5e077c5aa425782960234093816d11c605ac4be806d0102162c2a782ed02ba234412b8d5f0d0e157c25d8ca30f0a15c457480310032361212bc06d11a2052c046812702da238c0b5897d02ce2a0c040858b02ba05a41c686eb04ae328c0f381431a5e149c24887af192e1b043158ca684af059c0b4806d0102212c37482570719052e046812702da238c0b5897d02ce2a0c03680810b1605740b482d5047a08d40478bff071a14440a5862d0c5e022c64b84e909221b0461c87ad007600f43c18b55074e0fa42d68ca2829705ac4be823d011e08bc042823915d20b4442580810a9e0bb417385490f0a0f8465186cf04be022a046c16b12fa212c040854f05ce1524308814b194e1b3c046822f047a02141f0808e811b05b4471808d16aa077c093806d02ba09cc2978527018a2ae446882d884e7020417385490c22052c65386cf0b0a05b4471808d16aa05ac4be884b00da153c0b381690e0631dc13984e709c60e9c64b830b0896110a139c16d11c605ac4be808d16aa1c0c63b803b03be18440938167150601b42a7815d018a28bc3908ab900321c545748107068604f404786ef05b1052e0b688e3011a2d5401d81df02d625f40b38a8300da13a40a5808f092e08f43c8813d04e5052e308816d11c602345aa81df04be328c376812702d625f4036854f05da057434388d10f0a15c45748c77047222e416c408d8c22049c0b688e302d625f40b38a8300da02042a782ed0296022c37684e905820b440f181e715d2328c3c285ad011e320c24b83e3007a02347058721027e1c5408342c18296022c0b688e302ce2a0c04085410aa6097c65185ad19060f8c01e82c124b2025c02f806100c62ebc64685d107a10b060b688e30102052c045825f194616b464181270e4604c212fc4e90dda05b4471816b12fa059c541806d0102162c2a782ed02ba05a416083e9011e1a1c468855f1bca1e4c3ca8c7110ea097c574834318ee0e3424a85110efd052e093816d11c602042d585af1946320c01e84e702961c8c046414b82da238c1f481e70102162c2a0855324b231c443885f100be0edc2dd83d11919049e036808105960b34142812705020a245aa8bff194e16ac651856f02da238c1f4816b12fa02042c5854f0136) (ReplayFast.packedGroup 6 0x2641f18a050b52022400c868b0719006608c816902da22540ae87610a0a038c04c83e3140a16a404485ad13da00640f1858b010a1afc09e87a90e2a0422071c16909b6136404485a91409026600c81e3012b04a429b920f013102160b68169112a162c0ae852907c628142d685a913da022469787af0d7d0136018806d01161d8411e8497010205b40b381691156270c26e80851482006402683e307d229ec542808d8b5a0cdc142803b145d02160b3816d115601b40408169010a1dc40ef83370b5a29ec1f1804c810b022c0b38169138613740b688ab006201b43b0823d092e1bbc040858b02ba0e34281808d14f20214047804d07c60fa41ee8a7b150a29f42d685a9081a0cdc0448a55050a1afc1588ee6809b01b4045816702d20e340478503138613740188761092e1bbc040858b0a9e1504176815d05ce152416f816b0f061eb41d180890d9e161437a86a90c1e0134068822908fe0c6a047c2e70a921a24367874a810b059c0b688ab02ba157c2ba8084811b006c1f38448810b11ec5424063802a065a018c08b00da02042c5854f05da05b40b3815d02d205ac018811909ba046c455892f150e023404283430d0e1e1453c855f00c62a1424a86f11bca1e4c2e78782810b0234045806d006204640b3811b150e1374040858b02d2154c178861107960e3404485030e960a2436087a322f6021416287710dca15cc2dd8600810b1844018806d0116046c08c8167150e0f2c044828909ba02042c586c10f5631c43d1917b02d20e343a58503011a05b4455854f05da021416186e30c7a1a142af857300c617d454240858c2200c4036808b023604640b38a870796022414484dd0102162c36087af02d20e34375808d02ba34bc04782ad0109023e375816702ba34bc158817714a90236045806d006204640b3811b150e05ac497816d115602040b48a410032023437483cb071a1d2c2088d8a811b01b40458031023605ac0b38119125e05b4455801903c62a1c40580810b16153c17681690d061a1c031808d013600ec01e833714f616bc2d3855d01121944327860b05d20c6c07e8df6811b059c0b688ab05da153c34380630abe05ac497801903c608e438488750e2a1e4c2fa8a850ae2045c53c406387d20f9c542857114f100c6045806d0102162c2a782ed02da05a40718255011e1a1c04680950ec22254018806307d20f9c50685711405018e0b68169112a276c00c81e302620262018c16d02d222544ed80190472059c4e182ed0a9e1a1c2af858b00be04ec0318a07006228346f28793096e0412018c54102da154c0b585710bee00c41e98d6b08f20ca2098c16d02d222544ed801903c608e4176854f0d0e157c38488750e2a1e4c2fa8a0d0ae2280c08bc49502150256176854f01160954343855f011e18f4036808102da059c0b4816b023a223c48a8117137208e40f18019012a27442b885f7006227146c081310e660622098c16902da059c44783e702d6245424a85410aa621d43ae8099068e017c18a83b907a6272204ac16702d201b4045811d02da223c040858b1bca1e248bd838d0d220252046c06d0116038c176854f04aa1a1c2af80810b1602341a1813f02da05a43b08895141a04c4501413f85da153c04582550d0e157c03680810b1605b40b3816902d60474447891513a22714098c1e707d2379424a801b0f2621d43ae809b00220d2208bc08b00da059c0b485ce81c7059c0b48765023a274a047c08b0a9e0bb412a8682811b022c2a782ed02d2023450782550f090236045806d0a9e0bb40b38169023a274c2018784811701b4040854f05da05b40b4808d0ffa282c44f80e303c6079c4f083130116023c3c28573029a1a12045c08d01c601b40b48a0b02da227c0f38313022e078c4f081d913e60b440b389cf02d6248424b808b0212034c09f408b811a038c258808b02d205b444f81df13d602040368a0b03ce0c4c2d68a1d09ca0b342c5871323f2050c35f412982760504093d1830211045e0b4816d113e078c4f0816b12420bb41788015003628542ba819681c7059c0b4808d139e05ac4908a0b00da045c071813b02960b2c13b89fb0252023c24b8107010205a4046811701c6059c4e7816d113e01844f98a0b029609dc4fd8129011e01b413c89eb0b560c4c1c681310282049c153858b0e221c5c8bd8c71029e17d42b1826a8297059c0b4806d011a045c07189cf071a1bac09881410276282c153816b1242153c176815d04ae0964047814b0e9223fc8bd87150dc6042431e84910d0618ac5154259892e08f43a6425782d202340b6889f02d6005c490414f82d21b8c320813f82ee27fa098c16902da023444f8167139e038c036813b022e282c153816b1242057417385490d120964367838d0dd60c640478497047a23fc38a80170211038e08b812702d20234505806d02ce273c153816b124205b444f815d05ce1524071868904b21b3c1c686eb0632023c11e874f24b2005c04c40e382d605a4046892102da227c00b8117024e05a40468a0b02ce273c153816d113e02042a782ed02ba026443a813101c6023c341814b084a1ba44fd8d6504ee0b62071c16902da023444f812702ce273c0b5892105da0b7c07180d101a608a44ff413182d205b4046889f024e0264382917b10ea282c0b389cf054e05ac490806d0c7a))) (q (q (ReplayFast.packedGroup 6 0x141604561815e41020f0c01303c10bce33c82f30afe07e472a454f815a3fa2287d1ed0f790ea60568fd2874f3944211900284db02b477a41e18a9e078468483d283c307842a78005070a143c80092050a3e108c182826d023e1582136cff507fe401c04080b9097a098c1da84091c8231dc06b802712f907860f0850f07a50786287838504da07847c7426d8a9e0e14000826d0a3e12b425a8401083e37ec6ff91e9074a0ea429b91ed001a3bf400883a702723d522b1c4231ca115862c3813f0aba181c84e450f8a9e0e14287454f815e14a2299c13b02450eb61e383ac875718e4319824b075514be10c83b4843f087c12f452d84c21092294d05b09663fea19bc393066d0f16000809d0c2a044c1e281af0392015c09980c2878b0274000910f00fe0f140ab4527878a0f04078447388e60f148e14307860e0de21f0c3c32385044e0c881128363027402c41a38362068a17bc32b078e073c2ca91930a420f8417b452186560f1c0e7859523260bdc01283268a3f41ec202450f897e09b2231c46306b30d6419445058cc211443cd44d5815a3f0a269c2450d0d1256057849489773fec0588fc0896709841ee8f43033d12c622790f8895f02bc80e4139827244d2244c0af0911125e0578496894f02bc841449f8846489a24bc0ad1fb912560568fe6891302b47e4447f8a3a055a23ec1cf1a4111ee014852d005d112e8f687ae889302bc8524425838a067a208c1bf00d9100e814826121610fa60be824102f10f860fb838c87bb09840ce43d3815a3f021e5c44f23ed0eee8b490028767098c0ce43a781ba0384117810a87470144067439b86623c6a1c6c17902fa09040cb4361844e05ea199c33306390d5e0e7910e8687113c18f433f8a72150c23e4337873603c2191c10d245a175407b41b1837606540bc817b012a06c218dc215052a032218cc49f09360324021802a862705a40b6805680ab057c02a4311844a0bb60e6817c85d30ad406142d582fa351c0bc42d1832a05ea135c2b504d50b3616d82e505c608a40cb817a858b19843cd410f821a043c076817b02fa07ac0cb42a7870a3532138cbfb062e2fda135c2b702f9097e0c8817a84bb2fc453280d512b909667cd83af1f29095e12b8a6901a6259a12bc0d901ae24b212ac3bf0bf2176a0d8c32303620c8c2c083ef0ba217fa11ec45f06ae0ca211cc261033d06c60f78580835f06c40d780c283cf065401741e388be0ca20edc44d080907661ab84650651068e1ad83288327113c822414f84c644720a6d14f094e127c19240558dd601520a5c6eb1c4d050e378847a82830a2461c401983b6006209fc58722bd04f611a833e82631bb43d3404d8c5a013201cc24f007104ae220919a82530d8436f411d816223b208cc5830325045e2c181a2820b182c32e40e3849e1e1204dc4a5068502661288270812b12741d9408f89fa1be2046c4ab088a106a045c3f1014d02262fb857a8103135429c84d280db089c0be404d852e092c36785430d0d00e6251878480630a4434c86ce803317042f9401782ce05a4036838d006201b404580190236059c0b58169023a245411e849702da223c37780810b16057434885030552005c4ea84db04fa1afc3d687af0f0634bc1f183e903be271c4e885ad066d005e00c82a90116140c348803100da046c0b3816b02d2047448a823d02da223c37780810b16153c0ae8553002e136426b89c7139616a42d789d1066e079c13c84bb1a5e157c2b087bd138a1b94371830b0b7a18fc1b589c90646273200bc08100da022c00c811b023a00e415485030d2200c40b3816b02d2245411e849702da223c37782ed02ba0b7c3a8853722f647b4371863d0c82270400b810901a208a201cc16902da059c44783e307d2271c2d489d08033022c0b3816900da020400c86e900720464405838d0a0605b445584dd0c2200c43b084970dde162c0ae804d06fa0f8c01e8783098612fc3d68dbb1d661ae402e86090b4a0222026c08b00da00e408c816702d202041c6850302da22ac26e80310ec208f424b86ef14f60134046816702da22ac0ae8a8507d21122042d1870e2501360b3816d002e22aa01cc08b00da05a40b688950ec2005c0b3816900da020400c838d0116270c282816d112a18440188761047a125c377858b02ba00e40268a0d010a0b340ef89e70b5a16ac502850f011102160b4815d0ec205b444a8167138614140268a0d056602541f1808509122812026c1e707d2025201cc06d01020064374808b096612bc0488eb2803300c4036808b0ec208f424b86ef010205b40ae8169009a141408c8895003228340f383e90072279c047809509b6136404485af1409023e0b4808b00da013408c816d112a005c3b04039811601b402681190ec20264036808b009a04640b4816d112a006450683e903ce00c43b0823d092e023c09d81090e2e496401c809a813305a40b680171129023e0b68169112a0fa40f3812a803305a4045806d009a046428280310ec2125c377808102ba038c00c89db011e14dc8f6816d02d222543b0823d092e0bb4178810b002a006c0cb85751405023e045806d009a04640b4816d112a00c43b0823d0dde02040b383e3140a16b44f381df071a0acc047808480330204036808b0232038c0b68169112a14140188761047a125c377816702ba) (ReplayFast.packedGroup 6 0x2fc0608299051e0a7420a86a3060a01e40bb80070f8a1f4c3e486650f8d0c1602482bd01d2010c0ab8539017e04dc147829d05320b94060851d0a2e14f41878179004e0c140ca85450a3616e41c786008a8b059446088c9118e230c34e88ca8a3718c472481a51b610c3e07482bd004205540f4c07302f1010e02482bd008603a40f4809d02a907a6024804301d20af40ab8049008602cc0748243057a05740b285170a3a146c05f80c10266055420a80c32206443c3e7864b0fa21f4c3e481e908021f142a287c68087012415e816302ca010c04e80330f7e00a400380ef02ae14740bb910e8087012415e830f008601440ac85170a3a19b40b187e30fce0dcc3f2466f8fba06643ef45938fc2001a187c049057a058c0ae81650cde00a443f817711020664333888484270fdc1cf4171860239fa024c171042601240af80b30d5619dc14c81f3009e06ca024c2130092058c0b2815f10f624a4027809f061d084e0b8816302be084c05f87db223d084e0b8804902c605940af8213013a1a9c43d421382e2012410980b3018219dc0508023060a164a33bc16502be1f0c003459382be008c18685930cee1a64180880f000d1a6640880068cef2034003421382be058c333892f033224ac49681770d32249a0b8c04902c605740b2815f000200cc0b8821310f6027c038892b033224bc14782e90ced084e024821300e21a5601081788b27368c0d28e34842705c4024803302ca057c2c9828f053a0a5445d82130c63069c0d58d9c8427057c0b288ab0332229c45482d3059e03040bb88b311461864049816f0f52458410945938a6214ac16982cf02ca057c09b80bf018213ec27e88a9116622bc45d85930c32024c3d491610ede084c214816f0602228c01388ac82e30124019816302ca057c0b8887b114a0a643524171809200cc04f8171061f0a640d9417180920284019816302be24a40118171060b13ec1cf80c1233505c60af81631252012401982171492036c0868d93070e0c3c6f3404982be085c34a80490d520084011810d017e0304182804302e2291c5258631061a29241808da3001e38d2318c3f70c620b94053417182be1ab40b98171147d1ab606d8de2860b012434a86a9004202fc06080b30046057c35586ad05f22044402880d101205bc1828e348d5b423c34a46ab900e001a354c16502be012445286950486085c08680bf0d5205dc45381991156063407946a982be059445488a502c6228c0b78dfb1b8e1bdc6f1454582de38fa024c6950532151435280490d4f05940af87c3211d1a960b2815f1b2204dc05f80c1116a13f445488b311761a748aa88aa8d3b1864298852b05a60b3c34786bd0f5245843b78211085209840088d968d2b058c0b2815f10f61a742a2c299009e1a542a281368d3b05940af816310f60b5c16982c70a4a057400a89290cce24bc0cc892b02ee0aec0f681d1124e16ec34e80c3052a24b40b781870e6237ec3db82670dca24ea34ec15f02c624a411f892d0d3305bc6fd82611c611a5602786fe8cef3ef4065463180a218c2336c09d0cd919d615e85170c3e055a337c029048207c2336c2bd02aa187e077800687fb0ff430f466582de190a0f8c299018607c43324667851e4552332c1f30051198e0b181611242248c345892485d308fc174465b8d86193e2c286a089ef0734309425d818e032c27b813684af095c12e464d8c9a12fc26190e28c9b40a425e901c8c87190c80384bd1ff5190e26191748a7f14fc28e8f6b02f911fe80286d5200101fe03f847f010518be13b862e8c830ff4300463f8e021ef2318c4fb026d18be11987488c4b1cf43de40f9821a03e230fc1fb014d185e30484188c2b0aec0f780c28c07129433f45ff8c0e18e431984a504961a1224cc6090866105a08ac1152335123e1c3837887f30fe42d84115a48e045420c435386a6123c2bc43db84c63c420a5c50902950c6624c8318828705940a14135815e04d20a0c6ed028100661ed80188be30ec424945e385f6440a12ac3ad232609542edc1f90c05173e303858523b5172629d84cc8b7f0a3413442f383760d6c17945af875e0c722d3c6c322d914ce226916887a7181c29943cb815a3f6a195c30700260f4c009830706560f2c7fc45a5844a072c0be40db82be058c06d45638afe07e42ff4521815a3f1a282c1cf0231126e2279212860f12fc1838406892f0ebc699432b87fe0caa1b8c1f701510cae1188497066a16942bd90190ade141480b8563202909561e3832b039e1484193849b04aa0dc22d2c1e12021125e118833509a90f162fb857c8463004c1e28497043208c492e43c584620f1484444978462004c24b43a7800a46fa118c3350b4a0f14009823085ef0bdc2fb83ac8477114491c423183c23ffc802821908a208c480083a70a0a08ec8034505800a167a118c45103c23ffc00285830aba48e480386070a0a08c47fe45058a0a400a118c1e11ffe17dc0068efd032a08c22d2c33500260f4a2cfc58523591606361869e8a671b0c31c44a7899a005a1e2c5810b3e16940088013001a129c2b7808101a2098405c80171eda422c78c84c3078a14cc7d344a78026167c0f084a68b4b167c2d0c0131ff5167e19a80130b3e15bc2bd90068b3f07847ff458f834a06722bdc4bd0af5160600984b307a515ee8ce92388adf)) (q (ReplayFast.packedGroup 6 0x5c20b4115909e157200bc017022901e600b807882d7005c30a407b802e01ea0b4c01705d1059e00b833682bb005c2934155802e06ba0a2c0170ca9007600b801c8207005c0a240f1802e040a074c01701e1030e00b80c281b712f41bc40b7816e079a051cd1d1a3e1a3464b40a185f204fa04fc3af1781005e00b80db0145005e2a98549002e0e7c1ce80a101d2027a06fc60f22b1005e050815501be3694731816d02ce05a417382df002e382413482610e4e102a00bc1551cc60b9c16f8e0904d2098400b84ab06f201040904155802600446cf80df82da05a406f40f5834a0f72074c0030625036e05780da81cb0cb48cd40df8142017206dc16902d610d406440b3869e466a052c1c50b95028e2a082e70a920b7c05240a181420bc417381b3036a05b40b480590006027e05185850aba028c2a085490c1e133404f40a38a82152426880a2814b09a425340a3802e0b9c16f826e813f0b9c16f809e814306841be819d04a6473400b409f84d2005a045c1110876032203dc079067637340784079887210f407840778946179a037c17b03d605f2034c18d039205e201dc03b19e1012630080eb2349011613382631fe9010e11681fd0421009e284868d0dc61ec435e4025804a43cc261902a804b12fc25e90368047010c01180450092010c01180e902ca058401282bd008a01a40138007016e085c44d80af05ea055c44e8517113e100406d8dea804f010c011804500be009429a82d7058e14940b0816500f201ec037889302f2226417a889d004e225c45083170b860ef40e3873d0ed101a63e08049804207a2011c0450086090c012816102ca057c00a888f0fd21cfc0108023013a027c0508049057601dc03889c9000e03948c9822902c2057c4dc85350a620b5c169806913a218042af857f0312194c39989cd0eba0c5c1a3406982c2057c05b89cb0aca01a43c68d670b7a275a041c317077901a63b787590e6205840af87e90a6a14c429582d705a6062c1a4832b18b602bc21389bf0416399a024c02502c2057c02181650d2a223a022c043004a14d416b816102ca057c00a80450092223c39f802107fa26e44e8856500d22724045807703e626f44dd80830e621e346b385f5038a06ac6c7408385ae0b4c0c4406982be058403489d680d707b40e840698aca14d416b82d30b7a17cc3ca873503110116021804500d20af4074851d02b501a60228043004a05840b2815f111e1fa439f8021014a028c4dc80690abe15942b389d113a6180425485cd0a8d01a60b0802502be010c0b2888f00421cfc022801502c2057c4dc85350a620b5c16981890e5a1ccc39887390eba1e341a38315079e05840af89b9074a0b5c16381650b76359c4e885d1137a01ac0e34045808600940b0816502be020c0598023064e020c034816102be0094021804513922734076815f02c6085c1d880df1b7d01a6021804500d102ce44780f51139020e22291c3008600940b0815f00921cfc4e4831700d3373c0218165004a057c0b0888f004245cc03440498086011615e80e902a9010e012816302c2057c48a82bd00860554012804302c2058c0af8915057a059443c87d901de001c024891703e60114336404982c60584012804302ca21e402483fb0106029c17281ed123206648aa891a810705840b18165004a21e43ec815f122a03bc0218007057a011c0ac891d0a2e14744908373123d01260b18161004a1f640af891501de010c003816510f200bc0fb81771232066448d8d870a7a145c28e80a71242247c02383731239010e0b08163004a059443c815f122a1f64037861f02c2058c012816510f2057c48a80731232010c48b819912360af404f815d0092030c14883e5013a08a428d80b90c164532024c16102c600940b2887902be245403989190086245c0cc91bb1235010e0b0816302ca009443c809d00860b8c182404382c2058c012815f122a0af40b28879013e0574061828d0536027411481b702ae05840b1815f122a059443c8075123e01cc48c85170dea2494331838f0b863b42012c16300920af402180b3030e000400280ef0cea055c17a81550a72147409b8299051e0a7405780bb0d46020c012894b128a25244a3894f08021a447584083805205dc0414025808601240c382bd01de055c29c81370a36147417a91c3000a000433a828f053a1a8c172853d02aa02cc0b1807302f20e3c0ca80250c0207c40cc895912a625544ad8957062e1a3c75141f18d46058c4a8897d12f226044bf89830b821a2c768418780920af40218187052a057411f80c303e2027c0ac8539026d07c60598049052a058c0b28667057a057411f80c30c9607c42a241878166010c024852b05ae0b4c167816302ca00541878665051e0a7423d85930b721efc441887f110a151443e888b0c6201e40b78675030e2224397868f070116e623d8665051e16e22c9c47b0cca0a3c18780b30092058c0b281770a8a01bc2c9447b8cca0a3c172830f0166010c02482bd02c6059423d81770cdd11ee059804308f516e618780b30b720122337c5450cdb029c29e81588ccb02cc021825c8c9707ac01445b980e601bc0b185938b2619bc0034545910221fc0cc8884861f02cc0218049057a057414c81f1060b0bac0d940b38092010c18782bd01d202cc0b282f502aa055c29c8517026e) (q (ReplayFast.packedGroup 6 0x10045bd41b596a6230c4f38b51090a0f8c14283be82cb140c348811b13ca27644488165086d052e4f0837313bd02d61cd814b04de02d20a5cb031446083c60b40b5816a06d4115814b06e628dc0188b188457300c0cc8baa841f23cc5bc803b846605bc01d41b597320dcc5c2414b944e2c2c018c23305a5007e00f86850d02150c310855d0b3a46942fe82e50b0e14f200fc2eb05c608ac128824b049e09148d286010b3a16a42d585bb0aba1884301867f0a86120c24e84a30d9e00c418686890c1e1a5c2a0801f029606d46018ad91816305c61a8bf5185230bc13c82a303ba0f7c26c83010a0210047408752836b083c0da8c5118aa31a462f81e718c9083e5818b1916222be458a81e787be0c040f341b583ba05bc0da8c9b18fa32a46508c8b08020c0483541b583fa38cc107414b82c625dc4b68941130605bc0fe8e30803f15140da801f02960a6c32287191dad0a6e0b1893d12de25cc0b784011c7d052e13f85090dd60a6c0ee814b086e311461f8c4107be0c048c544378dd60aa421b862e85371bac14d86e50f761ef469781d50a5614d426c84df161d14d658084d715f914ae375878308160f7c57d840d15910a6e15482ad15b5007e28486eb0a8e1b943dd829b003e2b5c56a84d907be1e0a14dc1630a5614d44ae896312ca0c042a4401f83ba14242a386e50f7a1bac697827912be007c14d454785520ab45f4429b8a121bac37287b70f7a1c54697810904f2035c5f441b58dd606d40ee8547185630444b38bfd0a0613641ef8163055209e43a941b58dd62b7c57f829b127e2c4c15683df02c606d22a3c27f03ba05bc2a38c4318c225c4154850302c610ea2a3c6eb055a151c64e8c8112f6140c26c83df02c61d4a2a3c1fd20ae418c8b4905a8a8b1bac2a28c4b180a261c63a8af302c607740b7820e8a8b1bac284854517d62fdc5698961055a09e40ee816307a915162a38ae315ba2bc42a28af48a8f09fc0ee816f0aa6151c624854b1309154e62689890a97058c0a545478a1210048448e3f0c8a30f4154843a8a8315045a48b3b17322e4c5bc8b5b16d22e340fe8401060242922a0c541167e2d7c5968b61169615145b145418dd615044a48b8715822dbc5c78b3502c6007c26f83df0a06460c08545418dd614242a383df0a820f7c375830109be15244a18b4702c6462a2a4c5090dd60ab43228e8d2371151e5b68b7116822d345978545880219140fe90c88a832d144a38b89055a19140b184d9237114f636786d10c422352298c4f90b461b4210ac24b0c5a0852292c6070b0a1602275c4330c2d0f0e233842f01d10c16304801685ff155c31b42e9821a03da0f9c3c303e508fe112856a847b004c0068efd0a4a08f41748013060a00cc0068f171dda0ec417f8efc847b08fc009800d05d20c1477e80331dda08f48e183a505ff47a417f423d88de04d411e8f1f076e07142e282ff97823c7406f8f22847f004c00682e9060a3bf40198eed00020bfc78d84eb1e2e08fc7908531088a11bc77b813b01c208647894531800210b62f585430a7610b458d423f8c1a11b4194823f0bd513ae009800d05d20c1401984eb1dd9149e09d918480df169403780c285d3003400982e91dfa001c17e8525860e3c62174c2ff015e0ba2278c1cb0c25134628984d089d70ec405e44dd85fa452a1fbc3b11c8902a637e80a907ee16d2253d03f023e40e2245c3b108b32eec923441b8a961cda023c195008d105e23683ed88360fae20b91c307da1454275863b01d10d9611780d7020d06860b181a082d30a2c0b441ed8a0e122c0b183d9062e1d443ba8458816f14541f580e880e30d3c2368328808f05e417c83652302355405b802d07ee001c038804703d91066113806d1ed603fa123c61304460afc07b410f821e032c0648659094d05160868419082e032c064846b052a13c410a824702890c6e18d80ca894f0a5410a4465888a06f21acc46506b109ee7df80c8848307e412080c282a3140c375816104f6054223dc1f901c615cc024443d8b0e175a041c3d9010510ee375827702a31a441ea4067a28a18940e340198032019c157815085b71b8c31f821a83a30b6c17281d083db07b40534439a2461b5c12791e523f509ce1448272881714341fdc3d90f050f76246830123110f3e2b88df2877f00f470543bd84c643720dac503239506ae0da8f5503563ffa1cdc39b077a286c26b8a1c877b136426f8a2a8737138c27384dd19c50e0620085010f010d26279834787e603a202cc0331a520a6402c433b8952094434140838a0e020a19bc31701ae1172189c4db0d810c3e10084070c321a4a11ed0df047a03a423383e0861306ac89f868f03390c1600680111dc50bc60cf81bf071d0ba678c8f15060e3bf20a8d25302a10b9e0b7819a85bf3c5c1cd8f1485af0b5c7928f2706623caa16bc59106720d04851428584f60a141408b2a85a705bc678429b961a137c57f429187624802121c4bd0d3508fe250841683e70efc07441f18732491a0f4c00b1e1d079e2008e81231506de00990a4821708d4085412f825e06ac0d29096836b06940d38f5e835f140420084850e3e1df20d0c48b0ef5064625180ce802f02bc21a801681f302b407c418d831a0644061418b8c1617a20c4c6090866005a06fc2fd01bd061e8208263201905b61988308802f) (ReplayFast.packedGroup 6 0x302c5fa816307be035c1c04077812618643d4871500ca26a44d6898d08020c04870403f807e305c4c9808f19f900fe03b8c1519d22644629803f00c901de03b8c13131e023e032844b012501de281868b228a1ed43db91f90e2a1afc04982cb1822258c5f680d70211009e14c80c3054216ec2c5802719c6339c6728c0f09b6140c345914505061ec435f40278532030c15080150b76162c03b808f004e013c09b408f811e346468a8d1b133a1bb428181632371023e0478d1f1a4a268c62f8c290a021bb40b1822d01ae049a047c509007a45140b182cf0f6a267c4d091f90d161afa03bc4d909ca347202ac15f02c624ca024d009037240a2021c96312c201244b6403d8a120312013c3df07c623a2011c99107be262a010c01f0ab6008431c8099011d008601c843f049e07e43008055234a128c17d82f923fa1a1403b80390c22001400f80e9018e008c0108196804713fc2d682fd0ab6160c2dd858b03f2093c04b804304ea0a340cb86a10102008c42e87f510b6212408d813080470bf4040863d07be00f432981770046009c16480b509b203043c187ad0d8220c41588876816b212c154886c807b0f7c17e8081016a1bb4272803d0d820b1c16187a90f5a1e0c8b080c11076058410840c185fa0be417d864d065e009205ac877108620f4426886b055a08b40fe869105b5010e0fc80c3039a02d201ec4e500861f2c3f8803d0281010e13e86c10f461ea48bd9161228a20fc0218844816b156c1c78519044a1972013c0b50fda1ff440087fb10061fc414184d9004d02d61ef84e7016a00f40a0886710ee121c06240b58faa1f2c3e887d70512009a04bc55b022a1fcc016803d0f9901de14c83110185015617c855b05f607e48d286010b06093c00f85b7032e01dc04b863909e647f402a839f018201440154097849e065c17c855b01321a04343809b005608fc2a182130186014414f4077849e065c13580c3051e015400280cc80ab001417c800309e60e7c063802100ad00b63f9814110a5007e05a801f000a01dc01680550171023e00280ca80ab04bc04786c300a9023e00f82f905fa07ba016c10b025e085401680e90d9201562ec8178805b085400f82f9012e0bf408581b502d604bc0e982fb06d602d40a8802d03f646943618055214e41b48738263104620cc0b7881880ab0854085812f003e0bec17c836b02a200b40fd91a50d86086c320808f05fa06d40a5809703a602d42ac817b05760af42ee851502ca20bc41d882110b620ac431881510da075c13f823307be137c246805482a3042c10a8611003e0be404b82fd036a05ac097814b05f605441078217045606040c882de830313fc17c818104060984780418185f20bec0c08339103e207473c8e7b006108ae79d800b20d9086e00f82f905fa042c0da80b5000a09440654215803e0be417e810b03df06d400280b50132032a0dac62b09ea110a04bc4f9012d05ae085812f036a1a1c0b581ef02f106d6122817a82d7042c8d286c901d21b0c3658601003e02d40a5812f03a606d417e8559041e05ac2ee85150c86216c1808862841f042c0bd812f849e07e40718685011e18040e6812f02f9074e0fa85ab234906d60da81d302de20e4180883683a720a41808826836b207c180881c83230be417d8339068241a20b2c2fd05f20bec32683310049058641d884b03fa21020a8c2f905f60b5a0a5c10b02960544071817a82a3052c0bd824f03f2023c17686008297007c17d82f902160dac05a8835108e09dc12290810d0e2154154814b03ea07bc41281991059052e00f80b5106a04bc40d82330ca6214442a85090c2218f48d286010b5616ec412914502de46d43da412f848a07e4112808e8217007c00280b500ed031637591b8816b0a5c10a40978b520e72047d1a50d96030a033c6eb0a1a14da032c4910215017637582b111fd013637583d4808312a4128868480630f7c26f83dc803f007c018860b00820b94175804d0d0e150c1d086d2809b00c400f86c3027e17f2020c031003e04fc3004031803e0134018860501320104171829d03221a1a024c6eb0a120f7c8dc40418132013436784f509fa033a01fc50f00770ab4373403180620e848d282e50d9900c6026801f0c7a184433d862b009211ec2ae82dd03a60b940fa81ef03f6167429885fd011e13bc2dd85cd00ba02d4375803100762c8459789e9157a2dac1588161050208cc8d9403b873618f401d826f007e019201dc39b143a304c580803b11e100fe020803e80cb2fe45728a050076237a020c6eb05521a448a387b522f6450402089dd02ca27da01fcafb1432303463f823305520542018c05d073618f41378067007e0dcc03288e117f6281c0188ae680cb0dcc28186eb05521a448a287b522f64504020814b02ca27e2020c279023604ba01fc03f00820aa41588bae80831bac8a387b50082450450580c511c500fe47a8a2518362c14018c03f006101063dc925922f60f5c032816513c222fc0208acc80cb0f5c4fd88d9174e01060208065012d059628d862e80cf1bac31e806713d62d5459b8ac316fe0584154850d0d6618ba033c63d0a06059432981b511862d3c59e8b1f00ca0ab403341b58a060aa48a287b70e8a0dcc5988abf168608cc0fe821a82cb140c37581b505521a440b291450f6a1de4262837316fa))))) (q (q (q (ReplayFast.packedGroup 6 0x12a4251849d0b1607e4127801500ba346a00ac63d0072129425484a3093a120c29d85430b76162c031804d1a3230b46648015055a0ac400d4015972216ec0288015154d014611a827f02c61bac28891450f6e1ef438a8d2f020e0754069801b97aa05dc6314015846a1bac2dd81f9002a2f5420682bf1a0a451c3db8715020e03440ab4015846a2e4413f81630b0606fc0ea838f05b212dc03280150036240403a80a8809b162c2dd80390a8614ec241849d094612a4252806302c61bac31e81f900ce01440df8099011e2e1c611807703aa08d43a4917b228a1b8428886890d1a2a7c0268c94813307e401c849d0946019c0b1863d090614ec2a185bb0b16093c2708027166a0a1c0ea80990a46144405a8a69014e1afc3d886e0814f1a24346804d17f9026601c849d02c61bac31e85bb228a1ef4697822f17e2025e32888d480a3058c37585bb0b1607e4127805109c2009c6028ba5081a306428683d9237101460b186eb0b76023c5c38c2319822f3411a840d19fe14341ec9147018a1ef427284e91a5e338451481df11fa01440e783fc80cf162c12782ad0562019c0138c5d02ee2f32033cbf102ee2e92031c6eb133a259c4c389a7012613843d187ad22f6018c16382b10816255c206899680c718f48a286e10a22140c344868d126a26944bd804d87ca0dd4267404383f2469430080210072129425484a3093a120c29d80230b0616ec2c5824f003e19ec31c83d30c12010c026805d00ce259c4c389a7012613843d187ad22f6025c206806312ae02644d240978dd617744cb81cf0816057c7b5893480cf07e42c5861100ba160c241853b0a8616ec0538b91185a332413f80970bba34140bb8c6300ce135c2678d2680cf0ab41ec850d046a058c375840b00ce46e43a191ed042208640834097846a09fc0b186eb090610340318bd51a4e025c15881d509ae34bc16c87530ee612dc214833d00c9029e0b186eb090607e42708027166a301414380a70f461eb48bd840b183210340318ba51856026615885030d161b9202ecd35185e009c4d4404d803e093c010802303f246943008039093a128c25484a50cf6010c29d83d30c720ca430486110906150c2dd858b009a10340bb81cd039e030c13a805d010a030404c84cb1a8102660b186ed09c2029c01380990f5a308428383fa8183030c13a80a30182031c2658c66818f1bac0b184e1014e009c3d6840b17dd0306627802717d5028e32282ad045e035c01d863f0439021604280a30f46029c26589aa814f138436040a3a2f600ec2658972810b132c4d6403b8c8a00ea02ec0c304ea135c200804f00ba1bac042898b12ea2664322831721e1021604d8085181207b460f409b81a2035406b815b14e901766398c3b136e035c042404f8802135c04d404d890614ec2dd858b071e05f4031804d09ae1004027805d01371e6418940999816009c4c6405d80ba026407980ce81332ea459c819918010176027840109ae02640518229056a0af404d8163046a021421380d50ede2aec53081d500b9026e04d895a8147100426b80d1010a256c06780f3013706644c04085846a109c04281068133100426b894d17462d9c0b182350dd606bc21383e70ee6232c8f681e5020e294406882bd00ea056a027c27501860ad4027809904fe09dc5ac4099809e2ce413c8c00809f0a1c141827d16550136026804f050e0a0c59b404f972e09fc619404d842e01345ec89ab1a822e5c61982b103aa058c11a86eb11fe45841088199040501362c584e10d821e8c8bd8739009a2e9c61a8b37056207540e3805f083501360138959135a0ac428486e50d1a02e44be404383f218048d283d30c72182430885bb0b16010c0bb806300ee023c0278b89133e34746128d1f179e058c37682350a120ac40ea8d2f009a1ebc051827301e628aa047c08f171609fc613408f850e0a0c599404f811e058c027408f9346023c4d0404f83f24694308858b01322e346928c2917a61bb4189823503aa1ebc69782a1055e08a40278aa2813314040fc86010b761bac0478b8b184e2f4411a82b103aa0b6421d84b719320ad411480d10279023e28081f9234a184430085bb0b161a2c18987a322f6103c37282a1056208a452c804f81de013a03bcd19170e308c68d899d179a34541438163046a0ac40ea85030d160132031c53b0a86132a027c1f9234a18041c782bd221614ec0ac404383f218048d285830b6e16540cb802b0746029a01fc0d501ae29c201cc24f007d008e01081f90c02469412780390046120c01fc0e301d61a1201cc24f079e03ac04d402383f246940108601049e007c01180390c46235201cc6390c0a01043428543019e0a6409b804f0056065a013c063011d008e0fc91a50b5a008430085bb0b16093c00f80990d021a1c01c863d0a8614ec24e830d11aa182c3068651099e065c00a80cf0532030c15080270046135c27084df19dd008e01f80770046010c04987a30f5245ec38a86e1228a019434585091349010e060896712d225842008171008503060b180b50a460f7c8a28c0517d6301c3db840101ae116a05ac6eb007a46e42818c2a8047025c8a287b70e2a008c0b18065018a0f7c6044023934e008c4d5898b080205c401e40978a061424693407780ee35044db8cd91a6a058c0f340778dda01dc4b68c35185e) (ReplayFast.packedGroup 6 0x457406582950095052e102926c828b1834113865c825f02c421a814481a7034c18f4043825e383404c80432385045e236846708be10cc08d810b01d102560a58326805f00bc19d857e8113183420b406585e63bf433c835300ca00347fb401f85a2089c7e0854d032a011c8c9801f01123fe417d81bb0346174c5364089832a0b448c98f8f1fea085c1018253008a401c148818a803f3fdc1e285f70b06022400f836906b60bbc04a86511ff63fe480181170aba108c22783cd10c214e4221415b85e6068a072c163247245a420290071fee1074072815a82c711142278fc102c605949168efc82cb113c0b18339063a16bc1d890010b2a3e3a0b1c2271f8105862268c9e82b7056c7fb82f90b5e15b4800813f2009056e211840702da0dcc05e410986c6042209bc37d1a99012e27d804b026d054623780b1082905361d7866a8297117c0ae414380163c420a0c65709a6197203cc3f100f103fe23c80fe807f11bc8e180b108de0ca4185803f082904f627684f3082904c6098826104ce42fa098d00b04c640da093c435024d04be21986090825049e0578414819302bc064411b8c120eac27c8e0c810710bc0414115a48603a2085c34b233501961a7806482130d7c07441079fca3ed409d900a820b0d3c92a40fda1621b5485540f38c1e131c92240f18c122352077c17f0ebe034e19691fe819b183400b40c9819a034c06440e38aea176a06bc40301ab099c131900881a709240a640cf864e470c23a834680b3027402c40c7868647742f740c582e60802060c1a702e902fe22684c0816f0ec489440b5886a122a055c4451d7502a630e861b05061afa053c391061901fe16e807e814b198432440a3875e337204dc267084902661a681e2811705ec0be817f037e022a03fc1f700fd025e005800f1dc9024e12685ec811f12fc26190ca8117467c8c78f3c810b05f41f4838d05ba08a2041c397061901de10581ff042e391c0554075834e0eca033c21f018501962b1857880c7470c1968464808319840d48c9e807f1454020803f09da2c6a02ec22701fd0156056808a80a3000418c40158ae60052027c0050ab901361e38326808713b405b404189420d2201ec001039e021a01bc013215100c61839000805b1394378858d110e1afa00cc6070b0a15741e9804d0c0e1b0c319858505f60be417e80190062193c0168445006e0b742df40378496181c0b485250cba1a142a185c88063013c1f983f8805b013401682b90b7d00b600c86070d860f4c319804d000a0a4c2c586110d1209a48aa82dd0366149401b802d1aa60e4c06480510cba0102016c2fd000a0bec02a803d02be127439280f7017e00b4021886510ee217437585110061010e0a087f900861fd200cc6070d860f4c319824b009a0a4c00c81f5018609ac02940559022205c407880d008712341808042807b204c42c886710c22144434815f0a2200f2029c6070cb500f6376803080331b0c2c285b10c0e18cc33e82f9009a0f4c1258055007a15f41b3801902aa0e7c27685808033181c36186330b0a16c41e9804d0cfa015401e857d06ce01446a9855f0526162c30882dd036600dc029816709fe149428a85170d4205a415b80190282219443788670faa121402e403d809a1b0c2c285b11aa6181c319867d0abe0f4c2c586110aee03c48b380370726014c0b3805109fe149428a803d0a2e1a8415b802d00320504432886f0faa123402ec4e3028500663f487ff0fd61fdc3fd87ef01b2006202ac5850b6201542be80f104d61a8202ac2f905f60fcc1b64051893a1494276851301d1013e252836a809b169c1be91cd0a49010e270842923de1ae201fc4ed0a2a133201ec5850d86181c350803b8516455201cc3b90149009e11282210185008e1c58598804300cc04e807e803f0bf430688d4803700040c44015803e093c0fc91a50c02162c2dd8021004600e42a1853b0906127425184a9094a010c340863d002a01442848329003601342068177039a073c2b581050c1a018c0ad802700aa00f44b78995130a24cc01d831701b21edc3bb845c807b028c01f8c5714e2312415983d9062e00f47f886af1fe5009e061827500ba009c30c804f01090176270806302b609d4284805d228a1ed43db91f90eee1afc346825708ba02e4138406382b203f202ec0b90a8d006e01c84a5049e1a0400a80510c7a12a4241853b003614242dd840d02ee07340e7805d055a00ec05187b712d61d14116821d01a203640ad893880bb25d45f98c59189e026c11a8317020e11743ba871080a3093c34080150c7a00e425284a9090614ec2dd8051136e336400d840d1a26141c18b805d0e221d9c3ba8083066e117402f8c7301a2035415d815b157501761b2817718e501461278681002a00e425284a909461274241858b0dda01444d1898d12da138430c80930f5a013420683251336141c18b83d91d3a1e0a028c24f0d02005401c84a300a2023c00d8039094a128c663863d090614ec2a1858b081a340402e8d1f11aa04fc30684ca80bb0f6418b850702c61bb426d81a10ea247e43ba86bf097a115a028c1630dda093c340863d00721294241853b0a86162c0fc84e1004e2cec6058287009a10346108507062e0f640d0875123f21dd435f84570d120ffc20084cb1869013612786810037025c0be40158072)) (q (ReplayFast.packedGroup 6 0x11d403c402d80ae401200fc04d003200b4001801f00de03fa00fd16f00e6007c228821908821e6c0ff865f040a0bfa039d217025611041a692470bfe0df43628377074a033a026c0030b9e0064344804d00df000c86c92170dba0cb4027406580f611d41f0404f8352013c8f0821702f6002c0bf875f1e0d013e77f8147201d01368018ff521b23bf46ff8dfb0b16485c36e8ffd065a19843af91c702fe06140c181bd095a10040bd861d0152085c10487af014a080c1548d2e8033000c17c80191c763fec81f900d023e40e42cf903d245212249378f971bea05d200fc11f1f99006600c8003206a40ac30781a302dd0066001801f094e000c00c801f009a485c021860f005a015c0d9804f041611140ff83ed24d2002c10c826c80af002c86c8f0e809f05cc0d9811f058a3f32026c01f094e0126307811c805b05c480b401f8032068c30781f48033401408b8ffa8007007c00c8089005a406c00190290092090c7e2404980da06fc0244003803e00b480d80891fee00640019021001e002c7ac8f0101c60d84113806d015a043410f817f01ee01bc0a580c080070064305801f005a406c0448ff70b0a013c007800b1eb23c04071822700da043410f816905d2091c07b806f02aa000c0398056805b022400f90091fee00641ff802d0c9a40a406b819905f601347c98425204603ac1879024809b3fdc2d2800f00163d647808167013a044c0aa402d85f6007c7fb8019005a04fc810807d2046003c0058f591e02056c80f8e4d01163e4c1128021004f06fc69d401f80260134044801907fe007c0408643200e0c5419580b9008a009c4258180804f401c7fa80b9008a212c0f280eb041e400200fc04d062a00640138fff054e00348008efd0b0e007c23e81d4804f01940138f8e80cb02240ef8019009a0ec405e8ffd047a0b4411385ef1f81009e0448019009a182c18a85a500ca03947fe814922b2004411e80031eaa01a4168809d02aa009c02bc13300ad019600c85a50b0a0224026860b0cb61b0c06a85bf04d216cc7fe85b705ca064c1fa86fb1f810136009808900320ffc7fc807d009a02043218065222a3ffa032cff5200e0bec02280651f1e109480080eb03c901968038045017237fc6fd805f0b4a11cc17b815720022a0c654859b0ce61b6420f8421249e1d441bf8378809b022400c802d1ffe0e1417d832b0a3e108c8018a6d027e40040328ffd1c9a16647c79105035500b60f0801981120ffc016804d0026409c22680190c9a102200cc089005a0134009902701f6402422681db083a02dc00c8f93204a478410b85952426408a071cfc509260e941d783b1001e002c8118f931eb20d5c780404d805a02247fb900502c60644803402d805a0134009901a809b02240099027009a15ec814404d81f6173c81290090416013480f922903fe38ac7e28217083a002c0568f01021e48b2026c1ff0016085c1688f00805f01341d680e3232500b604483ff1fee40147fc802d1ffe445408f8642805b00bc7fe832b07fe00b48038643091e3d542f1837b1f1e0e941db9001008a0bc2016d00503be173c80186610d1237ec715861b0506101c202851f096a0c0c223837f005a15a2017d005005e3ffc07f838503a500be7fa83ff005e020405c90070c86098c0b2821da00e11fc654402f85f6167c11e819506b600ba0e9c0db200d022604481d280fb0bec113807c82cf118c23981671a51035630586790cb61b0c31a826b23550226044821d01aa3fda10ec089043907567ff8ff91b5a3e3a0b5cb2505a102260b581d51fee12bc17e80892036003c7ac9103246e3e4a0eac01303a9075e0578088828b11c40a241d583aa3fe41108fff070a075a110c2fd0581075604481d50ade3ffa0b5c16b03a5063e820900d030e063a108c1b9033b3d841da416b82d6084411080d5a052402406a80c5818a0672114cfc7026238e2110c16b043b004c108d0071fea01140c7c18f037105ae0b580df042203fa10dc0d70405085606b8e388427406482992291fa9084600980fa82cb059411e420f875e1552100c4ab119d07f600583da81cb3fe4072900283f740dc7ea849b209d07e61d785c483ef183421a88cf095613242638109222e0c320fad0d9037507be021846d0c1a02640a041ed867216ba0f3c00b1dfd0796187900283c73e7c8818f6483033fe47ff91e9222a0ec40c041e18b0a182c8ed41df883a108c00c900283af0bf470a8d4d20010756305846d03c20fb20e9c5a12039073618f8379088a12ac093419786a2065a0e3c0db237a166a01fc03f2231046e219849909d6046c26841bb80163c120dac647201506ce08f9048835f003c7ab41a980163c3200ec10b0039045e30781a301fd010e08b804283470be48ac41a18c8e3fe20ccd02101aa32e20cbc5e50651064622692388317402c7e180a32025060618481811ea906260df8045033d06068818f8e82ef3e548818f5a82eb003c7ae4095812a0ca20b9c11f208505c608f901082df047c817416381fe11341dd8163003105b61d88f90823b11bc08e80b107d505ae8028013204d03fe08f8ffe81f7047c81040f781ee175407d407d82fa02b4170847901fe001c03e851d083105a6890810d245a02b4019824701ee11dc0ac4165832a0d6c1e24163883a076a065c2f9021a44840568441248e) (ReplayFast.packedGroup 6 0x3ddc6fa81b680fb440c7ba407780163cba039c00f1ee901c625f800280df0cd400140658036000a031c00f1eed016e0078ee080af1114070401d886a007202ac46f01f1013e22690f8809b161c8b140278c16068a011c00b1e4900861958ff68037098406240198026112200bc1530aa1000e00180190036016c00b8023004e018c02b804d0042090c02b8021033a0152010d037009e16940e7800b1e22003c0108f6480c700b417c9041206e18340078561119e0a440f14057805a3f52013c023002e016c00d80271f864064805849b20261554007800b074a0ec47ab8eff06ae3e42027c5f11f3d01360e381fa804f006400180cd2019008e00b805b0032000c011800b21b208447884023a032008c00581971dfd008e0eb900c802f016c00d80190006182c0d1804f002e0134031800b0046161c23e8027205e3f342f88f98804701940d38d3b037e008c02b90311e16124c1d283b104b2003c1a24057837e3934904838b09363c0c7ca80571eb5008e7e78fcb1dea39340118f8900ae3d42032d02f1f9a126c823406385f2011c09f800b00c63c0a026c60b03461a24050800b009a019486c81a71ae635bc78585e10116166410b83890b2e34ec8f081ff05061af40e181c1040e3b9a032d21721b23c1a026cf0906a2171c9344017809e000c00c860b0346016c026801700ca40e4815806f00ee40f2037c2a520760ebc220845880cb182c0d1804d001601bc038807300c901e630584350ce2233c2348461098e040c08480a680cb182c00581f700ca3c2a038c60b034601bc03880738b0e009e0138d2080e340b40d382f9206218a401180af02ed01be30581a3205e3c240379047054a412410581ff042e097c2b5406f8c16019200bc60b008e002c00b8f04809b01340fa4065875e08041bd404f8006006430581a300b6006c0278fc300ca402c227806f00e2161c23e816d092501c6909901280df011c0f340658016436477f40639dea126c785404fa01a000c027801880b73fd402d8211200d016e00d8fc1000600640278ffb00b63fe422782f9027e484c800405b8006006430581a31ffe0284800805b21b23bf202dce4d1f1e00242398f550dba0d2c03d40578b4a0082027c60b002d013603881ee8037006400182f900da05140df801b009a013c00580570372089c00781691ec9015e03681bf03723c4202ac1b9206d013e00d807d201a40648058555041e0ec480986fb1f21013603681bf200e06e47fa401b80fa01b40df82f90c16068c050801b009a002c0278d3b044e003c0b48f5e809f3c240fc8f0a809b34ec817401b9ff23ffc0fc90008033006400d9005202e4154016c2630189006e00d8019000600b4026804f00aa191c114405583ce011c02a404f8032006c0168003009a013c90b90d9010a06fc0fe819e809f406411d8fc2809b0ffc32183831f8100b600c801b005a0134027805500ae084c1318e39029e3f4202bc019003600b4027804d00aa015c7e481871c71015e00180af02350156807900b1f86115418f833903160c8475d8eff074a3e440e7910f035d013e0268019003600b40018047009e06ec8ff8435248e0cb41be83790956049c92d8228809f40348058fc308aa034a026c019003600b40019217009a013c031804b0005013e00f81f4809b000c806804b85f202bc88c90d9086a001c1be82cd00960ddc1d280c8805b3fd4803852f1f81006e00c8003003641540e3801b200a000c81f802d00b6011c0f4402d860a000a00dc02d0032000c00d804d009e071c056903700ae050a027c3ff1fea401c80180450c860c3a026c01b003200b40018055009a013c02d8063a082053c81e405b815a10d4923810f06fa4734093404fa01a10d4923919b06fa0cb402740558006011c00c802d003601340dd80ad000644f400d843523fe04a4923831b06ba0df41bc84ab024e11ac076811501d205f41ca81bf0356066a027c1cd201501367fc900720063fec022804d1ffa067c0df80ef02f1013600b843523fe02d492385571f1e0df41bb8d4d074a40040e79086803700640168003009a006c027812b088202b48a880cb248e0fcc1b785430222015413d81330095013e023806e8037013400c8003003602b4065811b0375006e0268003003200b405691510036061c65c80ad22a233dc00d837d205640e470f8f9706ee35341d285052075013601680191ff2401c0c8800301a20be47fd84bb0036001a016c003005a0064001806300ca016c90b804d028615548c7804e80b7006402d406580c60064001806521b201be220924706fa036c0a140658006436400c806307fe020405c90070c863bf4022821d1a1e00240328f5480c70064001806300de00fc0c3900d223a40f2037c003007e3fea031c01f031d016e00190072006485c7fe8555074a018c36e401f820a010a00cc0030032007c0379005206a405c02d904b00e64134152807720a101ce1d783f709260ddc7ce838b1ec60ea46fa405b85f2167c828820b00163c3c0ff926f042e003c7ce817d04be3d8c04e803303960e640aa805a80df01bc08f8647205d01be17c859f034206d4039806f2452478410b800f02fa191c7ad8fc70a4237d419140738016191c781406f8c8e40ca02bc21f021a076c20e831a803f007c0168002809b0d441939269242e02b4086802b021e))) (q (q (ReplayFast.packedGroup 6 0x352003c007005a013c039c01f00aa01b60058f28809f001c294402d800e000c0278081017201cc03a910300da099c425802d011d01d62ca8075042e099c00782031eed01d60078f8680e702e402d910300da0204133884b0422023a036c4b32195016e02d826700da163c7c1406d8086027c7c2406b813e431202ec09f1e89016e7c380f52195013e00380318006015c2ca82172116099c101905a805f0394178400780d601bc018802f000e013c0018595042e4904039800f00b61bec1218f5280b702fc7be404f805e001c018800304ce006c027858f1ee9013e007809f1ef500c601780070006006c0204007817202040198df5000e035c326884a805f01bc018804f005e165437d821700060174260844f04223f5a017c03100523fe4834859b083a00ba027c031008a190c02d85950006085c02e804f0406419202ec3b520b1016e0149079147a41f2018d07f200e00a42ca90f90062113411390a080af00a483a4041801e3dfa01fc013214500e68518df51ee900c62588fe08057089c191806c805300a40578030805300a4830802900b600c401f80391f5a0104015805d1fbe40041308239027606fc091817d0956085c02b825a8083426408f80df212900fe014909b00b641bc830826301263eb41d880bd211a05ac0154039a0de0bf47b840298052016c0498039007e07141d78cbd000500fe0208fd680730ebc7d18fa100ea000c13080bd02d63ea2014c05b0062024c01c8095075e00fc001823d0a5a00a405e905c807f0a9c06f8faa8073016c01883af0126029404c805d005202f401f8fa90072424202ec47100da0d8402e82bf0109029682b90731f46098c0674099847a025682b80411f45024e018805b00230bf48818093002201547b3409380aa415a041cbc120cd00c6041908500b600c4837406b860e000a014c10d05a206542a6822300d600a2042c1d10319016e02d805520c1016e02d808380aa416c02a84971fe900260048f6680e302c421a810d22ba09ec27d924680b710d409b9246809701c41bd401f8006436419a801d003e12cc82d401f803a12cc0db401d80b600740ec801d239e0e9400f804b02b9016e02d8083003e0074058846f238602640ae813d2231020e00e80b108de10b202dc01d08de470c00f835902ba0e94025c37b0956016a024c38b06f100760eb801c806b429c64f90ac805f03c4923401d803a485c025801d803e00d400e83c70a0a00ba01ac01f04aa007600e8055215600740099060803b000c00e804909663fac0688fec803b007401a40498126485c049809521b2007c04282cd0392072c061865901320124057808304b9025600e8093815e00d400f80930966419486b82670b1e178c7be4093806a495c2dd801f0bc60254009906701263d9a04ac0d7216203f425c4093870e1e5a01ac60f003e02bc07985e307da025422f846701d20d54259803480b710c40a840498126453a021c1a501cd00fe8738013212500d60218034803f075c00f402ba0de003478f401f803e007402a809b015e00fc00f80f30c1e0fb4024844508be119c0748355064e0fc4015810100b6000a04dcfa10123004c7d9405b8122004c02d8fd681233f8c02dc13b01b901562598002807f007c03a8003004608f402480af04c2183c1f6845f01e6119c0748d45007e3e04042403f86a6032404884ab0246109409d8fee803f075c01f801f08de470c0778054807f007c01f805a8047008c0098f3680b7007c001846f047a470c1d28bc100b5008e011905680b7034c839401f803e026c02d8f8b002643647c6409b80b6436400f800301363e847d88faf04ca38e204dc01f0026006c7d9405b803e016c03a80990107446409a83910c4e03a4233812680eb08f47788fa280b701d4005805a80eb3bb40048f4c808700340088ee4806b3c940048f72803f007c01a8fd70026002c7f190d91df100d603282111fc1007e00f8035010601d4830906720ca02d41db804320ba172c83181bf01d901d601a801f0106002c86c80751e5d020e04d90610106419a04dc013215642c4041c09b000500d600f803480eb0edc7b4403580ca00d484d80418a5a000a01ac003027609948c2401f80ea007c05980350082419c832905d20c60624076404180160104041911906fa000c3cb8f348083436404b403580ea007c05985bb018200d472e90a1213e424c10c804101da0b14052820303fe06fc229843703ba066a01ac0350106021400181bf035900d617d80352295030603a801f0016003c01680c101063d2c10c80e081070d4404c8327010607ca070d1e11e91030686c8eea80eb01d406090b10006035c29340c18026419c001813b04ce461203ac2fb0182038430488d50436086483890ed00ea43a2070c21520e243b40a790ea8183004c001813b04c238e48c290a08087030402140b3887202cc8fd85fb01c103c61be879681df14fc28e84f702b103b60be8179042e05fc02040eb823e42ba072c3a51781038e113816880ff07ac03f40c9819219fa010c02109750076057801c81c310ac1e140db85fa03c206ac15f0419034e0058f3e81a3130c1338a3c819f109483740c98d0643bc7b740c1a3f6486c219846702160f4205ad1fb2436119c2c483d107de383421c40a9a222000a053d1c900050276239807b01170f0490e4089801e) (ReplayFast.packedGroup 6 0x428c7ba8047216a003410f80cb01c642ec34090bd0cc23292006c4bd2016041c0914009800e001409880c4800f015400e801f00da15ec02a8005003e0022002c00500aa416400e806f20b5001602a8005007e001402a80071c7642ca003c00500aa0092002c055000a024486c800c800b015400390d9000a0a942e780550062069c3148076800b015400f8005001b002c777400580aa001c00280550016007c01382fb1e5a393409f8f2e800b01540028007803e008a002c055000a485c00f8007046e0e64923832d083a0054005801f1e563cc4076875f1c5606fc1734007803e025a002c01f0031000600080af000e0014000805505fa440c0064007800a004400040058002033400080af0002007402a8007217a001408f80df216d0036009800f1ee5001e00380051a8a0002003c055000a001c006811f0036434a006c00105fa001c02a80052206037c7bc90cf029a42a2003c0011c76001600080af00aa000400e82fd000a4164007807c800b015400082fd001a001400191030082099c0078cb9005e3de2002c00d000e015400082fd0006005c8818005005a027c00990b0800b000c00290d500863dea002c003003a0ebc04f90d700e2001200bc017013e01da00bd0d51e6a07b4866400d800e015400082fd20ce419482e80290b2a464c10b817f0006011426191031ece1e9482f80db20c60dec64f83170ebd001e02a8001003a001c82c800d039e1534912400d803a42f485f90b901a2402a003c0550002001c0e78595025a153400680030012130c04b803306f60e9404382bd05ea177416a8557002d003602a905f20ce3c4c00690571bea3d9c02287a4800f015400082fd0052001c00184c32212099c2c791031ef5001e014800100aa0bf486a80070013002c79a4007a206011c7bf814d2161001685f8cdd1fd900060028001000e0bec1608001000a00d4294801f000e173c02a90c91e52431c0078f77006e00340044037846e485c19681472181002602a90a4800f00dc01a8009000a007c00340378a5200d6037800480130014004803500aa436404b809d000900d600290d90002002402a8019803200c60058f2c8033015408f801580163cca004c0050116000402a90d9007611cc789807b0011001e0098030800b00040038005002a01548598019039e165409f90c9092a02b466e82d5074a0af401e4019802a01548598007000a000486280190582430c1d791e90ed6429200cc01500aa42cc00390c9218a028c24a4015800e0004195801500aa00dc2ca8217000a04fc1d381cf0656000c00c91c9215e014c01a40198656472407590a8802b0054003832b003200de8518025a38e12fc8054019802a001c1958019004a00dc00140258002472400282c10071006600a8019000e0cac0008049004a42aa024c007002a012406384970a9d012606384d48073191c80b4015800e01940148ff90796098425f911121f203640914007802a001c044905a8063002c79c4007800e165410b80a8800f00540008057000e182c02a8031034606da003c01500ae00e485990c5075e432402490a5029a0ddc7bb837d01460ccc7f38f2900b2001a024cdf500c500e600a806500ad00c686290b321860ebc87e8f771bea47a4852401580020154018804d009e005402d80490071016e8c98595039e161430585a50df610f42fb8241071e1b1c1e4869f099a150c19f81408093005402d81cf0b2a085c0018053009200d622683070069016e6fa8003097e003c8938f7c80a712fc8998118809f01340e7803100aa000482c804f20ae0054831853320ca1bec21e8fd70bee064c82e40158002073c8c980150b29013e2ca8217039e0be4152813f20c641940b0812d20b9013602a804d009e42ec05390a3093e000a027c055009a006401f80010c0e068c018404d80aa00640268003092e00b2026c0550062000417c82c1000612fc24b912721a500de24b90aa8063015400080312326073c026804f006e37d40078f78809f464c2c381cf023e013c69081950045013e6fa80a1001e3df2026c5870076182c690804d032a41da024c013215d00ee82f811f20c900e685d8003093e003c01c403180aa00640018031216e003c7ba8df51a12428a018c001007637d4018403b897e125c86780491ef500c6012802d802642aa012c49b004a00dc15381f908223f8a012c0251df64342012c11f00370a9c85740198052416200ac60700a61b0c01d843d0c6a17e400a400780d213c40334001800e006c000801900e6416c118906a803300940038001003600b40188595042e0ed400c4031a19612cc2b040258036015c0008007000612cc00c40018036000403985288003006c0038001000600b401281cf232601d402a90cb04ce02b403f8cb921860e640969247071a02ec0d84025804a432c03590b2804b016c00082610062013c012800b1782048c7a083a50271013e13084c30f2e002c090837d009e0172018d0f30ed643da016c031003701bc00d4021866a401a00dc0070656017c05380210036437473d90a3077a12f4001911122e2048c090837906f643e428582ab09c60f5c016401b800e0cac0018085039e006c0078f731a66177c01140858656006c855809f2161008605380070656415c83490730052165410b91112472113c010404f824a06c2016c0d9090a)) (q (ReplayFast.packedGroup 3 0x42940058004802349bc00240098c1e02bc004400d8c1e13741828435119e01e4097866909920144240400b8762012a004c3b11d7602341bd400780ca002c77f8eef00460be404b8005000e3ca421a81f11e5a069c00480e71e69002621a80ab0cd1001e1d884bf016e44247998f2f027e2f0479a4005800a001c0049059042241fa004c009000e007482d800520ce12f47d0801f0006020405c80452332008c09181ad069601840df88e306e205e2004c211003a001c00280212115001e0038009007e001c0048005217e402c261800d086a488a006c005000e002485f90b300163c9c25e8081026202e44258013001e) (q (ReplayFast.packedGroup 2 0x41942f8802b1fad002e00380551f42416c00283b100161554833400b800a001c02a8fa120b600a405b80a120c900266a28028800f001402a8009000e026c0078f4f1f220c540058fb7001a10d47dd81f104ce32e47dc400ba3923e42004c013000a0194008800b076240240048bc12161002e00980650022) (ReplayFast.packedGroup 1 0x2001400380551f42002c1d880030012020a005c055000e416c005905706563e84002823d016e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33378 : (runProg 6 (evenMask 217) (s33378,get4 s33378 0) p33378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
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
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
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
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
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
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s33378 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4184,(R (R Z7407 u77 77) u82 82),(R u65 Z28 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z5137 u127 127),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2084,Z5606,Z2084,Z2084⟩,⟨Z2891,(R (R Z6296 u77 77) u82 82),Z2891,Z2891⟩⟩,⟨⟨(R Z348 u67 67),Z4737,(R Z7546 u82 82),(R Z348 u67 67)⟩,⟨(R u32 Z1531 32),Z5262,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2240,Z5719,Z2240,Z2240⟩,⟨Z3100,Z6543,Z3100,Z3100⟩⟩,⟨⟨Z565,Z4892,Z565,Z565⟩,⟨Z1723,Z5385,Z1723,Z1723⟩,⟨(R u48 Z2402 48),(R Z5822 u127 127),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3339,(R Z6783 u77 77),Z3339,Z3339⟩⟩,⟨⟨Z1005,Z5010,Z1005,Z1005⟩,⟨(R u37 Z1927 37),Z5484,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R Z2679 u115 115),Z6014,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3761,Z6997,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z184,Z4296,(R Z7448 u77 77),Z184⟩,⟨(R u83 Z1395 83),Z5163,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2141,(R Z5631 u127 127),Z2141,Z2141⟩,⟨Z2973,(R Z6334 u77 77),Z2973,Z2973⟩⟩,⟨⟨Z386,(R Z4767 u127 127),(R Z7566 u82 82),Z386⟩,⟨Z1572,Z5293,Z1572,Z1572⟩,⟨(R u112 Z2279 112),(R Z5742 u127 127),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3153 u127 127),Z6596,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4916,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5422,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2457 48),(R Z5849 u127 127),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3454,(R Z6804 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z1095,Z5040,Z1095,Z1095⟩,⟨(R Z1974 u101 101),(R Z5507 u127 127),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2764,(R Z6048 u82 82),Z2764,Z2764⟩,⟨Z3864,(R (R Z7084 u82 82) u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z267,Z4496,(R Z7473 u77 77),Z267⟩,⟨(R u96 Z1444 96),Z5197,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2182 74),Z5656,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3006,(R Z6375 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u74 Z498 74),Z4800,(R Z7712 u89 89),(R u74 Z498 74)⟩,⟨(R u32 Z1627 32),Z5321,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2314,Z5768,Z2314,Z2314⟩,⟨Z3184,Z6672,Z3184,Z3184⟩⟩,⟨⟨Z739,(R Z4951 u127 127),Z739,Z739⟩,⟨Z1834,Z5445,Z1834,Z1834⟩,⟨(R u112 Z2476 112),(R Z5868 u127 127),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3566,Z6849,Z3566,Z3566⟩⟩,⟨⟨(R u21 Z1152 21),Z5061,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2010,(R Z5558 u127 127),Z2010,Z2010⟩,⟨Z2797,Z6108,Z2797,Z2797⟩,⟨Z3980,(R (R Z7293 u77 77) u82 82),Z3980,Z3980⟩⟩⟩,⟨⟨⟨Z308,Z4652,(R (R Z7518 u82 82) u89 89),Z308⟩,⟨(R u21 Z1483 21),Z5233,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2218,Z5693,Z2218,Z2218⟩,⟨Z3054,(R Z6400 u82 82),Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4851,Z7751,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1647 96),(R Z5362 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2360 48),Z5796,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3233,Z6713,Z3233,Z3233⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4981,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1858,Z5467,Z1858,Z1858⟩,⟨Z2645,Z5946,Z2645,Z2645⟩,⟨Z3672,(R Z6942 u77 77),Z3672,Z3672⟩⟩,⟨⟨(R u32 Z1216 32),Z5083,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),(R Z5583 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2841,(R Z6234 u77 77),Z2841,Z2841⟩,⟨Z4080,(R Z7319 u82 82),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4204,(R (R Z7434 u77 77) u89 89),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1314,Z5141,Z1314,Z1314⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5615,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2927 113),(R Z6310 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z354,Z4746,(R Z7550 u82 82),Z354⟩,⟨(R u32 Z1535 32),Z5266,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),Z5723,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3105,Z6556,Z3105,Z3105⟩⟩,⟨⟨Z590,Z4898,Z590,Z590⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5394,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2407 48),(R Z5831 u127 127),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,(R Z6788 u77 77),Z3394,Z3394⟩⟩,⟨⟨(R Z1014 u19 19),Z5016,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u37 Z1932 37),Z5489,(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨(R (R Z2731 u85 85) u101 101),Z6022,(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩,⟨Z3826,(R Z7053 u77 77),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4344,(R Z7452 u77 77),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1409 u89 89),Z5172,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2162 u10 10),(R Z5637 u127 127),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2982,(R Z6342 u77 77),Z2982,Z2982⟩⟩,⟨⟨Z404,Z4771,(R Z7692 u89 89),Z404⟩,⟨(R u32 Z1576 32),Z5303,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),(R Z5746 u127 127),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3157 u127 127),Z6636,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z680,Z4922,Z680,Z680⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5430 u127 127),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2462 48),(R Z5856 u127 127),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3462,(R Z6832 u89 89),Z3462,Z3462⟩⟩,⟨⟨(R u21 Z1104 21),(R Z5046 u127 127),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1980 37),Z5519,(R u37 Z1980 37),(R u37 Z1980 37)⟩,⟨Z2774,Z6068,Z2774,Z2774⟩,⟨Z3876,(R Z7089 u82 82),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z281,Z4520,(R Z7480 u77 77),Z281⟩,⟨(R u96 Z1451 96),Z5213,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2193,Z5665,Z2193,Z2193⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z6381 u82 82),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4808,(R Z7716 u89 89),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1631 32),Z5331,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2333,Z5777,Z2333,Z2333⟩,⟨Z3201,Z6686,Z3201,Z3201⟩⟩,⟨⟨Z743,Z4960,Z743,Z743⟩,⟨Z1844,(R Z5453 u127 127),Z1844,Z1844⟩,⟨(R u112 Z2480 112),(R Z5872 u127 127),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3614,Z6882,Z3614,Z3614⟩⟩,⟨⟨(R u83 Z1180 83),Z5065,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2023,Z5564,Z2023,Z2023⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6116 u82 82),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z4000,(R Z7300 u77 77),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),(R Z4692 u127 127),(R Z7522 u82 82),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5241,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2227,(R Z5701 u127 127),Z2227,Z2227⟩,⟨Z3061,(R Z6508 u89 89),Z3061,Z3061⟩⟩,⟨⟨Z544,Z4861,Z7761,Z544⟩,⟨(R u96 Z1651 96),Z5368,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2364 48),Z5805,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3264,Z6727,Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4986,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1864,(R Z5472 u127 127),Z1864,Z1864⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z5960,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3688,(R Z6949 u82 82),Z3688,Z3688⟩⟩,⟨⟨(R u96 Z1229 96),Z5093,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z5587,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2853,Z6256,Z2853,Z2853⟩,⟨Z4124,(R Z7349 u89 89),Z4124,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4228,(R (R Z7439 u77 77) u89 89),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1330 u10 10),Z5146,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2122,Z5619,Z2122,Z2122⟩,⟨Z2946,(R Z6316 u77 77),Z2946,Z2946⟩⟩,⟨⟨Z360,Z4753,(R Z7555 u82 82),Z360⟩,⟨(R u96 Z1549 96),Z5280,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2255 48),Z5730,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3121,Z6568,Z3121,Z3121⟩⟩,⟨⟨(R u74 Z595 74),(R Z4902 u127 127),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z5402 u127 127),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2411 48),(R Z5836 u127 127),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3432,(R Z6792 u77 77),Z3432,Z3432⟩⟩,⟨⟨(R u83 Z1023 83),Z5027,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1963,Z5497,Z1963,Z1963⟩,⟨Z2750,Z6032,Z2750,Z2750⟩,⟨Z3830,(R (R Z7071 u77 77) u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4416,(R Z7457 u77 77),(R Z192 u67 67)⟩,⟨(R u32 Z1420 32),Z5183,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2169 74),Z5643,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2991,(R (R Z6357 u82 82) u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),Z4776,(R Z7696 u89 89),(R u65 Z447 65)⟩,⟨(R u32 Z1581 32),Z5307,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u37 Z2304 37),(R Z5751 u127 127),(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨Z3165,Z6649,Z3165,Z3165⟩⟩,⟨⟨(R Z697 u10 10),Z4929,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1821,Z5435,Z1821,Z1821⟩,⟨(R u48 Z2467 48),Z5860,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3510,(R Z6836 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z1141,(R Z5053 u127 127),Z1141,Z1141⟩,⟨(R u37 Z1990 37),Z5540,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R Z2781 u114 114),Z6081,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3880,(R Z7094 u82 82),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z288,Z4568,(R Z7486 u77 77),Z288⟩,⟨(R u96 Z1458 96),Z5220,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,(R Z5671 u127 127),Z2205,Z2205⟩,⟨Z3029,(R Z6389 u82 82),Z3029,Z3029⟩⟩,⟨⟨Z512,Z4822,(R Z7725 u89 89),Z512⟩,⟨(R u32 Z1636 32),Z5337,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z5784,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3208,Z6697,Z3208,Z3208⟩⟩,⟨⟨Z749,Z4968,Z749,Z749⟩,⟨Z1848,Z5457,Z1848,Z1848⟩,⟨(R u112 Z2484 112),Z5914,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3618,(R Z6917 u77 77),Z3618,Z3618⟩⟩,⟨⟨(R Z1198 u85 85),Z5069,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2027 u101 101),Z5570,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨Z2823,Z6136,Z2823,Z2823⟩,⟨Z4028,(R Z7304 u77 77),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z329,(R Z4720 u127 127),(R Z7529 u82 82),Z329⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5251,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2231,(R Z5706 u127 127),Z2231,Z2231⟩,⟨Z3074,(R Z6524 u89 89),Z3074,Z3074⟩⟩,⟨⟨Z551,Z4871,Z7780,Z551⟩,⟨(R u96 Z1655 96),Z5375,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2378 112),(R Z5810 u127 127),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6738,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u2 Z895 2),Z4996,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1870,Z5476,Z1870,Z1870⟩,⟨Z2671,(R Z5970 u77 77),Z2671,Z2671⟩,⟨Z3712,(R Z6955 u82 82),Z3712,Z3712⟩⟩,⟨⟨(R u96 Z1238 96),Z5104,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z5592,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2864,Z6280,Z2864,Z2864⟩,⟨Z4148,Z7367,Z4148,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4272,(R (R Z7443 u77 77) u89 89),Z158⟩,⟨Z1376,Z5157,Z1376,Z1376⟩,⟨Z2134,Z5626,Z2134,Z2134⟩,⟨Z2965,(R Z6328 u77 77),Z2965,Z2965⟩⟩,⟨⟨Z378,Z4760,(R Z7562 u82 82),Z378⟩,⟨(R u96 Z1559 96),Z5288,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),Z5736,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3138,Z6584,Z3138,Z3138⟩⟩,⟨⟨Z622,Z4907,Z622,Z622⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z5411 u127 127),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2432 112),Z5841,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3437,(R Z6799 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u21 Z1044 21),Z5034,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1969,(R Z5502 u127 127),Z1969,Z1969⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z6042 u77 77),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z3860,(R Z7077 u77 77),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4444,(R Z7469 u77 77),(R u2 Z259 2)⟩,⟨(R u32 Z1430 32),(R Z5189 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2177 74),(R Z5651 u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z2997 u114 114),(R Z6365 u82 82),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u74 Z491 74),Z4781,(R Z7701 u89 89),(R u74 Z491 74)⟩,⟨(R u96 Z1601 96),(R Z5311 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u37 Z2309 37),(R Z5760 u127 127),(R u37 Z2309 37),(R u37 Z2309 37)⟩,⟨Z3179,Z6660,Z3179,Z3179⟩⟩,⟨⟨Z724,Z4935,Z724,Z724⟩,⟨Z1828,Z5441,Z1828,Z1828⟩,⟨(R u112 Z2472 112),Z5864,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3536,Z6841,Z3536,Z3536⟩⟩,⟨⟨(R Z1145 u85 85),Z5057,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1996,Z5548,Z1996,Z1996⟩,⟨(R Z2786 u114 114),Z6096,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3884,(R Z7123 u89 89),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4600,(R (R Z7513 u82 82) u89 89),(R Z295 u66 66)⟩,⟨Z1476,Z5228,Z1476,Z1476⟩,⟨Z2211,Z5685,Z2211,Z2211⟩,⟨(R (R Z3047 u115 115) u127 127),(R Z6393 u82 82),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z531,Z4833,Z7735,Z531⟩,⟨(R u32 Z1642 32),(R Z5351 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),(R Z5788 u127 127),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3225,Z6704,Z3225,Z3225⟩⟩,⟨⟨(R Z774 u77 77),Z4974,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1853,Z5462,Z1853,Z1853⟩,⟨(R u113 Z2516 113),Z5934,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3654,(R Z6936 u77 77),Z3654,Z3654⟩⟩,⟨⟨(R u32 Z1209 32),Z5073,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z5579,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2836 u115 115),Z6156,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z4052,(R Z7310 u82 82),Z4052,Z4052⟩⟩⟩,⟨⟨⟨Z340,Z4733,(R Z7535 u82 82),Z340⟩,⟨(R u32 Z1521 32),Z5258,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2235,Z5714,Z2235,Z2235⟩,⟨Z3080,Z6533,Z3080,Z3080⟩⟩,⟨⟨(R Z560 u67 67),Z4880,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5381 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2388 112),Z5814,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3331,(R Z6768 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5004,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R Z5480 u127 127),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R (R Z2675 u114 114) u115 115),Z5996,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3735,(R Z6987 u89 89),Z3735,Z3735⟩⟩,⟨⟨(R u96 Z1245 96),Z5119,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z5599,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2869,Z6292,Z2869,Z2869⟩,⟨Z4164,(R (R Z7402 u77 77) u82 82),Z4164,Z4164⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z4188 u127 127),(R (R Z7408 u77 77) u82 82),(R u65 Z30 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5138,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z5607 u127 127),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2892,(R (R Z6306 u77 77) u89 89),Z2892,Z2892⟩⟩,⟨⟨(R Z349 u67 67),Z4738,(R Z7547 u82 82),(R Z349 u67 67)⟩,⟨(R u32 Z1532 32),Z5263,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2242,Z5720,Z2242,Z2242⟩,⟨Z3101,Z6544,Z3101,Z3101⟩⟩,⟨⟨Z574,(R Z4893 u127 127),Z574,Z574⟩,⟨(R u2 Z1725 2),(R Z5389 u127 127),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2404 48),Z5824,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,(R Z6784 u77 77),Z3341,Z3341⟩⟩,⟨⟨Z1008,(R Z5011 u127 127),Z1008,Z1008⟩,⟨(R u37 Z1929 37),Z5486,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R u113 Z2708 113),Z6016,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3762,Z7002,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z185,Z4328,(R Z7449 u77 77),Z185⟩,⟨(R u83 Z1403 83),(R Z5164 u127 127),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2144,Z5632,Z2144,Z2144⟩,⟨Z2975,(R Z6336 u77 77),Z2975,Z2975⟩⟩,⟨⟨Z391,Z4768,(R Z7688 u89 89),Z391⟩,⟨(R u32 Z1573 32),(R Z5297 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2280 112),Z5743,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3154 u127 127),Z6597,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4919,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1796,Z5423,Z1796,Z1796⟩,⟨(R u48 Z2458 48),(R Z5851 u127 127),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3455,(R Z6805 u82 82),Z3455,Z3455⟩⟩,⟨⟨(R u21 Z1099 21),(R Z5041 u127 127),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1976,(R Z5508 u127 127),Z1976,Z1976⟩,⟨Z2768,Z6061,Z2768,Z2768⟩,⟨Z3873,(R Z7085 u82 82),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z275,Z4508,(R Z7474 u77 77),Z275⟩,⟨(R u96 Z1445 96),Z5203,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,Z5657,Z2183,Z2183⟩,⟨Z3009,(R Z6376 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z501 74),Z4802,(R Z7713 u89 89),(R u74 Z501 74)⟩,⟨(R u32 Z1628 32),Z5322,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u37 Z2315 37),Z5771,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3189,Z6676,Z3189,Z3189⟩⟩,⟨⟨Z740,Z4954,Z740,Z740⟩,⟨Z1839,Z5446,Z1839,Z1839⟩,⟨(R u112 Z2477 112),Z5869,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3569,Z6863,Z3569,Z3569⟩⟩,⟨⟨(R u21 Z1163 21),Z5062,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2020,Z5561,Z2020,Z2020⟩,⟨Z2807,(R Z6110 u77 77),Z2807,Z2807⟩,⟨Z3984,(R (R Z7296 u77 77) u89 89),Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z309,Z4656,(R (R Z7519 u82 82) u89 89),Z309⟩,⟨(R u21 Z1484 21),(R Z5234 u127 127),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2223,Z5696,Z2223,Z2223⟩,⟨Z3055,(R Z6494 u89 89),Z3055,Z3055⟩⟩,⟨⟨Z539,Z4854,Z7753,Z539⟩,⟨(R u96 Z1648 96),Z5363,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),Z5797,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3234,(R Z6717 u82 82),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4982,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1859,Z5468,Z1859,Z1859⟩,⟨Z2646,Z5950,Z2646,Z2646⟩,⟨Z3675,(R Z6944 u77 77),Z3675,Z3675⟩⟩,⟨⟨(R u32 Z1218 32),(R Z5087 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z5584,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2846,(R Z6237 u82 82),Z2846,Z2846⟩,⟨Z4088,(R Z7343 u89 89),Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4212,(R (R Z7435 u77 77) u89 89),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1316,Z5143,Z1316,Z1316⟩,⟨Z2110,(R Z5616 u127 127),Z2110,Z2110⟩,⟨(R u113 Z2930 113),(R Z6312 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z356,Z4749,(R Z7551 u82 82),Z356⟩,⟨(R u96 Z1546 96),(R Z5267 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),(R Z5724 u127 127),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3108,Z6560,Z3108,Z3108⟩⟩,⟨⟨(R Z591 u10 10),Z4899,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1749,(R Z5396 u127 127),Z1749,Z1749⟩,⟨(R u48 Z2408 48),Z5832,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,(R Z6789 u77 77),Z3395,Z3395⟩⟩,⟨⟨Z1015,Z5019,Z1015,Z1015⟩,⟨(R u37 Z1934 37),Z5492,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2734,Z6026,Z2734,Z2734⟩,⟨Z3827,(R Z7054 u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4352,(R Z7454 u77 77),(R (R Z189 u66 66) u67 67)⟩,⟨Z1413,Z5173,Z1413,Z1413⟩,⟨Z2164,Z5638,Z2164,Z2164⟩,⟨Z2984,(R Z6344 u77 77),Z2984,Z2984⟩⟩,⟨⟨Z405,Z4773,(R Z7693 u89 89),Z405⟩,⟨(R u32 Z1578 32),Z5304,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,Z5748,Z2295,Z2295⟩,⟨Z3158,Z6640,Z3158,Z3158⟩⟩,⟨⟨(R Z692 u10 10),Z4923,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5432,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2464 48),Z5857,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3465,(R Z6833 u89 89),Z3465,Z3465⟩⟩,⟨⟨(R u21 Z1105 21),Z5049,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1981 37),(R Z5520 u127 127),(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨Z2775,Z6074,Z2775,Z2775⟩,⟨Z3877,(R Z7090 u82 82),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z282,Z4536,(R Z7481 u77 77),Z282⟩,⟨(R u96 Z1452 96),Z5215,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2201,Z5666,Z2201,Z2201⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z6384 u82 82),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4811,(R Z7717 u89 89),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1632 32),Z5332,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2342 u101 101),(R Z5778 u127 127),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3202,Z6688,Z3202,Z3202⟩⟩,⟨⟨Z744,Z4961,Z744,Z744⟩,⟨Z1845,Z5454,Z1845,Z1845⟩,⟨(R u112 Z2481 112),Z5879,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3615,Z6883,Z3615,Z3615⟩⟩,⟨⟨(R u83 Z1191 83),Z5066,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R Z2024 u101 101),(R Z5565 u127 127),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z6130,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z4008,(R Z7301 u77 77),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4704,(R Z7524 u82 82),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5242,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2228,Z5702,Z2228,Z2228⟩,⟨Z3066,(R Z6512 u89 89),Z3066,Z3066⟩⟩,⟨⟨Z545,Z4863,Z7766,Z545⟩,⟨(R u96 Z1652 96),Z5371,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2375 112),Z5807,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6730,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4989,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1865,Z5473,Z1865,Z1865⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z5966,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3707,(R Z6950 u82 82),Z3707,Z3707⟩⟩,⟨⟨(R u96 Z1232 96),Z5097,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z5588,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2856,Z6265,Z2856,Z2856⟩,⟨Z4136,(R Z7351 u89 89),Z4136,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4232,(R (R Z7440 u77 77) u89 89),(R u2 (R u1 Z45 1) 2)⟩,⟨(R Z1333 u10 10),(R Z5147 u127 127),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2130,Z5620,Z2130,Z2130⟩,⟨Z2958,(R Z6322 u77 77),Z2958,Z2958⟩⟩,⟨⟨Z366,Z4754,(R Z7556 u82 82),Z366⟩,⟨(R u96 Z1556 96),Z5281,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),(R Z5731 u127 127),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z6576,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4903 u127 127),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5403,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2428 112),(R Z5837 u127 127),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3433,(R (R Z6795 u82 82) u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u83 Z1024 83),(R Z5028 u127 127),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1966,(R Z5498 u127 127),Z1966,Z1966⟩,⟨Z2754,Z6037,Z2754,Z2754⟩,⟨Z3831,(R Z7072 u77 77),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4428,(R Z7458 u77 77),(R u65 Z221 65)⟩,⟨(R u32 Z1424 32),Z5184,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2170,Z5645,Z2170,Z2170⟩,⟨(R Z2993 u114 114),(R (R Z6359 u82 82) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u74 Z486 74),Z4777,(R Z7698 u89 89),(R u74 Z486 74)⟩,⟨(R u32 Z1582 32),Z5308,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2305,(R Z5752 u127 127),Z2305,Z2305⟩,⟨Z3168,Z6650,Z3168,Z3168⟩⟩,⟨⟨(R u74 Z714 74),Z4930,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1822,Z5436,Z1822,Z1822⟩,⟨(R u48 Z2468 48),(R Z5861 u127 127),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3514,(R Z6837 u89 89),Z3514,Z3514⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5054,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1991 37),(R Z5541 u127 127),(R u37 Z1991 37),(R u37 Z1991 37)⟩,⟨(R Z2782 u114 114),Z6084,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3881,(R Z7118 u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z289,Z4584,(R Z7487 u77 77),Z289⟩,⟨Z1466,(R Z5221 u127 127),Z1466,Z1466⟩,⟨Z2208,Z5678,Z2208,Z2208⟩,⟨Z3035,(R Z6390 u82 82),Z3035,Z3035⟩⟩,⟨⟨Z518,Z4823,(R Z7728 u89 89),Z518⟩,⟨(R u32 Z1637 32),Z5342,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z5785 u127 127),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3210,Z6698,Z3210,Z3210⟩⟩,⟨⟨Z768,Z4969,Z768,Z768⟩,⟨Z1850,Z5458,Z1850,Z1850⟩,⟨(R u112 Z2485 112),Z5918,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3619,(R Z6921 u89 89),Z3619,Z3619⟩⟩,⟨⟨Z1201,Z5070,Z1201,Z1201⟩,⟨Z2028,(R Z5571 u127 127),Z2028,Z2028⟩,⟨Z2829,Z6144,Z2829,Z2829⟩,⟨Z4032,(R Z7305 u77 77),Z4032,Z4032⟩⟩⟩,⟨⟨⟨Z334,Z4724,(R Z7530 u82 82),Z334⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5253,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2232,(R Z5707 u127 127),Z2232,Z2232⟩,⟨Z3075,(R Z6525 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z554,(R Z4875 u127 127),Z7781,Z554⟩,⟨(R u96 Z1656 96),Z5376,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2385 112),Z5811,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6739,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u2 Z900 2),Z4997,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R u37 Z1873 37),Z5477,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2672,(R Z5971 u77 77),Z2672,Z2672⟩,⟨Z3715,(R Z6982 u89 89),Z3715,Z3715⟩⟩,⟨⟨(R u96 Z1241 96),Z5110,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z5596,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2865,Z6284,Z2865,Z2865⟩,⟨Z4152,Z7369,Z4152,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4276,(R Z7444 u77 77),Z159⟩,⟨(R Z1382 u19 19),Z5158,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2135,Z5627,Z2135,Z2135⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z6330 u77 77),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z379,Z4761,(R Z7563 u82 82),Z379⟩,⟨(R u96 Z1560 96),Z5290,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2273 112),(R Z5737 u127 127),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3150,Z6588,Z3150,Z3150⟩⟩,⟨⟨Z628,Z4910,Z628,Z628⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z5414 u127 127),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2434 112),(R Z5842 u127 127),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3439,(R Z6800 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z5035 u127 127),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1970,Z5503,Z1970,Z1970⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z6044 u77 77),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z3861,(R Z7078 u77 77),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z261,Z4452,(R Z7470 u77 77),Z261⟩,⟨(R u32 Z1431 32),(R Z5191 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2178 74),(R Z5652 u127 127),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z2998 u114 114),(R Z6367 u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u74 Z492 74),Z4782,(R Z7702 u89 89),(R u74 Z492 74)⟩,⟨(R u96 Z1603 96),(R Z5312 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u37 Z2310 37),Z5764,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3180,Z6664,Z3180,Z3180⟩⟩,⟨⟨Z735,(R Z4936 u127 127),Z735,Z735⟩,⟨Z1830,(R Z5442 u127 127),Z1830,Z1830⟩,⟨(R u112 Z2473 112),(R Z5865 u127 127),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3540,Z6842,Z3540,Z3540⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5058,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1997,(R Z5550 u127 127),Z1997,Z1997⟩,⟨Z2787,Z6098,Z2787,Z2787⟩,⟨Z3885,(R Z7127 u89 89),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4604,(R (R Z7515 u82 82) u89 89),(R Z296 u66 66)⟩,⟨(R u21 Z1477 21),Z5230,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2212,(R Z5686 u127 127),Z2212,Z2212⟩,⟨(R (R Z3050 u115 115) u127 127),(R Z6396 u82 82),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R Z4837 u127 127),Z7737,(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1643 96),Z5352,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),Z5792,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3228,Z6708,Z3228,Z3228⟩⟩,⟨⟨Z775,Z4977,Z775,Z775⟩,⟨Z1854,(R Z5463 u127 127),Z1854,Z1854⟩,⟨(R u113 Z2518 113),Z5938,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3656,(R Z6937 u77 77),Z3656,Z3656⟩⟩,⟨⟨(R u32 Z1210 32),Z5077,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),(R Z5580 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2838 u115 115) u127 127),Z6160,(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩,⟨Z4056,(R Z7311 u82 82),Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z341,Z4734,(R Z7536 u82 82),Z341⟩,⟨(R u32 Z1522 32),Z5259,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2236,Z5715,Z2236,Z2236⟩,⟨Z3081,Z6535,Z3081,Z3081⟩⟩,⟨⟨(R Z562 u67 67),(R Z4882 u127 127),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5382,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2389 112),(R Z5815 u127 127),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3333,Z6770,Z3333,Z3333⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5006,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),Z5481,(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6004,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3758,(R Z6988 u89 89),Z3758,Z3758⟩⟩,⟨⟨(R u96 Z1247 96),Z5122,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z5600,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2872,(R (R Z6293 u77 77) u82 82),Z2872,Z2872⟩,⟨Z4168,(R (R Z7404 u77 77) u82 82),Z4168,Z4168⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4192,(R (R Z7409 u77 77) u82 82),(R u65 Z32 65)⟩,⟨Z1307,Z5139,Z1307,Z1307⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5611,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2921 113),(R (R Z6308 u77 77) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4740,(R Z7548 u82 82),(R Z351 u67 67)⟩,⟨(R u32 Z1533 32),Z5264,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2243 48),Z5721,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3103,Z6548,Z3103,Z3103⟩⟩,⟨⟨(R Z586 u10 10),Z4896,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u2 Z1727 2),Z5392,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2405 48),Z5826,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3392,(R Z6786 u77 77),Z3392,Z3392⟩⟩,⟨⟨Z1009,Z5014,Z1009,Z1009⟩,⟨(R u37 Z1930 37),(R Z5487 u127 127),(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R u113 Z2712 113),Z6018,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3763,Z7018,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z186,Z4332,(R Z7450 u77 77),Z186⟩,⟨(R u83 Z1404 83),Z5167,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R Z2158 u10 10),Z5633,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2978,(R Z6338 u77 77),Z2978,Z2978⟩⟩,⟨⟨Z392,Z4769,(R Z7690 u89 89),Z392⟩,⟨(R u32 Z1574 32),Z5298,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),Z5744,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3155 u127 127),Z6600,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z671,(R Z4920 u127 127),Z671,Z671⟩,⟨(R Z1812 u115 115),Z5427,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2460 48),(R Z5852 u127 127),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3456,(R Z6829 u89 89),Z3456,Z3456⟩⟩,⟨⟨(R u21 Z1101 21),Z5042,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1977,Z5515,Z1977,Z1977⟩,⟨Z2769,Z6062,Z2769,Z2769⟩,⟨Z3874,(R Z7086 u82 82),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z276,(R Z4512 u127 127),(R Z7475 u77 77),Z276⟩,⟨(R u96 Z1446 96),Z5211,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2189,Z5658,Z2189,Z2189⟩,⟨Z3018,(R Z6377 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z504 74),Z4804,(R Z7714 u89 89),(R u74 Z504 74)⟩,⟨(R u32 Z1629 32),Z5324,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2318,Z5772,Z2318,Z2318⟩,⟨Z3190,Z6680,Z3190,Z3190⟩⟩,⟨⟨Z741,Z4955,Z741,Z741⟩,⟨Z1840,Z5447,Z1840,Z1840⟩,⟨(R u112 Z2478 112),(R Z5870 u127 127),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3575,Z6865,Z3575,Z3575⟩⟩,⟨⟨(R u21 Z1164 21),Z5063,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2021,Z5562,Z2021,Z2021⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z6112 u77 77),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨Z3988,(R Z7297 u77 77),Z3988,Z3988⟩⟩⟩,⟨⟨⟨Z310,Z4668,(R (R Z7520 u82 82) u89 89),Z310⟩,⟨Z1485,Z5235,Z1485,Z1485⟩,⟨Z2224,(R Z5697 u127 127),Z2224,Z2224⟩,⟨Z3056,(R Z6496 u89 89),Z3056,Z3056⟩⟩,⟨⟨Z541,Z4857,Z7755,Z541⟩,⟨(R u96 Z1649 96),Z5364,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2362 48),Z5800,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3235,(R Z6720 u89 89),Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4984,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1860,Z5470,Z1860,Z1860⟩,⟨Z2647,Z5951,Z2647,Z2647⟩,⟨Z3677,(R Z6945 u77 77),Z3677,Z3677⟩⟩,⟨⟨(R u32 Z1219 32),Z5089,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),(R Z5585 u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2847,(R Z6240 u82 82),Z2847,Z2847⟩,⟨Z4092,(R Z7344 u89 89),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4216,(R (R Z7437 u77 77) u89 89),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1325,Z5144,Z1325,Z1325⟩,⟨Z2113,Z5617,Z2113,Z2113⟩,⟨(R u113 Z2933 113),(R Z6313 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z357,(R Z4750 u127 127),(R Z7553 u82 82),Z357⟩,⟨(R u96 Z1547 96),Z5272,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2253 48),Z5727,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3109,Z6561,Z3109,Z3109⟩⟩,⟨⟨(R u74 Z593 74),(R Z4900 u127 127),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1759 u114 114),Z5397,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2409 48),Z5833,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,(R Z6790 u77 77),Z3397,Z3397⟩⟩,⟨⟨(R u83 Z1021 83),(R Z5020 u127 127),(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1943,(R Z5493 u127 127),Z1943,Z1943⟩,⟨Z2748,Z6028,Z2748,Z2748⟩,⟨Z3828,Z7058,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4384,(R Z7455 u77 77),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1414 32),(R Z5177 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2166 74),Z5641,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2985,(R Z6346 u77 77),Z2985,Z2985⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4774,(R Z7694 u89 89),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1579 32),Z5305,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u37 Z2300 37),(R Z5749 u127 127),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3163,Z6644,Z3163,Z3163⟩⟩,⟨⟨(R Z694 u10 10),Z4924,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1818,Z5433,Z1818,Z1818⟩,⟨(R u48 Z2465 48),Z5858,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3508,(R Z6834 u89 89),Z3508,Z3508⟩⟩,⟨⟨Z1121,(R Z5050 u127 127),Z1121,Z1121⟩,⟨(R u37 Z1988 37),Z5534,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2776,Z6076,Z2776,Z2776⟩,⟨Z3878,(R Z7091 u82 82),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z283,Z4548,(R Z7484 u77 77),Z283⟩,⟨(R u96 Z1456 96),Z5217,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,Z5667,Z2203,Z2203⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z6386 u82 82),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z4812 u127 127),(R Z7722 u89 89),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1633 32),Z5335,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z5782 u127 127),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3206,Z6692,Z3206,Z3206⟩⟩,⟨⟨Z747,Z4964,Z747,Z747⟩,⟨Z1846,Z5455,Z1846,Z1846⟩,⟨(R u112 Z2482 112),Z5882,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3616,(R Z6887 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u83 Z1192 83),Z5067,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R Z2025 u101 101),Z5566,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2816,Z6132,Z2816,Z2816⟩,⟨Z4012,(R Z7302 u77 77),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z4708 u127 127),(R Z7525 u82 82),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z5246 u127 127),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2229,(R Z5704 u127 127),Z2229,Z2229⟩,⟨Z3067,(R Z6516 u89 89),Z3067,Z3067⟩⟩,⟨⟨Z548,Z4865,Z7768,Z548⟩,⟨(R u96 Z1653 96),(R Z5372 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2376 112),Z5808,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6734 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4990 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1866,Z5474,Z1866,Z1866⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z5968,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3708,(R Z6952 u82 82),Z3708,Z3708⟩⟩,⟨⟨(R u96 Z1235 96),Z5100,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z5589,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2861,Z6272,Z2861,Z2861⟩,⟨Z4140,(R Z7352 u89 89),Z4140,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4236,(R (R Z7441 u77 77) u89 89),Z141⟩,⟨(R (R Z1355 u82 82) u89 89),Z5152,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2131,Z5623,Z2131,Z2131⟩,⟨Z2959,(R Z6324 u77 77),Z2959,Z2959⟩⟩,⟨⟨Z372,Z4757,(R Z7557 u82 82),Z372⟩,⟨(R u96 Z1557 96),Z5283,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),Z5732,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z6580,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z616,Z4904,Z616,Z616⟩,⟨Z1765,(R Z5407 u127 127),Z1765,Z1765⟩,⟨(R u112 Z2429 112),Z5838,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3434,(R Z6796 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u83 Z1025 83),Z5029,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1967,Z5499,Z1967,Z1967⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6040,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z3832,(R Z7073 u77 77),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z4432,(R Z7459 u77 77),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨(R u32 Z1425 32),Z5185,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2171 74),(R Z5646 u127 127),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z2994 u114 114),(R Z6361 u82 82),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u74 Z488 74),Z4779,(R Z7699 u89 89),(R u74 Z488 74)⟩,⟨(R u96 Z1599 96),(R Z5309 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u37 Z2306 37),Z5757,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3175,Z6652,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z715 74),Z4931,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1824,Z5437,Z1824,Z1824⟩,⟨(R u48 Z2469 48),(R Z5862 u127 127),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3515,(R Z6838 u89 89),Z3515,Z3515⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z5055 u127 127),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1992 37),Z5543,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R Z2783 u114 114),Z6088,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3882,(R Z7119 u89 89),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z293,(R Z4588 u127 127),(R Z7488 u77 77),Z293⟩,⟨(R u21 Z1474 21),Z5224,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2209,(R Z5679 u127 127),Z2209,Z2209⟩,⟨Z3041,(R Z6391 u82 82),Z3041,Z3041⟩⟩,⟨⟨Z519,Z4824,(R Z7729 u89 89),Z519⟩,⟨(R u32 Z1638 32),Z5343,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5786,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3222,Z6700,Z3222,Z3222⟩⟩,⟨⟨(R Z771 u77 77),Z4971,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1851,Z5459,Z1851,Z1851⟩,⟨(R u112 Z2487 112),Z5926,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3620,(R (R Z6932 u77 77) u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u32 Z1203 32),Z5071,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2029 u101 101),Z5575,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R (R Z2834 u115 115) u127 127),Z6148,(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,⟨Z4044,(R Z7306 u77 77),Z4044,Z4044⟩⟩⟩,⟨⟨⟨Z335,(R Z4728 u127 127),(R Z7532 u82 82),Z335⟩,⟨Z1519,Z5256,Z1519,Z1519⟩,⟨Z2233,Z5711,Z2233,Z2233⟩,⟨Z3077,(R Z6528 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z557,Z4878,Z7783,Z557⟩,⟨(R u96 Z1657 96),Z5377,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2386 112),Z5812,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6764 u77 77),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5000,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),Z5478,(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165)⟩,⟨Z2673,(R Z5976 u82 82),Z2673,Z2673⟩,⟨Z3716,(R Z6983 u89 89),Z3716,Z3716⟩⟩,⟨⟨(R u96 Z1242 96),Z5116,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R Z5597 u127 127),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2866,Z6288,Z2866,Z2866⟩,⟨Z4156,(R (R (R Z7400 u77 77) u82 82) u89 89),Z4156,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4280,(R Z7446 u77 77),Z160⟩,⟨(R Z1385 u19 19),Z5160,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2136,Z5628,Z2136,Z2136⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6332 u77 77),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z380,Z4762,(R Z7564 u82 82),Z380⟩,⟨(R u96 Z1561 96),(R Z5291 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2274 112),Z5738,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3151,Z6589,Z3151,Z3151⟩⟩,⟨⟨Z634,Z4912,Z634,Z634⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z5417 u127 127),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2436 112),Z5845,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3451,(R Z6801 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5036,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1971 u101 101),(R Z5505 u127 127),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2762,(R Z6045 u82 82),Z2762,Z2762⟩,⟨Z3862,(R Z7080 u77 77),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z262,Z4464,(R Z7471 u77 77),Z262⟩,⟨(R u32 Z1432 32),(R Z5192 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2180 74),Z5653,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2999,(R Z6368 u82 82),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z495 74),(R Z4783 u127 127),(R Z7703 u89 89),(R u74 Z495 74)⟩,⟨(R u96 Z1604 96),Z5318,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u37 Z2312 37),Z5765,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3181,Z6668,Z3181,Z3181⟩⟩,⟨⟨Z736,Z4940,Z736,Z736⟩,⟨Z1831,Z5443,Z1831,Z1831⟩,⟨(R u112 Z2474 112),Z5866,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3543,Z6844,Z3543,Z3543⟩⟩,⟨⟨(R Z1147 u82 82),Z5059,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2002,Z5551,Z2002,Z2002⟩,⟨Z2795,Z6100,Z2795,Z2795⟩,⟨Z3886,Z7133,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4616,(R (R Z7516 u82 82) u89 89),(R Z299 u66 66)⟩,⟨(R u21 Z1480 21),Z5231,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2214,Z5687,Z2214,Z2214⟩,⟨(R (R Z3051 u115 115) u127 127),(R Z6397 u82 82),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R Z4848 u127 127),Z7740,(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1645 96),Z5353,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),Z5794,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3229,Z6710,Z3229,Z3229⟩⟩,⟨⟨Z777,Z4979,Z777,Z777⟩,⟨Z1856,Z5464,Z1856,Z1856⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z5942,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3658,(R Z6939 u77 77),Z3658,Z3658⟩⟩,⟨⟨(R u32 Z1212 32),Z5079,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),Z5581,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2839 u115 115) u127 127),Z6164,(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,⟨Z4064,(R Z7313 u82 82),Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z342,Z4735,(R Z7537 u82 82),Z342⟩,⟨(R u32 Z1523 32),Z5260,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2237,(R Z5716 u127 127),Z2237,Z2237⟩,⟨Z3092,Z6536,Z3092,Z3092⟩⟩,⟨⟨(R Z563 u67 67),Z4883,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5383,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2390 112),(R Z5816 u127 127),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3335,(R (R Z6779 u77 77) u82 82),Z3335,Z3335⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5007,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1924,Z5482,Z1924,Z1924⟩,⟨(R (R Z2677 u114 114) u115 115),Z6008,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3759,(R Z6990 u89 89),Z3759,Z3759⟩⟩,⟨⟨Z1255,Z5127,Z1255,Z1255⟩,⟨(R u112 Z2076 112),Z5602,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2887,(R (R Z6294 u77 77) u82 82),Z2887,Z2887⟩,⟨Z4172,(R (R Z7405 u77 77) u82 82),Z4172,Z4172⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z4196,(R (R Z7410 u77 77) u82 82),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1309,Z5140,Z1309,Z1309⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5612,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u113 Z2924 113),(R Z6309 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4743,(R Z7549 u82 82),(R Z352 u67 67)⟩,⟨(R u32 Z1534 32),Z5265,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2247 48),Z5722,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3104,Z6552,Z3104,Z3104⟩⟩,⟨⟨(R Z588 u10 10),(R Z4897 u127 127),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u2 Z1730 2),Z5393,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2406 48),Z5830,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3393,(R Z6787 u77 77),Z3393,Z3393⟩⟩,⟨⟨(R Z1010 u19 19),Z5015,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨(R u37 Z1931 37),Z5488,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u113 Z2718 113),Z6020,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3764,Z7021,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z187,Z4336,(R Z7451 u77 77),Z187⟩,⟨(R u83 Z1406 83),(R Z5171 u127 127),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R Z2159 u10 10),Z5636,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2979,(R Z6340 u77 77),Z2979,Z2979⟩⟩,⟨⟨Z403,Z4770,(R Z7691 u89 89),Z403⟩,⟨(R u32 Z1575 32),Z5301,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z5745,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3156,Z6632,Z3156,Z3156⟩⟩,⟨⟨Z679,Z4921,Z679,Z679⟩,⟨(R (R Z1814 u67 67) u115 115),Z5429,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2461 48),Z5855,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3460,(R Z6830 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R u21 Z1102 21),Z5045,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1978 37),Z5516,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2770,Z6064,Z2770,Z2770⟩,⟨Z3875,(R Z7088 u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z277,Z4516,(R Z7479 u77 77),Z277⟩,⟨(R u96 Z1450 96),Z5212,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2192,(R Z5662 u127 127),Z2192,Z2192⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z6380 u82 82),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4806,(R Z7715 u89 89),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1630 32),Z5330,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2327,(R Z5773 u127 127),Z2327,Z2327⟩,⟨Z3193,Z6684,Z3193,Z3193⟩⟩,⟨⟨Z742,Z4959,Z742,Z742⟩,⟨Z1843,Z5449,Z1843,Z1843⟩,⟨(R u112 Z2479 112),(R Z5871 u127 127),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3579,Z6870,Z3579,Z3579⟩⟩,⟨⟨(R Z1173 u19 19),Z5064,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2022,Z5563,Z2022,Z2022⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z6113 u82 82),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z3992,(R Z7298 u77 77),Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z320,Z4688,(R (R Z7521 u82 82) u89 89),Z320⟩,⟨(R u21 Z1486 21),Z5236,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2226,Z5700,Z2226,Z2226⟩,⟨Z3060,(R Z6505 u89 89),Z3060,Z3060⟩⟩,⟨⟨Z542,(R Z4858 u127 127),Z7758,Z542⟩,⟨(R u96 Z1650 96),Z5365,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2363 48),(R Z5801 u127 127),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3236,Z6722,Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4985,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1863,Z5471,Z1863,Z1863⟩,⟨Z2648,Z5956,Z2648,Z2648⟩,⟨Z3680,(R (R Z6948 u82 82) u89 89),Z3680,Z3680⟩⟩,⟨⟨(R u32 Z1221 32),Z5091,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),(R Z5586 u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2852,Z6253,Z2852,Z2852⟩,⟨Z4104,(R Z7346 u89 89),Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4220,(R (R Z7438 u77 77) u89 89),(R u2 (R u1 Z41 1) 2)⟩,⟨(R Z1328 u10 10),Z5145,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2121,Z5618,Z2121,Z2121⟩,⟨(R u113 Z2936 113),(R Z6314 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z359,Z4751,(R Z7554 u82 82),Z359⟩,⟨(R u96 Z1548 96),(R Z5276 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),Z5728,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3115,Z6564,Z3115,Z3115⟩⟩,⟨⟨(R u74 Z594 74),Z4901,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5398,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2410 48),(R Z5834 u127 127),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,(R Z6791 u77 77),Z3399,Z3399⟩⟩,⟨⟨(R u83 Z1022 83),Z5024,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1950,Z5494,Z1950,Z1950⟩,⟨Z2749,Z6029,Z2749,Z2749⟩,⟨Z3829,(R (R Z7068 u77 77) u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4404,(R Z7456 u77 77),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),(R Z5182 u127 127),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2167,(R Z5642 u127 127),Z2167,Z2167⟩,⟨Z2988,(R Z6348 u77 77),Z2988,Z2988⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4775,(R Z7695 u89 89),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1580 32),(R Z5306 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2302,Z5750,Z2302,Z2302⟩,⟨Z3164,Z6648,Z3164,Z3164⟩⟩,⟨⟨Z695,Z4926,Z695,Z695⟩,⟨Z1820,Z5434,Z1820,Z1820⟩,⟨(R u48 Z2466 48),(R Z5859 u127 127),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3509,(R Z6835 u89 89),Z3509,Z3509⟩⟩,⟨⟨Z1137,Z5051,Z1137,Z1137⟩,⟨(R u37 Z1989 37),Z5537,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2780,Z6080,Z2780,Z2780⟩,⟨Z3879,(R Z7093 u82 82),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z287,Z4556,(R Z7485 u77 77),Z287⟩,⟨(R u96 Z1457 96),Z5218,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,Z5670,Z2204,Z2204⟩,⟨Z3028,(R Z6388 u82 82),Z3028,Z3028⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4818,(R Z7723 u89 89),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1634 32),Z5336,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2344 u77 77),Z5783,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3207,Z6696,Z3207,Z3207⟩⟩,⟨⟨Z748,(R Z4965 u127 127),Z748,Z748⟩,⟨Z1847,Z5456,Z1847,Z1847⟩,⟨(R u112 Z2483 112),(R Z5895 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3617,(R Z6890 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u83 Z1193 83),Z5068,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R Z2026 u101 101),Z5567,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2817,Z6133,Z2817,Z2817⟩,⟨Z4024,(R Z7303 u77 77),Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z328,Z4716,(R Z7527 u82 82),Z328⟩,⟨(R (R Z1516 u77 77) u85 85),Z5247,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2230,Z5705,Z2230,Z2230⟩,⟨Z3068,(R Z6520 u89 89),Z3068,Z3068⟩⟩,⟨⟨Z550,(R Z4867 u127 127),Z7778,Z550⟩,⟨(R u96 Z1654 96),Z5374,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2377 112),Z5809,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6737 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z894,Z4995,Z894,Z894⟩,⟨Z1869,Z5475,Z1869,Z1869⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z5969 u77 77),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3710,(R Z6953 u82 82),Z3710,Z3710⟩⟩,⟨⟨(R u96 Z1236 96),(R Z5101 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z5590,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2862,Z6276,Z2862,Z2862⟩,⟨Z4144,Z7358,Z4144,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z4248,(R (R Z7442 u77 77) u89 89),(R u2 Z152 2)⟩,⟨Z1360,Z5154,Z1360,Z1360⟩,⟨Z2133,(R Z5624 u127 127),Z2133,Z2133⟩,⟨Z2962,(R Z6326 u77 77),Z2962,Z2962⟩⟩,⟨⟨Z377,Z4758,(R Z7560 u82 82),Z377⟩,⟨(R u96 Z1558 96),Z5287,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),Z5733,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3137,Z6582,Z3137,Z3137⟩⟩,⟨⟨Z621,Z4906,Z621,Z621⟩,⟨Z1770,Z5410,Z1770,Z1770⟩,⟨(R u112 Z2431 112),Z5840,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3436,(R Z6797 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R Z1041 u82 82),Z5030,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1968,Z5501,Z1968,Z1968⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z6041 u77 77),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z3859,(R Z7075 u77 77),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z247,Z4436,(R Z7460 u77 77),Z247⟩,⟨(R u32 Z1426 32),(R Z5186 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2172 74),(R Z5649 u127 127),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z2996 u114 114),(R Z6364 u82 82),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u74 Z489 74),Z4780,(R Z7700 u89 89),(R u74 Z489 74)⟩,⟨(R u96 Z1600 96),Z5310,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2308,Z5759,Z2308,Z2308⟩,⟨Z3176,Z6656,Z3176,Z3176⟩⟩,⟨⟨(R Z721 u77 77),Z4932,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1827,Z5438,Z1827,Z1827⟩,⟨(R u48 Z2471 48),Z5863,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3533,Z6839,Z3533,Z3533⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z5056 u127 127),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1993 37),Z5547,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨(R Z2785 u114 114),Z6092,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3883,(R Z7121 u89 89),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4596,(R (R Z7512 u82 82) u89 89),(R Z294 u66 66)⟩,⟨(R u21 Z1475 21),Z5227,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2210,Z5680,Z2210,Z2210⟩,⟨(R (R Z3046 u115 115) u127 127),(R Z6392 u82 82),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z522,Z4827,(R Z7732 u89 89),Z522⟩,⟨(R u32 Z1639 32),Z5347,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2349 48),(R Z5787 u127 127),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3223,Z6701,Z3223,Z3223⟩⟩,⟨⟨(R Z773 u77 77),Z4973,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1852,Z5460,Z1852,Z1852⟩,⟨(R u113 Z2515 113),Z5930,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3653,(R (R Z6935 u77 77) u89 89),Z3653,Z3653⟩⟩,⟨⟨(R u32 Z1206 32),(R Z5072 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),Z5578,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2835 u115 115) u127 127),Z6152,(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,⟨(R Z4048 u127 127),(R (R Z7309 u82 82) u89 89),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨Z336,(R Z4732 u127 127),(R Z7533 u82 82),Z336⟩,⟨(R u32 Z1520 32),(R Z5257 u127 127),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2234,Z5712,Z2234,Z2234⟩,⟨Z3078,(R Z6532 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R Z559 u67 67),Z4879,Z7829,(R Z559 u67 67)⟩,⟨(R u96 Z1658 96),Z5380,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2387 112),(R Z5813 u127 127),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6765 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u83 Z967 83),(R Z5001 u127 127),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),Z5479,(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,⟨Z2674,Z5992,Z2674,Z2674⟩,⟨Z3719,(R Z6985 u89 89),Z3719,Z3719⟩⟩,⟨⟨(R u96 Z1244 96),Z5118,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z5598,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2867,Z6290,Z2867,Z2867⟩,⟨Z4160,(R (R Z7401 u77 77) u82 82),Z4160,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4288,(R Z7447 u77 77),Z161⟩,⟨(R u83 Z1394 83),Z5161,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2138,Z5630,Z2138,Z2138⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z6333 u77 77),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z385,Z4763,(R Z7565 u82 82),Z385⟩,⟨Z1570,Z5292,Z1570,Z1570⟩,⟨(R u112 Z2275 112),Z5741,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3152 u127 127),Z6592,(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4913,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5420,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2456 48),(R Z5846 u127 127),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3452,(R Z6802 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5037,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z1972 u101 101),Z5506,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2763,(R Z6046 u82 82),Z2763,Z2763⟩,⟨Z3863,(R Z7081 u77 77),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z263,(R Z4468 u127 127),(R Z7472 u77 77),Z263⟩,⟨(R u96 Z1440 96),Z5195,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2181 74),Z5654,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3005,(R Z6373 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z497 74),Z4794,(R Z7704 u89 89),(R u74 Z497 74)⟩,⟨(R u96 Z1606 96),Z5319,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u37 Z2313 37),(R Z5767 u127 127),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3182,Z6670,Z3182,Z3182⟩⟩,⟨⟨Z737,Z4946,Z737,Z737⟩,⟨Z1832,Z5444,Z1832,Z1832⟩,⟨(R u112 Z2475 112),(R Z5867 u127 127),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3564,Z6847,Z3564,Z3564⟩⟩,⟨⟨Z1148,Z5060,Z1148,Z1148⟩,⟨Z2009,Z5555,Z2009,Z2009⟩,⟨Z2796,Z6105,Z2796,Z2796⟩,⟨Z3976,Z7154,Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z300,(R Z4620 u127 127),(R (R Z7517 u82 82) u89 89),Z300⟩,⟨(R u21 Z1481 21),Z5232,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2217,(R Z5692 u127 127),Z2217,Z2217⟩,⟨Z3052,(R Z6398 u82 82),Z3052,Z3052⟩⟩,⟨⟨(R (R Z537 u3 3) u139 139),Z4850,Z7750,(R (R Z537 u3 3) u139 139)⟩,⟨(R u96 Z1646 96),Z5357,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),(R Z5795 u127 127),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3232,Z6712,Z3232,Z3232⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4980,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1857,Z5466,Z1857,Z1857⟩,⟨Z2628,Z5943,Z2628,Z2628⟩,⟨Z3660,(R Z6941 u77 77),Z3660,Z3660⟩⟩,⟨⟨(R u32 Z1215 32),Z5080,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),Z5582,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2840,Z6168,Z2840,Z2840⟩,⟨Z4068,(R Z7316 u82 82),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4736,(R Z7538 u82 82),(R Z347 u67 67)⟩,⟨(R u32 Z1530 32),Z5261,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2238,Z5717,Z2238,Z2238⟩,⟨Z3099,Z6541,Z3099,Z3099⟩⟩,⟨⟨(R Z564 u67 67),(R Z4888 u127 127),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1712,Z5384,Z1712,Z1712⟩,⟨Z2401,Z5817,Z2401,Z2401⟩,⟨Z3337,(R (R Z6782 u77 77) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z989,Z5008,Z989,Z989⟩,⟨(R u37 Z1925 37),Z5483,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6012,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3760,(R Z6991 u89 89),Z3760,Z3760⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5133,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2083,Z5603,Z2083,Z2083⟩,⟨Z2890,(R (R Z6295 u77 77) u82 82),Z2890,Z2890⟩,⟨Z4176,(R (R Z7406 u77 77) u82 82),Z4176,Z4176⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33378 ok33378)
