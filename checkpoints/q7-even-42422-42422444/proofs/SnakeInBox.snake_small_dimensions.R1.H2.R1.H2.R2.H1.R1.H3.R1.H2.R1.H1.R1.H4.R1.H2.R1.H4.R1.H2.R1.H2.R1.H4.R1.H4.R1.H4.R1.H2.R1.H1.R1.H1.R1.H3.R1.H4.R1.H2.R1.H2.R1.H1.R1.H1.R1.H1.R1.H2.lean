import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s28078 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 918841537910636588) (lf 1335435) (lf 1335435)) (node (lf 33538661834789) (lf 91268122460174) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448841) (lf 6567788569145960087572) (lf 5436448841) (lf 5436448841)) (lf 8054038582)) (node (node (lf 46182978256917) (lf 1135019267223158860) (lf 46182978256917) (lf 46182978256917)) (node (lf 8254906427) (lf 891803996489564198) (lf 8254906427) (lf 8254906427)) (node (lf 122609976631495) (lf 9002902905366661087258) (lf 122609976631495) (lf 122609976631495)) (lf 3416479)) (node (node (lf 86322065875085) (lf 6862900447727854010392) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564857) (lf 1044912086343516172) (lf 1564857) (lf 1564857)) (node (lf 6241869853) (lf 1108019656671526948) (lf 6241869853) (lf 6241869853)) (lf 3440993)) (node (node (lf 401453) (lf 8855247890182446678046) (lf 401453) (lf 401453)) (node (lf 1663051) (lf 909818389160312846) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 7748542345840383574084) (lf 16846282987) (lf 16846282987)) (lf 1080953530968047640))) (node (node (node (lf 13624254603) (lf 981880387217866798) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675520925844) (lf 747686058761961492) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 50033618231379) (lf 8781541973183208931348) (lf 50033618231379) (lf 50033618231379)) (lf 113643749955258445145505848)) (node (node (lf 14362787992) (lf 1135026963804553306) (lf 14362787992) (lf 14362787992)) (node (lf 1548349) (lf 891820489163980868) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 9224480007033692536858) (lf 5973385289) (lf 5973385289)) (lf 3391773)) (node (node (lf 14966579355) (lf 8043492070646436053020) (lf 14966579355) (lf 14966579355)) (node (lf 46184589230149) (lf 7748434228663000907788) (lf 46184589230149) (lf 46184589230149)) (node (lf 14967070879) (lf 9076680881059448520742) (lf 14967070879) (lf 14967070879)) (lf 3473785)) (node (node (lf 3154436111) (lf 9298086841542593069086) (lf 3154436111) (lf 3154436111)) (node (lf 51132458688581) (lf 909834881834975246) (lf 51132458688581) (lf 51132458688581)) (node (lf 61580100878382) (lf 9224471024023693590598) (lf 61580100878382) (lf 61580100878382)) (lf 963859940924637212))) (node (node (node (lf 112710479126669) (lf 900819991971561526) (lf 112710479126669) (lf 112710479126669)) (node (lf 16577388723) (lf 882794047985975322) (lf 16577388723) (lf 16577388723)) (node (lf 64327135158293) (lf 1098962979258662938) (lf 64327135158293) (lf 64327135158293)) (lf 16980599003)) (node (node (lf 1269787) (lf 6346391609265000529936) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 1108000967859552338) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 1071954575231434788) (lf 1794139) (lf 1794139)) (lf 3375413)) (node (node (lf 2953117733) (lf 7822257242551085383708) (lf 2953117733) (lf 2953117733)) (node (lf 5839118407) (lf 81366276538382) (lf 5839118407) (lf 5839118407)) (node (lf 1777825) (lf 9002956955159259398182) (lf 1777825) (lf 1777825)) (lf 783715955024183312)) (node (node (lf 3288719377) (lf 8855419035764380090414) (lf 3288719377) (lf 3288719377)) (node (lf 114362968211596) (lf 1126010965704917006) (lf 114362968211596) (lf 114362968211596)) (lf 132507191877809) (lf 918823944785068062))) (node (node (node (lf 43433863667727) (lf 1116994973108994106) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639157) (lf 107762944606244) (lf 12416639157) (lf 12416639157)) (node (lf 1098997070630109332) (lf 7748434236359582302234) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 139105000128700)) (node (node (lf 120409073901723) (lf 7527055287578597376016) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 7231790286609372577804) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 1126008766681628708) (lf 122610245066955) (lf 122610245066955)) (lf 3490121)) (node (node (lf 10920940896786848227364) (lf 9298140883638609985564) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 119310502125765) (lf 1107970178647539726) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500509225) (lf 7748542335944778924082) (lf 66527500509225) (lf 66527500509225)) (lf 756694357796782104)) (node (node (lf 16174686377) (lf 137449759055994) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967751) (lf 7748326146669990330388) (lf 131405666967751) (lf 131405666967751)) (lf 139104933028021) (lf 819747502097350696)))) (node (node (node (node (lf 581647) (lf 981879287706239020) (lf 581647) (lf 581647)) (node (lf 31339638464533) (lf 108862456250382) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448525) (lf 7748380189865518874644) (lf 14027448525) (lf 14027448525)) (lf 16712130743)) (node (node (lf 117110136348821) (lf 1117005968225271886) (lf 117110136348821) (lf 117110136348821)) (node (lf 67623924949019) (lf 945847192018108454) (lf 67623924949019) (lf 67623924949019)) (node (lf 14430134471) (lf 8560235090792355086362) (lf 14430134471) (lf 14430134471)) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 8043618169236979400728) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548465) (lf 6567788564747913576460) (lf 1548465) (lf 1548465)) (node (lf 8389369933) (lf 7453286337776762372134) (lf 8389369933) (lf 8389369933)) (lf 3539297)) (node (node (lf 499757) (lf 7527109338470707314718) (lf 499757) (lf 499757)) (node (lf 6040420427) (lf 1098969576328445966) (lf 6040420427) (lf 6040420427)) (node (lf 8389533773) (lf 9224317900536851087428) (lf 8389533773) (lf 8389533773)) (lf 734173611149213724))) (node (node (node (lf 24740957921293) (lf 819754099167117364) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 909815645347594260) (lf 65424767508519) (lf 65424767508519)) (node (lf 6040502355) (lf 9002956945263654748180) (lf 6040502355) (lf 6040502355)) (lf 136905775456473)) (node (node (lf 1261038684137005076) (lf 5756068777307456864272) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8389107771) (lf 1107993271278157892) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 909818389160312868) (lf 8120901657) (lf 8120901657)) (lf 3522845)) (node (node (lf 270367) (lf 8043537106642709839900) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 7453367388276404027404) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827023) (lf 8781541983078813581350) (lf 1827023) (lf 1827023)) (lf 3391869)) (node (node (lf 61026049777679) (lf 9150566932148176764958) (lf 61026049777679) (lf 61026049777679)) (node (lf 5167996941) (lf 1098986069003108366) (lf 5167996941) (lf 5167996941)) (node (lf 16175194287) (lf 8781695129655400267858) (lf 16175194287) (lf 16175194287)) (lf 1116982328255512604))) (node (node (node (lf 918820095555379338) (lf 963870386754863158) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 9076653869361651925158) (lf 909815645750247450) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 7231871359099246788634) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846250171)) (node (node (lf 50031738740763) (lf 7526983229984559317008) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 747674506507698188) (lf 16980091037) (lf 16980091037)) (node (lf 51133398212635) (lf 945863679390810148) (lf 51133398212635) (lf 51133398212635)) (lf 3391803)) (node (node (lf 30239724216359) (lf 9150422815860589019164) (lf 30239724216359) (lf 30239724216359)) (node (lf 113263121064130) (lf 891794094777597966) (lf 113263121064130) (lf 113263121064130)) (node (lf 1876163) (lf 9003083055948826001446) (lf 1876163) (lf 1876163)) (lf 900809545336029200)) (node (node (lf 7583703085) (lf 8043618185729653817398) (lf 7583703085) (lf 7583703085)) (node (lf 44535523139599) (lf 1108000964973576206) (lf 44535523139599) (lf 44535523139599)) (lf 132506722107568) (lf 954870333990141982))) (node (node (node (lf 11879456909) (lf 927851485340483656) (lf 11879456909) (lf 11879456909)) (node (lf 12416622761) (lf 108860308766756) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254343) (lf 9224173762259030786074) (lf 65426915254343) (lf 65426915254343)) (lf 16846348511)) (node (node (lf 981886983818403978) (lf 6346382606463792283672) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564847) (lf 693631310845132812) (lf 1564847) (lf 1564847)) (node (lf 138003407855819) (lf 1107996566926999588) (lf 138003407855819) (lf 138003407855819)) (lf 3539279)) (node (node (lf 128105521160359) (lf 7379472335485979164702) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027399367) (lf 107756703219726) (lf 14027399367) (lf 14027399367)) (node (lf 65977744687144) (lf 9224281861844227407922) (lf 65977744687144) (lf 65977744687144)) (lf 878297595049787416)) (node (node (lf 32439284441139) (lf 76968230133772) (lf 32439284441139) (lf 32439284441139)) (node (lf 131406606491847) (lf 9224065672569438814228) (lf 131406606491847) (lf 131406606491847)) (lf 139104664461525) (lf 927833893154439208)))) (node (node (node (node (lf 13490266257) (lf 810743601377476654) (lf 13490266257) (lf 13490266257)) (node (lf 134702322573461) (lf 134151224066062) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432137) (lf 7231925398996240449556) (lf 14027432137) (lf 14027432137)) (lf 2039929)) (node (node (lf 116560313385109) (lf 1117009266760155220) (lf 116560313385109) (lf 116560313385109)) (node (lf 138001528610971) (lf 1098969576328445985) (lf 138001528610971) (lf 138001528610971)) (node (lf 16577716439) (lf 8781695098869074690074) (lf 16577716439) (lf 16577716439)) (lf 3490065)) (node (node (lf 846764701413179532) (lf 6641539521041959993372) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1450145) (lf 7748380185467472363532) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 9002812839971183280166) (lf 6376087631) (lf 6376087631)) (lf 3457393)) (node (node (lf 12617908397) (lf 8043618172535514284062) (lf 12617908397) (lf 12617908397)) (node (lf 120410282221707) (lf 891810587452260366) (lf 120410282221707) (lf 120410282221707)) (node (lf 8322416716) (lf 8560199086184591867974) (lf 8322416716) (lf 8322416716)) (lf 783715955829489692))) (node (node (node (lf 41784394776589) (lf 927840490224205876) (lf 41784394776589) (lf 41784394776589)) (node (lf 11437512784544570728498) (lf 1098959680723755028) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 119860996235458) (lf 747682203089272858) (lf 119860996235458) (lf 119860996235458)) (lf 1121531562716496056)) (node (node (lf 10330573028833030774804) (lf 6862873421732043227152) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094009373) (lf 1071965573770756166) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 1098969576328445988) (lf 14564384921) (lf 14564384921)) (lf 3473695)) (node (node (lf 1319071) (lf 6715398554930970476572) (lf 1319071) (lf 1319071)) (node (lf 954875284611965122) (lf 8560181039900245147660) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1056857) (lf 7748542329347709157414) (lf 1056857) (lf 1056857)) (lf 3506557)) (node (node (lf 104465417232550) (lf 9297933724652820332584) (lf 104465417232550) (lf 104465417232550)) (node (lf 114912724082885) (lf 945864778902454286) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040714415) (lf 9224471046013926146158) (lf 16040714415) (lf 16040714415)) (lf 878296495940796446))) (node (node (node (lf 2080514063) (lf 900822190994817082) (lf 2080514063) (lf 2080514063)) (node (lf 3825655833) (lf 1107974029354909722) (lf 3825655833) (lf 3825655833)) (node (lf 117112149942421) (lf 8560036932408750424090) (lf 117112149942421) (lf 117112149942421)) (lf 8389615733)) (node (node (lf 87421711769739) (lf 6420241635954756255760) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228341791) (lf 945832893064790028) (lf 4228341791) (lf 4228341791)) (node (lf 52232909840411) (lf 1107993268392067108) (lf 52232909840411) (lf 52232909840411)) (lf 3440961)) (node (node (lf 100617059377319) (lf 8043699236229295472668) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 747682203089190926) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 7453367409167124955186) (lf 16443580645) (lf 16443580645)) (lf 981874338628845584)) (node (node (lf 11879702701) (lf 8043735281518988918842) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330891) (lf 1108013059601661966) (lf 61029271330891) (lf 61029271330891)) (lf 66528305913909) (lf 1080953531370700830))) (node (node (node (lf 936845490254913676) (lf 1080973872671359048) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16711622825) (lf 130849265975329) (lf 16711622825) (lf 16711622825)) (node (lf 12617996333166656897094) (lf 8560172040397571784730) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 16577847519)) (node (node (lf 33537051025429) (lf 7526974227183351070744) (lf 33537051025429) (lf 33537051025429)) (node (lf 516145) (lf 8781343810401557757964) (lf 516145) (lf 516145)) (node (lf 1126021967331868874) (lf 1098993765584617508) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3359063)) (node (node (lf 1044936280432255142) (lf 9150359766565317345310) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107132035269) (lf 127550328438798) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803241) (lf 9224317890641246437426) (lf 136905372803241) (lf 136905372803241)) (lf 878304192119652376)) (node (node (lf 3892756531) (lf 891801246301208588) (lf 3892756531) (lf 3892756531)) (node (lf 1071978771065200842) (lf 891794094777729044) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 1135043461982748884) (lf 1116985077504344104)))) (node (node (node (node (lf 13423149200) (lf 918829992434565166) (lf 13423149200) (lf 13423149200)) (node (lf 1098981675520925874) (lf 725164212334313492) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14027399313) (lf 8560090972305744085012) (lf 14027399313) (lf 14027399313)) (lf 66528440295513)) (node (node (lf 14429905049) (lf 1117010366271782998) (lf 14429905049) (lf 14429905049)) (node (lf 9224227824150620029082) (lf 882803394304573490) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401685) (lf 9076870025646728658970) (lf 5973401685) (lf 5973401685)) (lf 3473689)) (node (node (lf 10551960982613844549658) (lf 7526983236581629083676) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1663171) (lf 9224119711366920847372) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 7748515307749944885286) (lf 6375989279) (lf 6375989279)) (lf 3375481)) (node (node (lf 103365905588364) (lf 8043681222930297585694) (lf 103365905588364) (lf 103365905588364)) (node (lf 8634058123378647646346) (lf 1071954575231434766) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 9076743949046417866822) (lf 1957999) (lf 1957999)) (lf 900809546141335580))) (node (node (node (lf 112709673787531) (lf 1080962877555081268) (lf 112709673787531) (lf 112709673787531)) (node (lf 16577405111) (lf 88521021095962) (lf 16577405111) (lf 16577405111)) (node (lf 48933972369429) (lf 909811792090529818) (lf 48933972369429) (lf 48933972369429)) (lf 8322506842)) (node (node (lf 1777817) (lf 6862891436130552741904) (lf 1777817) (lf 1777817)) (node (lf 12685107373) (lf 1071967769371164705) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 891810587452260388) (lf 16711885001) (lf 16711885001)) (lf 3506473)) (node (node (lf 1368227) (lf 8043564128240474112028) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 7748542315054057996300) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 9076707902657212792870) (lf 1827033) (lf 1827033)) (lf 734172510832263184)) (node (node (lf 130854635823270) (lf 7822230229749414133804) (lf 130854635823270) (lf 130854635823270)) (node (lf 114362968260804) (lf 1107994367903711246) (lf 114362968260804) (lf 114362968260804)) (lf 7584161873) (lf 819744752982736926))) (node (node (node (lf 43433863553039) (lf 963872585778118714) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639541) (lf 91268122460196) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771093) (lf 9224119719063502241818) (lf 134704738771093) (lf 134704738771093)) (lf 8389566525)) (node (node (lf 120407060603019) (lf 7600833256674315042832) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325111) (lf 1107962482066046988) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694811) (lf 1044943972181000228) (lf 67626072694811) (lf 67626072694811)) (lf 3547567)) (node (node (lf 1384489) (lf 9298113862040845713436) (lf 1384489) (lf 1384489)) (node (lf 12101460473106039095364) (lf 909811792090447886) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1908841) (lf 8560181060790966075442) (lf 1908841) (lf 1908841)) (lf 734172511369134104)) (node (node (lf 11879686313) (lf 9298113888429124780108) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929465358) (lf 6125012668180596998164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 65978550091828) (lf 1135014319085289502))) (node (node (node (lf 46732801155093) (lf 954875282128011340) (lf 46732801155093) (lf 46732801155093)) (node (lf 8254890043) (lf 801731996492808225) (lf 8254890043) (lf 8254890043)) (node (lf 135804250415315) (lf 7453376403172240179226) (lf 135804250415315) (lf 135804250415315)) (lf 135255903944894)) (node (node (lf 85837127537679366701088780) (lf 6198817661073102192664) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 466977) (lf 882782497342259212) (lf 466977) (lf 466977)) (node (lf 1126020317460381850) (lf 1099005860212703268) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3440987)) (node (node (lf 475182) (lf 8855220868584682405918) (lf 475182) (lf 475182)) (node (lf 15638012101) (lf 137447141048334) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621449384) (lf 7453376426261984362564) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 927831143637172248)) (node (node (lf 102266662445218) (lf 2416189454) (lf 102266662445218) (lf 102266662445218)) (node (lf 5436465229) (lf 1071938082556903444) (lf 5436465229) (lf 5436465229)) (lf 1135041811574325428) (lf 819749701120606252))))) (node (node (node (node (node (lf 1597579) (lf 927836092177694764) (lf 1597579) (lf 1597579)) (node (lf 29140480991253) (lf 97867339808782) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965257) (lf 7231871355800711905300) (lf 7583965257) (lf 7583965257)) (lf 65978684325942)) (node (node (lf 99516339658901) (lf 954876381639639118) (lf 99516339658901) (lf 99516339658901)) (node (lf 67624193450011) (lf 891803994342080550) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804653068499) (lf 9076689881661633511450) (lf 135804653068499) (lf 135804653068499)) (lf 3449251)) (node (node (lf 103914386186389) (lf 8043492068447412797464) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564849) (lf 1071933684510392332) (lf 1564849) (lf 1564849)) (node (lf 6241820749) (lf 1126034055449444388) (lf 6241820749) (lf 6241820749)) (lf 3473761)) (node (node (lf 4094009381) (lf 8043600158137004769310) (lf 4094009381) (lf 4094009381)) (node (lf 50033081294923) (lf 945847186716147726) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943819) (lf 9224281871739832057924) (lf 16040943819) (lf 16040943819)) (lf 1116982327987077144))) (node (node (node (lf 13624369291) (lf 1080959579020197934) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 801729254290505748) (lf 1499191) (lf 1499191)) (node (lf 49483795300435) (lf 9002902902068126203924) (lf 49483795300435) (lf 49483795300435)) (lf 113643749955257345633878072)) (node (node (lf 117659959279768) (lf 1117024659922944112) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094124085) (lf 909834887673495620) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 801731996492808228) (lf 8120901717) (lf 8120901717)) (lf 3440925)) (node (node (lf 122608365592731) (lf 8855148809891132719132) (lf 122608365592731) (lf 122608365592731)) (node (lf 5100863557) (lf 8781451896792614846476) (lf 5100863557) (lf 5100863557)) (node (lf 14967038159) (lf 9224254833649393369126) (lf 14967038159) (lf 14967038159)) (lf 3506553)) (node (node (lf 7449468967) (lf 8043735266125826129950) (lf 7449468967) (lf 7449468967)) (node (lf 5167996997) (lf 945863679390810126) (lf 5167996997) (lf 5167996997)) (node (lf 7449722926) (lf 8560235117180634153034) (lf 7449722926) (lf 7449722926)) (lf 981874339434151964))) (node (node (node (lf 112711552868493) (lf 918834390481076278) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292327) (lf 891797393312587802) (lf 12819292327) (lf 12819292327)) (node (lf 48933972254741) (lf 1107970178647621658) (lf 48933972254741) (lf 48933972254741)) (lf 16980598971)) (node (node (lf 32437673631771) (lf 6420178585559972954128) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 666609712007069708) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278219) (lf 1125997771565187108) (lf 51133398278219) (lf 51133398278219)) (lf 3391797)) (node (node (lf 3489988645) (lf 7896044218846057807900) (lf 3489988645) (lf 3489988645)) (node (lf 47284235075655) (lf 747678904554258446) (lf 47284235075655) (lf 47284235075655)) (node (lf 1712289) (lf 9224317884044176670758) (lf 1712289) (lf 1712289)) (lf 810737552788455440)) (node (node (lf 7583703087) (lf 8043618184630142189620) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 1044950569250865166) (lf 1695823) (lf 1695823)) (lf 132507124957392) (lf 927831144039825438))) (node (node (node (lf 82209907429036952849072140) (lf 1135009371618508858) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 107760797122596) (lf 12416639145) (lf 12416639145)) (node (lf 1098997070629994644) (lf 8560090975604278968346) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16980590780)) (node (node (lf 837756402579759242) (lf 8043618164838932889616) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819292319) (lf 7453151215494289850380) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 945866977925742628) (lf 138003676356819) (lf 138003676356819)) (lf 3375437)) (node (node (lf 11879653543) (lf 6862945487022662680606) (lf 11879653543) (lf 11879653543)) (node (lf 128106595147973) (lf 1125984577425457166) (lf 128106595147973) (lf 128106595147973)) (node (lf 65978214719560) (lf 8560199075189475590194) (lf 65978214719560) (lf 65978214719560)) (lf 774708756306296856)) (node (node (lf 16174686353) (lf 76968028651532) (lf 16174686353) (lf 16174686353)) (node (lf 122609439695047) (lf 8559982885914686996500) (lf 122609439695047) (lf 122609439695047)) (lf 136905641205973) (lf 837761900606865448)))) (node (node (node (node (lf 581671) (lf 1080958479508570156) (lf 581671) (lf 581671)) (node (lf 64324987297813) (lf 111055640731662) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448521) (lf 8781397857995132813332) (lf 14027448521) (lf 14027448521)) (lf 136905775308983)) (node (node (lf 98966516727957) (lf 1135020366734786638) (lf 98966516727957) (lf 98966516727957)) (node (lf 8254873627) (lf 1071947978161569825) (lf 8254873627) (lf 8254873627)) (node (lf 16577650899) (lf 9002956948562189631514) (lf 16577650899) (lf 16577650899)) (lf 3375377)) (node (node (lf 720662262378037388) (lf 6198817663272125448220) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1548449) (lf 7231871351402665394188) (lf 1548449) (lf 1548449)) (node (lf 6241755165) (lf 7748434242956652068902) (lf 6241755165) (lf 6241755165)) (lf 3375473)) (node (node (lf 368653) (lf 7600896314765679738910) (lf 368653) (lf 368653)) (node (lf 6040436811) (lf 1107976775717404686) (lf 6040436811) (lf 6040436811)) (node (lf 8389533741) (lf 8781695121958818873412) (lf 8389533741) (lf 8389533741)) (lf 878288799225069596))) (node (node (node (lf 42333143965709) (lf 837768497676632116) (lf 42333143965709) (lf 42333143965709)) (node (lf 65425170161715) (lf 945837291111456788) (lf 65425170161715) (lf 65425170161715)) (node (lf 120410953392339) (lf 9003056024455457079316) (lf 120410953392339) (lf 120410953392339)) (lf 136905641107641)) (node (node (lf 1261056276323049492) (lf 5829855753602429288464) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 4094074925) (lf 909835981346619425) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 945847186716147748) (lf 14564384981) (lf 14564384981)) (lf 3359007)) (node (node (lf 270365) (lf 6862963500321660567580) (lf 270365) (lf 270365)) (node (lf 125908377215173) (lf 9076680866765797359628) (lf 125908377215173) (lf 125908377215173)) (node (lf 14966972575) (lf 9002902911963730853926) (lf 14966972575) (lf 14966972575)) (lf 3416479)) (node (node (lf 91277957943850287122137102) (lf 9298140884738121613342) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 1107993268392067086) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507191861423) (lf 9224444009022999085138) (lf 132507191861423) (lf 132507191861423)) (lf 1134996726765027356))) (node (node (node (lf 918828891648401546) (lf 981884785264377910) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1515577) (lf 1044923634571608090) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400518164) (lf 7305658335394219212826) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16846119099)) (node (node (lf 31887850700827) (lf 8043492064049366286352) (lf 31887850700827) (lf 31887850700827)) (node (lf 9298010295745849426076) (lf 801717702841450508) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626206978075) (lf 1044942872669356068) (lf 67626206978075) (lf 67626206978075)) (lf 3522875)) (node (node (lf 3154452519) (lf 9297996768450533867548) (lf 3154452519) (lf 3154452519)) (node (lf 117661167575234) (lf 945837291111350286) (lf 117661167575234) (lf 117661167575234)) (node (lf 1876131) (lf 9076870032243798425638) (lf 1876131) (lf 1876131)) (lf 918823943845543952)) (node (node (lf 3288670225) (lf 8043681238323460374586) (lf 3288670225) (lf 3288670225)) (node (lf 52232104534087) (lf 1126015363751493646) (lf 52232104534087) (lf 52232104534087)) (lf 2007157) (lf 963859941058854942))) (node (node (node (lf 14026940557) (lf 954873083104755784) (lf 14026940557) (lf 14026940557)) (node (lf 12416622745) (lf 115459526115364) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907539) (lf 7305793443383040573466) (lf 65427317907539) (lf 65427317907539)) (lf 16846348479)) (node (node (lf 981886983952621706) (lf 6420169582758764707864) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564831) (lf 6125012663782550487052) (lf 1564831) (lf 1564831)) (node (lf 120410684874907) (lf 1126010965704917028) (lf 120410684874907) (lf 120410684874907)) (lf 3375445)) (node (node (lf 15637749927) (lf 7527046288075924013086) (lf 15637749927) (lf 15637749927)) (node (lf 128107668906183) (lf 108856349065230) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899593) (lf 8560235103986494619698) (lf 136904835899593) (lf 136904835899593)) (lf 810737553325326360)) (node (node (lf 31889461510195) (lf 88520081571852) (lf 31889461510195) (lf 31889461510195)) (node (lf 8781650092566125297862) (lf 747678904554389524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104664461493) (lf 954855490918711336)))) (node (node (node (node (lf 13490266265) (lf 819750800632234030) (lf 13490266265) (lf 13490266265)) (node (lf 134702591025301) (lf 134149076582414) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948557) (lf 7305712375291212873748) (lf 16174948557) (lf 16174948557)) (lf 66528440393833)) (node (node (lf 116560313417877) (lf 1135023665269669972) (lf 116560313417877) (lf 116560313417877)) (node (lf 138001260109979) (lf 1098969579348983846) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577650887) (lf 9003056027753991962650) (lf 16577650887) (lf 16577650887)) (lf 3522833)) (node (node (lf 34636696870927) (lf 6715326497336932417564) (lf 34636696870927) (lf 34636696870927)) (node (lf 855787295642878112) (lf 8560036924712169029644) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 6376087583) (lf 9224173768856100552742) (lf 6376087583) (lf 6376087583)) (lf 3482023)) (node (node (lf 11812577420) (lf 8855274911780210950174) (lf 11812577420) (lf 11812577420)) (node (lf 120410416439435) (lf 909824986230177806) (lf 120410416439435) (lf 120410416439435)) (node (lf 8322416684) (lf 8781560015069509140550) (lf 8322416684) (lf 8322416684)) (lf 810737553593761820))) (node (node (node (lf 41784394874893) (lf 954862087988478004) (lf 41784394874893) (lf 41784394874893)) (node (lf 101717107957927) (lf 1098966829697499156) (lf 101717107957927) (lf 101717107957927)) (node (lf 119861130453186) (lf 801725399423025178) (lf 119861130453186) (lf 119861130453186)) (lf 1121530463204868280)) (node (node (lf 1253525) (lf 5829873768000938803216) (lf 1253525) (lf 1253525)) (node (lf 8389107757) (lf 1126008769299300422) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 1107976775717404708) (lf 14564368585) (lf 14564368585)) (lf 3490079)) (node (node (lf 1319069) (lf 6862972507520915324956) (lf 1319069) (lf 1319069)) (node (lf 1026932878649893058) (lf 8781541968785162420236) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 729121) (lf 8560199068592405823526) (lf 729121) (lf 729121)) (lf 3539325)) (node (node (lf 1071961176731410598) (lf 8043618178033072422952) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912724082829) (lf 1044943972181000206) (lf 114912724082829) (lf 114912724082829)) (lf 1080995317913600174) (lf 783715955963707422))) (node (node (node (lf 5301739535) (lf 918836589504331834) (lf 5301739535) (lf 5301739535)) (node (lf 8120639543) (lf 1125988427864424474) (lf 8120639543) (lf 8120639543)) (node (lf 134704470319253) (lf 8781397861293667696666) (lf 134704470319253) (lf 134704470319253)) (lf 68727732084797)) (node (node (lf 102815008792731) (lf 6641602564839673528336) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 1044912086343335948) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195803) (lf 1126007667169984548) (lf 67626341195803) (lf 67626341195803)) (lf 3473729)) (node (node (lf 95668787273890) (lf 9298077833243826683932) (lf 95668787273890) (lf 95668787273890)) (node (lf 57729796874311) (lf 801725399422943246) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 7748515314347014651954) (lf 15638241477) (lf 15638241477)) (lf 1080953530431176720)) (node (node (lf 11879702697) (lf 8855419042361449857082) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534031) (lf 1099009158747635726) (lf 52232104534031) (lf 52232104534031)) (lf 68727329169461) (lf 1080971123556745246))) (node (node (node (lf 1220629) (lf 1117002669690388552) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 130852689133604) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856315822162) (lf 9002893898167406329882) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 137455464202462)) (node (node (lf 51129237069845) (lf 7600761203478323494936) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056831) (lf 9224065668171392303116) (lf 1056831) (lf 1056831)) (node (lf 999919527894007962) (lf 1108000964973576228) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424599)) (node (node (lf 3959808045) (lf 9297933719155262193694) (lf 3959808045) (lf 3959808045)) (node (lf 14027399365) (lf 130849265975310) (lf 14027399365) (lf 14027399365)) (node (lf 132506789159081) (lf 8781695112063214223410) (lf 132506789159081) (lf 132506789159081)) (lf 900809545872900120)) (node (node (lf 102816619602099) (lf 88520618311694) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978771065200838) (lf 909808493555646484) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 1135043461982748852) (lf 1134999476013858856)))) (node (node (node (node (lf 13423149208) (lf 927837191689322542) (lf 13423149208) (lf 13423149208)) (node (lf 9002857885867424759956) (lf 81366276644884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174948497) (lf 9002893894868871446548) (lf 16174948497) (lf 16174948497)) (lf 66528440295481)) (node (node (lf 14429905055) (lf 1135024764781297750) (lf 14429905055) (lf 14429905055)) (node (lf 1126004373065261210) (lf 891810593559330866) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401673) (lf 9224443978236673507354) (lf 5973401673) (lf 5973401673)) (lf 3490073)) (node (node (lf 86441664369572614550798350) (lf 7600770212876601507868) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1728707) (lf 7231925394598193938444) (lf 1728707) (lf 1728707)) (node (lf 14967070935) (lf 8560172046994641551398) (lf 14967070935) (lf 14967070935)) (lf 3408249)) (node (node (lf 1433647) (lf 7600977379558972555294) (lf 1433647) (lf 1433647)) (node (lf 8634058124478159274122) (lf 1098976173398310926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856700463) (lf 9224317901636362715206) (lf 62129856700463) (lf 62129856700463)) (lf 918823944650850332))) (node (node (node (lf 95118293049483) (lf 1116991674574110772) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819292339) (lf 84671052677146) (lf 12819292339) (lf 12819292339)) (node (lf 51132995625029) (lf 945840589646364698) (lf 51132995625029) (lf 51132995625029)) (lf 68177976049722)) (node (node (lf 14564139161) (lf 7600761199080276983824) (lf 14564139161) (lf 14564139161)) (node (lf 12685107357) (lf 1071972167417741345) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 909824986230177828) (lf 14564270233) (lf 14564270233)) (lf 3522857)) (node (node (lf 1466531) (lf 8043591149838238384156) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 9002920912068589207564) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 9224281855247157641254) (lf 1827025) (lf 1827025)) (lf 734173610343907344)) (node (node (lf 1450033) (lf 8043618180232095678508) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 945866977925742606) (lf 936861435992506508) (lf 936861435992506508)) (lf 7584161841) (lf 837759151492251678))) (node (node (node (lf 3154370575) (lf 981886984287633466) (lf 3154370575) (lf 3154370575)) (node (lf 3825541145) (lf 97859890610209) (lf 3825541145) (lf 3825541145)) (node (lf 134704470204565) (lf 7231925402294775332890) (lf 134704470204565) (lf 134704470204565)) (lf 114852675792889672658288700)) (node (node (lf 120409073885339) (lf 7822194185559232315408) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 1125976880843964428) (lf 12819325103) (lf 12819325103)) (node (lf 67626072629275) (lf 1071965570347876388) (lf 67626072629275) (lf 67626072629275)) (lf 3375433)) (node (node (lf 57727112241189) (lf 8043744272225569259548) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593321030) (lf 945840589646282766) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66528037642313) (lf 8781541989675883348018) (lf 66528037642313) (lf 66528037642313)) (lf 878287699444989976)) (node (node (lf 11879686289) (lf 10805583886) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929432590) (lf 6567734525950431543316) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68177573347380) (lf 774711505823563816))) (node (node (node (lf 46732801187861) (lf 981896879892283468) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624059232283) (lf 882796790993436705) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384979) (lf 7748524308352129875994) (lf 14564384979) (lf 14564384979)) (lf 1056893)) (node (node (lf 85837127663781805736280084) (lf 6346391613663047041048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 401441) (lf 891789696731217932) (lf 401441) (lf 401441)) (node (lf 6241869909) (lf 1126027458379579428) (lf 6241869909) (lf 6241869909)) (lf 3539291)) (node (node (lf 1417261) (lf 9297942726354516951070) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 801731996492808206) (lf 15638077641) (lf 15638077641)) (node (lf 1080992018976014504) (lf 7748524331441874059332) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 954852741401444376)) (node (node (lf 102266796662946) (lf 10804822030) (lf 102266796662946) (lf 102266796662946)) (node (lf 5436465225) (lf 1098959680723779604) (lf 5436465225) (lf 5436465225)) (lf 2023543) (lf 837764099630121004))))) (node (node (node (node (node (lf 13020446858) (lf 954857689941966892) (lf 13020446858) (lf 13020446858)) (node (lf 64324987412517) (lf 97865192325134) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 7305658332095684329492) (lf 5436416017) (lf 5436416017)) (lf 7986659382)) (node (node (lf 117108525703317) (lf 981897979403911246) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840795) (lf 909818394999078950) (lf 3959840795) (lf 3959840795)) (node (lf 14967038163) (lf 9224263834251578359834) (lf 14967038163) (lf 14967038163)) (lf 3482023)) (node (node (lf 103914386186381) (lf 8855148807692109463576) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564833) (lf 1098955282677268492) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 7231925408891845099558) (lf 8389369941) (lf 8389369941)) (lf 3490145)) (node (node (lf 3020201997) (lf 9297978755151535980574) (lf 3020201997) (lf 3020201997)) (node (lf 49483258363979) (lf 1044926379994693646) (lf 49483258363979) (lf 49483258363979)) (node (lf 16846250187) (lf 8560235113882099269700) (lf 16846250187) (lf 16846250187)) (lf 1134996726496591896))) (node (node (node (lf 111061010317451) (lf 1116988376039227438) (lf 111061010317451) (lf 111061010317451)) (node (lf 31339772796967) (lf 882786895388745748) (lf 31339772796967) (lf 31339772796967)) (node (lf 5772050515) (lf 9076689878363098628116) (lf 5772050515) (lf 5772050515)) (lf 136905775554793)) (node (node (lf 14362787998) (lf 1135039058432458864) (lf 14362787998) (lf 14362787998)) (node (lf 4094124077) (lf 945863679390810145) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 882796790993436708) (lf 5973385241) (lf 5973385241)) (lf 3473693)) (node (node (lf 999903581619609754) (lf 9150296715071022415900) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5637734469) (lf 9002812825677532119052) (lf 5637734469) (lf 5637734469)) (node (lf 1827031) (lf 7453376409769309945894) (lf 1827031) (lf 1827031)) (lf 3539321)) (node (node (lf 7449600047) (lf 8043744273325080887326) (lf 7449600047) (lf 7449600047)) (node (lf 42336231399437) (lf 1044942872669356046) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 9002956974950468698186) (lf 16175194347) (lf 16175194347)) (lf 981891931620196380))) (node (node (node (lf 112711552966797) (lf 927841589735833654) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577454263) (lf 891801247240732698) (lf 16577454263) (lf 16577454263)) (node (lf 64327135043605) (lf 1125984577425539098) (lf 64327135043605) (lf 64327135043605)) (lf 139105067032763)) (node (node (lf 50029859676187) (lf 6641539514444890226704) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 693631310173945868) (lf 12684992669) (lf 12684992669)) (node (lf 51133398278171) (lf 891820483057057828) (lf 51133398278171) (lf 51133398278171)) (lf 3359031)) (node (node (lf 3490021413) (lf 8043618171436002656284) (lf 3490021413) (lf 3490021413)) (node (lf 118211393167559) (lf 801722100888010766) (lf 118211393167559) (lf 118211393167559)) (node (lf 122060287901856) (lf 8781695105466144456742) (lf 122060287901856) (lf 122060287901856)) (lf 819744752043212816)) (node (node (lf 3288703017) (lf 9150422829054728552500) (lf 3288703017) (lf 3288703017)) (node (lf 44535523139655) (lf 1071972167417741326) (lf 44535523139655) (lf 44535523139655)) (lf 132507124760752) (lf 927848736225869854))) (node (node (node (lf 10035389090458612408334) (lf 918844286085726280) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416639129) (lf 108856349065249) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 9002812833374113513498) (lf 1761367) (lf 1761367)) (lf 16980541628)) (node (node (lf 981871590655615114) (lf 7600977371862391160848) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564855) (lf 7748299120674179547148) (lf 1564855) (lf 1564855)) (node (lf 122610245066907) (lf 1044946171204288548) (lf 122610245066907) (lf 122610245066907)) (lf 3359055)) (node (node (lf 128104984289447) (lf 8043537107742221467678) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512069) (lf 91262015537166) (lf 13490512069) (lf 13490512069)) (node (lf 65978214719528) (lf 8781560004074392862770) (lf 65978214719528) (lf 65978214719528)) (lf 878296495538143256)) (node (node (lf 8855234388183685070992) (lf 88520081391628) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131405532717255) (lf 9002704743684521541652) (lf 131405532717255) (lf 131405532717255)) (lf 136905641205941) (lf 900812295390167080)))) (node (node (node (node (lf 11342651537) (lf 1116987276527599660) (lf 11342651537) (lf 11342651537)) (node (lf 93091568025198314593337364) (lf 111061479538702) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948559) (lf 9002758786880050085908) (lf 16174948559) (lf 16174948559)) (lf 16577650871)) (node (node (lf 116558702772373) (lf 981901277938794580) (lf 116558702772373) (lf 116558702772373)) (node (lf 94905178124558541550665754) (lf 1071947981584711718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804653068487) (lf 9076743924857162055706) (lf 135804653068487) (lf 135804653068487)) (lf 3440913)) (node (node (lf 846764701413228692) (lf 6346391615862070296604) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1515697) (lf 7305658327697637818380) (lf 1515697) (lf 1515697)) (node (lf 8389369885) (lf 8560090982201348735014) (lf 8389369885) (lf 8389369885)) (lf 3408241)) (node (node (lf 3020201997) (lf 7822257243650597011486) (lf 3020201997) (lf 3020201997)) (node (lf 120410416455883) (lf 1125991174495322126) (lf 120410416455883) (lf 120410416455883)) (node (lf 7583932461) (lf 9224444001326417690692) (lf 7583932461) (lf 7583932461)) (lf 756694358065217564))) (node (node (node (lf 42334217707533) (lf 900818892459933748) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258023) (lf 945844442366623764) (lf 65424633258023) (lf 65424633258023)) (node (lf 981902380739748034) (lf 9003083046053221351444) (lf 981902380739748034) (lf 981902380739748034)) (lf 1121531563521933528)) (node (node (lf 10330573028833030774804) (lf 6346364587667236257808) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094074909) (lf 909835985037639750) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 1044926379994693668) (lf 14564384969) (lf 14564384969)) (lf 3408159)) (node (node (lf 270361) (lf 8043555121041219354652) (lf 270361) (lf 270361)) (node (lf 125908377247941) (lf 9224254819355742208012) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826975) (lf 9076689888258703278118) (lf 1826975) (lf 1826975)) (lf 3441021)) (node (node (lf 131403519221927) (lf 9298239963929923944478) (lf 131403519221927) (lf 131403519221927)) (node (lf 5167947789) (lf 1126007667169984526) (lf 5167947789) (lf 5167947789)) (node (lf 16040943823) (lf 9076897078030818508882) (lf 16040943823) (lf 16040943823)) (lf 756694358199435294))) (node (node (node (lf 918828892453707914) (lf 1080963977066709046) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825655861) (lf 1071945232335880218) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 7453232287984164061210) (lf 119311307530437) (lf 119311307530437)) (lf 1135045110511911098)) (node (node (lf 49481915793435) (lf 8855148803294062952464) (lf 49481915793435) (lf 49481915793435)) (node (lf 4228341815) (lf 882782497342078988) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905995) (lf 1071964470836232228) (lf 52232909905995) (lf 52232909905995)) (lf 3375425)) (node (node (lf 3691372583) (lf 8043681221830785957916) (lf 3691372583) (lf 3691372583)) (node (lf 117661570228418) (lf 1098959680723648526) (lf 117661570228418) (lf 117661570228418)) (node (lf 1925283) (lf 9224443984833743274022) (lf 1925283) (lf 1925283)) (lf 927831143100301328)) (node (node (lf 7583703081) (lf 8043699252721969889338) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556295) (lf 1071984262045827086) (lf 61028197556295) (lf 61028197556295)) (lf 68727597867093) (lf 981874339568369694))) (node (node (node (lf 114910844559501) (lf 963880282359513160) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711622837) (lf 127550328438817) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003847) (lf 7453367395972985421850) (lf 65426781003847) (lf 65426781003847)) (lf 16846282975)) (node (node (lf 1286173) (lf 6862891440528599253016) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 6567734521552385032204) (lf 516157) (lf 516157)) (node (lf 138003407855771) (lf 1044950569250865188) (lf 138003407855771) (lf 138003407855771)) (lf 3391829)) (node (node (lf 15637815465) (lf 8043555122140730982430) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 111055640756238) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899561) (lf 9002956961756329164850) (lf 136904835899561) (lf 136904835899561)) (lf 819744752580083736)) (node (node (lf 3624304691) (lf 747686058225090572) (lf 3624304691) (lf 3624304691)) (node (lf 999913480378728646) (lf 801722100888141844) (lf 999913480378728646) (lf 999913480378728646)) (lf 139104664330421) (lf 963862690173468712)))) (node (node (node (node (lf 11275534480) (lf 837765199141748782) (lf 11275534480) (lf 11275534480)) (node (lf 134702859460757) (lf 135250735710222) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432081) (lf 7453286327881157722132) (lf 14027432081) (lf 14027432081)) (lf 66528440393817)) (node (node (lf 12282224793) (lf 981902377450422358) (lf 12282224793) (lf 12282224793)) (node (lf 855787295844221082) (lf 1107976778603741222) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076798002144061571270) (lf 9076843004048964386842) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408153)) (node (node (lf 52228882915343) (lf 6862900449926877265948) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 8781397853597086302220) (lf 1614019) (lf 1614019)) (node (lf 6376054863) (lf 7305793449980110340134) (lf 6376054863) (lf 6376054863)) (lf 3506545)) (node (node (lf 103365905588364) (lf 9150422816960100646942) (lf 103365905588364) (lf 103365905588364)) (node (lf 8634058124478226456770) (lf 945853783786012686) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7516815404) (lf 9002920943954426413126) (lf 7516815404) (lf 7516815404)) (lf 837759151358033948))) (node (node (node (lf 86321394720907) (lf 963869287243235380) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416639155) (lf 1107974028952256532) (lf 12416639155) (lf 12416639155)) (node (lf 1744981) (lf 882790193923653658) (lf 1744981) (lf 1744981)) (lf 2056315)) (node (node (lf 12416393365) (lf 6346382602065745772560) (lf 12416393365) (lf 12416393365)) (node (lf 8389107741) (lf 945866983227408458) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 1125991174495322148) (lf 16711885013) (lf 16711885013)) (lf 3522847)) (node (node (lf 1319065) (lf 7527055294175667142684) (lf 1319065) (lf 1319065)) (node (lf 1026937276696404162) (lf 9076689873965052117004) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 663585) (lf 8781559997477323096102) (lf 663585) (lf 663585)) (lf 3383707)) (node (node (lf 130853696299174) (lf 7527055302971760164908) (lf 130853696299174) (lf 130853696299174)) (node (lf 112713566560397) (lf 1071965570347876366) (lf 112713566560397) (lf 112713566560397)) (lf 1974385) (lf 878297595452440606))) (node (node (node (lf 25840603766799) (lf 927843788759089210) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639465) (lf 91262015537185) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771141) (lf 9002758790178584969242) (lf 134704738771141) (lf 134704738771141)) (lf 8389615709)) (node (node (lf 120407194837147) (lf 6862963493724590800912) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 1071933684510212108) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 909835981346619428) (lf 67626072694859) (lf 67626072694859)) (lf 3506497)) (node (node (lf 100066833784994) (lf 8043708243428550230044) (lf 100066833784994) (lf 100066833784994)) (node (lf 57730333745223) (lf 882790193923571726) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 7453376416366379712562) (lf 16443547845) (lf 16443547845)) (lf 1116982327450206224)) (node (node (lf 11879702673) (lf 9150566947541339553850) (lf 11879702673) (lf 11879702673)) (node (lf 61028197556239) (lf 1126030756914511886) (lf 61028197556239) (lf 61028197556239)) (lf 68177774944340) (lf 1116982328389730334))) (node (node (node (lf 29139004497941) (lf 1135017068199903304) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 130850541649956) (lf 1531963) (lf 1531963)) (node (lf 12618104422856315822150) (lf 9076680874462378754074) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 137455464071358)) (node (node (lf 33537051025421) (lf 7895909108658213191704) (lf 33537051025421) (lf 33537051025421)) (node (lf 499761) (lf 747674506507878412) (lf 499761) (lf 499761)) (node (lf 1126021967331868826) (lf 1126015363751493668) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3359067)) (node (node (lf 376876) (lf 6862972508620426952734) (lf 376876) (lf 376876)) (node (lf 128107668906181) (lf 134148203511822) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835670185) (lf 9003056040948131495986) (lf 136904835670185) (lf 136904835670185)) (lf 918823944382414872)) (node (node (lf 837769598330101922) (lf 88521021014030) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 1071978770998051014) (lf 945837291111481364) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1135043461982617780) (lf 783720904101576748)))) (node (node (node (node (lf 109962438312080) (lf 954858789453594670) (lf 109962438312080) (lf 109962438312080)) (node (lf 1098979476296319124) (lf 88520618442772) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8855378520966094717072) (lf 7453376399873705295892) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 113643749955258445950943320)) (node (node (lf 12215107736) (lf 1080983768276009050) (lf 12215107736) (lf 12215107736)) (node (lf 1126003273486450842) (lf 909824992068845618) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8120901719) (lf 9076897047244492931098) (lf 8120901719) (lf 8120901719)) (lf 3522841)) (node (node (lf 10551960982613844549646) (lf 7822131141761518780444) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1613893) (lf 7305712370893166362636) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 8781532975879558823974) (lf 14967070927) (lf 14967070927)) (lf 3424633)) (node (node (lf 3288719375) (lf 8043699237328807100446) (lf 3288719375) (lf 3288719375)) (node (lf 1679437) (lf 1125997771565187086) (lf 1679437) (lf 1679437)) (node (lf 7517102158) (lf 8781695123058330501190) (lf 7517102158) (lf 7517102158)) (lf 927831143905607708))) (node (node (node (lf 112710479093899) (lf 1135006073083625524) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282388647) (lf 747682203089248282) (lf 12282388647) (lf 12282388647)) (node (lf 64327135158341) (lf 1044919782924910618) (lf 64327135158341) (lf 64327135158341)) (lf 8255127610)) (node (node (lf 12416393365) (lf 8043483056850111528976) (lf 12416393365) (lf 12416393365)) (node (lf 16980091067) (lf 1098993765584617505) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 945853783786012708) (lf 16711884953) (lf 16711884953)) (lf 3359023)) (node (node (lf 29140078370853) (lf 6863008536317934354460) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302198343) (lf 9076707888363561631756) (lf 5302198343) (lf 5302198343)) (node (lf 1826977) (lf 8560235097389424853030) (lf 1826977) (lf 1826977)) (lf 878288798419763216)) (node (node (lf 3288719405) (lf 9298113870836938735660) (lf 3288719405) (lf 3288719405)) (node (lf 114362968260748) (lf 1044946171204288526) (lf 114362968260748) (lf 114362968260748)) (lf 111225898279995991730552880) (lf 878304192522305566))) (node (node (node (lf 5301854223) (lf 981891933633462330) (lf 5301854223) (lf 5301854223)) (node (lf 8120639529) (lf 97865192325156) (lf 8120639529) (lf 8120639529)) (node (lf 1098997070630109380) (lf 7305712378589747757082) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 139105067245757)) (node (node (lf 102815008776331) (lf 8043555114444149587984) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325087) (lf 666609713080860684) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961242) (lf 1098987168514752548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424585)) (node (node (lf 57727649128485) (lf 8855419025868775440412) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101532535098593321028) (lf 1044919782924828686) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66528037642281) (lf 9002902918560800620594) (lf 66528037642281) (lf 66528037642281)) (lf 734173610880778264)) (node (node (lf 16174686381) (lf 88520619204628) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300615) (lf 7231817312605183361044) (lf 114912858300615) (lf 114912858300615)) (lf 139104933028069) (lf 783718705078321192))) (node (node (node (lf 28589181566997) (lf 1080976071694614604) (lf 28589181566997) (lf 28589181566997)) (node (lf 4228341811) (lf 882796797234806822) (lf 4228341811) (lf 4228341811)) (node (lf 14564384967) (lf 8560181047596826542106) (lf 14564384967) (lf 14564384967)) (lf 1056889)) (node (node (lf 85837127663781805736280076) (lf 6420178589958019465240) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788214909369626001440) (lf 909804095509135372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 1099009158747635748) (lf 6241869901) (lf 6241869901)) (lf 3375457)) (node (node (lf 3288703013) (lf 6862999530218191224862) (lf 3288703013) (lf 3288703013)) (node (lf 15638143177) (lf 882796790993436686) (lf 15638143177) (lf 15638143177)) (node (lf 1117020815994978472) (lf 8560181070686570725444) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 963859940656201752)) (node (node (lf 1482805) (lf 8657338382) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 1107966880112738324) (lf 7583965263) (lf 7583965263)) (lf 66528440148023) (lf 900814494413422636))))) (node (node (node (node (node (lf 319503) (lf 963864889196724268) (lf 319503) (lf 319503)) (node (lf 64324987412501) (lf 107762944606222) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965201) (lf 7453232284685629177876) (lf 7583965201) (lf 7583965201)) (lf 16712130775)) (node (node (lf 117110136316053) (lf 1080977171206242382) (lf 117110136316053) (lf 117110136316053)) (node (lf 8254873651) (lf 945847186716147745) (lf 8254873651) (lf 8254873651)) (node (lf 135804116164807) (lf 8781559990880253329434) (lf 135804116164807) (lf 135804116164807)) (lf 3514795)) (node (node (lf 103914386137229) (lf 9297870665461944008728) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548473) (lf 1125976880844144652) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 7305712385186817523750) (lf 6241820701) (lf 6241820701)) (lf 3514795)) (node (node (lf 368677) (lf 7379535385880762466334) (lf 368677) (lf 368677)) (node (lf 5235114059) (lf 1071947978161569806) (lf 5235114059) (lf 5235114059)) (node (lf 137454927306954) (lf 9076743947946906239044) (lf 137454927306954) (lf 137454927306954)) (lf 1135014318682636312))) (node (node (node (lf 1155085) (lf 1135002774548742190) (lf 1155085) (lf 1155085)) (node (lf 65424767508531) (lf 891801246838079508) (lf 65424767508531) (lf 65424767508531)) (node (lf 6040485971) (lf 9224263830953043476500) (lf 6040485971) (lf 6040485971)) (lf 136905775554777)) (node (node (lf 1253401) (lf 1135043456478969976) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 1098986069003108385) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 891803990382395428) (lf 5973286937) (lf 5973286937)) (lf 3490077)) (node (node (lf 1318945) (lf 9297870667660967264284) (lf 1318945) (lf 1318945)) (node (lf 5637767237) (lf 9224173754562449391628) (lf 5637767237) (lf 5637767237)) (node (lf 14967038111) (lf 7748524314949199642662) (lf 14967038111) (lf 14967038111)) (lf 3375485)) (node (node (lf 7449468943) (lf 8855419026968287068190) (lf 7449468943) (lf 7449468943)) (node (lf 6241755211) (lf 1071964470836232206) (lf 6241755211) (lf 6241755211)) (node (lf 16175194319) (lf 8781695125257353756746) (lf 16175194319) (lf 16175194319)) (lf 1080953531236483100))) (node (node (node (lf 774704907479523466) (lf 954863187500105782) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16577388711) (lf 891797397272313882) (lf 16577388711) (lf 16577388711)) (node (lf 102762089264516544363790356) (lf 6567788572444494970906) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16846250203)) (node (node (lf 50031738724379) (lf 6862900443329807499280) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 76968229978124) (lf 16980091053) (lf 16980091053)) (node (lf 67626206978123) (lf 909834881834975268) (lf 67626206978123) (lf 67626206978123)) (lf 3359035)) (node (node (lf 1368103) (lf 8855274910680699322396) (lf 1368103) (lf 1368103)) (node (lf 963883583378350274) (lf 882786895388639246) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1925349) (lf 9076843010646034153510) (lf 1925349) (lf 1925349)) (lf 837759150552727568)) (node (node (lf 3288702993) (lf 9298113875234985246772) (lf 3288702993) (lf 3288702993)) (node (lf 61028331806795) (lf 1098993765584617486) (lf 61028331806795) (lf 61028331806795)) (lf 1085498367650955440) (lf 954852741804097566))) (node (node (node (lf 10035389090458612408332) (lf 918844288233209928) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16711622839) (lf 108862456250404) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254355) (lf 9076599809669085937690) (lf 65426915254355) (lf 65426915254355)) (lf 16846348527)) (node (node (lf 981886983952629915) (lf 5829873772398985314328) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819226783) (lf 9002677717688710758412) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356811) (lf 1098989367538040868) (lf 138003676356811) (lf 138003676356811)) (lf 3457359)) (node (node (lf 12416524455) (lf 6862963501421172195358) (lf 12416524455) (lf 12416524455)) (node (lf 128107132035271) (lf 97859890610190) (lf 128107132035271) (lf 128107132035271)) (node (lf 61579698176040) (lf 9002920932959310135346) (lf 61579698176040) (lf 61579698176040)) (lf 783715955561054232)) (node (node (lf 1466419) (lf 725164211797442572) (lf 1466419) (lf 1466419)) (node (lf 131406606491851) (lf 9076491719979493965844) (lf 131406606491851) (lf 131406606491851)) (lf 136905641074869) (lf 918826693899681832)))) (node (node (node (node (lf 13490135185) (lf 1135001675037114412) (lf 13490135185) (lf 13490135185)) (node (lf 93091568025198314593222676) (lf 115459526115342) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448465) (lf 9224119715764967358484) (lf 14027448465) (lf 14027448465)) (lf 136356019486902)) (node (node (lf 954862087519273109) (lf 1080980469741125716) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 138001394393243) (lf 1071947979437228070) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967038151) (lf 9224317877447106904090) (lf 14967038151) (lf 14967038151)) (lf 3457297)) (node (node (lf 846764701413228684) (lf 6420178592157042720796) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515681) (lf 7453232280287582666764) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 8781451911086266007590) (lf 6376087639) (lf 6376087639)) (lf 3441009)) (node (node (lf 103365905588364) (lf 7896044219945569435678) (lf 103365905588364) (lf 103365905588364)) (node (lf 113813212455051) (lf 882803388063301646) (lf 113813212455051) (lf 113813212455051)) (node (lf 8389238829) (lf 7748542346939895201862) (lf 8389238829) (lf 8389238829)) (lf 774708756574732316))) (node (node (node (lf 42334217805837) (lf 918833290969448500) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161703) (lf 1071945231933227028) (lf 65425170161703) (lf 65425170161703)) (node (lf 117661972979906) (lf 9224443974938138624020) (lf 117661972979906) (lf 117661972979906)) (lf 1121531563521802424)) (node (node (lf 1261056277933719577) (lf 6420151563962208682000) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8389107765) (lf 945864784204152902) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 1071947978161569828) (lf 16711885015) (lf 16711885015)) (lf 3440927)) (node (node (lf 270353) (lf 9297933718055750565916) (lf 270353) (lf 270353)) (node (lf 8412670172896167502018) (lf 7453376395475658784780) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 761945) (lf 9224263840848648126502) (lf 761945) (lf 761945)) (lf 3473789)) (node (node (lf 131404458746023) (lf 9298275992726942973982) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344237589254090412032012) (lf 909835981346619406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943791) (lf 9003083092232709718120) (lf 16040943791) (lf 16040943791)) (lf 774708756708950046))) (node (node (node (lf 918828892453732493) (lf 1116992774085738550) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655849) (lf 1098966830100152346) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 7748380193164053757978) (lf 134704470319301) (lf 134704470319301)) (lf 2072701)) (node (node (lf 49481915809819) (lf 9297870661063897497616) (lf 49481915809819) (lf 49481915809819)) (node (lf 4228341807) (lf 891789696731037708) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905947) (lf 1098986069003108388) (lf 52232909905947) (lf 52232909905947)) (lf 3408193)) (node (node (lf 29689901285415) (lf 7822338307344378200092) (lf 29689901285415) (lf 29689901285415)) (node (lf 1646665) (lf 84664811470862) (lf 1646665) (lf 1646665)) (node (lf 128658162860194) (lf 7305793456577180106802) (lf 128658162860194) (lf 128658162860194)) (lf 963859940119330832)) (node (node (lf 7583703057) (lf 8043708259921224646714) (lf 7583703057) (lf 7583703057)) (node (lf 43435743043599) (lf 1099005860212703246) (lf 43435743043599) (lf 43435743043599)) (lf 68727597867061) (lf 981891931754414110))) (node (node (node (lf 14027202705) (lf 981894680869027912) (lf 14027202705) (lf 14027202705)) (node (lf 12416524441) (lf 127552006717476) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907527) (lf 7748515301152875118618) (lf 65427317907527) (lf 65427317907527)) (lf 16846282943)) (node (node (lf 15944730714125) (lf 7379400274593406222360) (lf 15944730714125) (lf 15944730714125)) (node (lf 516153) (lf 7305604284502109274124) (lf 516153) (lf 516153)) (node (lf 138003407790235) (lf 1071972167417741348) (lf 138003407790235) (lf 138003407790235)) (lf 3424597)) (node (node (lf 15637881001) (lf 8855211861385427648542) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 115454224138254) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 9076743938051301589042) (lf 136905372803273) (lf 136905372803273)) (lf 837759151089598488)) (node (node (lf 3892740147) (lf 801729253753634828) (lf 3892740147) (lf 3892740147)) (node (lf 1071971074416656582) (lf 882786895388770324) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 134705544077493) (lf 1080956280485314600)))) (node (node (node (node (lf 13423018128) (lf 900815593925050414) (lf 13423018128) (lf 13423018128)) (node (lf 846777897163571348) (lf 137449758998542) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16174948553) (lf 7748434233061047418900) (lf 16174948553) (lf 16174948553)) (lf 66528440393785)) (node (node (lf 14429708441) (lf 1080981569252753494) (lf 14429708441) (lf 14429708441)) (node (lf 1126004373065261234) (lf 1125991177113255974) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1777753) (lf 9224416956638909235226) (lf 1777753) (lf 1777753)) (lf 3424537)) (node (node (lf 52231030431771) (lf 7379409283991684235292) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630403) (lf 9002758782482003574796) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 7453367402570055188518) (lf 6376054815) (lf 6376054815)) (lf 3539313)) (node (node (lf 12617883788) (lf 9297996769550045495326) (lf 12617883788) (lf 12617883788)) (node (lf 8634004080183119200394) (lf 1044932977064558606) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8322121772) (lf 9224281872839343685702) (lf 8322121772) (lf 8322121772)) (lf 878304192388087836))) (node (node (node (lf 95117487743115) (lf 981883685752750132) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416639143) (lf 84664811528218) (lf 12416639143) (lf 12416639143)) (node (lf 48933972369477) (lf 891797393312612378) (lf 48933972369477) (lf 48933972369477)) (lf 68727731871803)) (node (node (lf 1515673) (lf 6420169578360718196752) (lf 1515673) (lf 1515673)) (node (lf 12685107381) (lf 1044946175029739594) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 882803388063301668) (lf 14564368537) (lf 14564368537)) (lf 3424553)) (node (node (lf 1319057) (lf 7600842270470639566876) (lf 1319057) (lf 1319057)) (node (lf 1026937276964839618) (lf 9224263826554996965388) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 106390194915959185433296928) (lf 9002920926362240368678) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 734170311808974864)) (node (node (lf 130854635831471) (lf 8855220876281263800364) (lf 130854635831471) (lf 130854635831471)) (node (lf 114912724033677) (lf 1098987168514752526) (lf 114912724033677) (lf 114912724033677)) (lf 7584211049) (lf 810737553727979550))) (node (node (node (lf 43432789811215) (lf 954865386523361338) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 91270269943844) (lf 3825639449) (lf 3825639449)) (node (lf 119311307415701) (lf 9076545766473557393434) (lf 119311307415701) (lf 119311307415701)) (lf 8389566557)) (node (node (lf 102814874558603) (lf 7527046280379342618640) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228243487) (lf 1098955282677088268) (lf 4228243487) (lf 4228243487)) (node (lf 50033349713947) (lf 945864778902454308) (lf 50033349713947) (lf 50033349713947)) (lf 3522881)) (node (node (lf 100067236438178) (lf 8043735265026314502172) (lf 100067236438178) (lf 100067236438178)) (node (lf 57729796874309) (lf 891797393312530446) (lf 57729796874309) (lf 57729796874309)) (node (lf 134155989721284) (lf 7748524321546269409330) (lf 134155989721284) (lf 134155989721284)) (lf 1134996725959720976)) (node (node (lf 16174686383) (lf 9298140900131284402234) (lf 16174686383) (lf 16174686383)) (node (lf 61028197523471) (lf 693635708891643924) (lf 61028197523471) (lf 61028197523471)) (lf 68177774944308) (lf 1134996726899245086))) (node (node (node (lf 46731190542357) (lf 927853684363739212) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124083) (lf 134151224066084) (lf 4094124083) (lf 4094124083)) (node (lf 119311441748167) (lf 9224254827052323602458) (lf 119311441748167) (lf 119311441748167)) (lf 137454927200446)) (node (node (lf 85835946946058649289785356) (lf 8043483061248158040088) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 499745) (lf 801717702841630732) (lf 499745) (lf 499745)) (node (lf 1126021967331803290) (lf 1071984262045827108) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3391835)) (node (node (lf 475180) (lf 8043564129339985739806) (lf 475180) (lf 475180)) (node (lf 14564270277) (lf 135247849357326) (lf 14564270277) (lf 14564270277)) (node (lf 1117024664621449416) (lf 9003083062545895768114) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 918841536568459288)) (node (node (lf 100067639189666) (lf 84671052595214) (lf 100067639189666) (lf 100067639189666)) (node (lf 1712209) (lf 1044916484390027284) (lf 1712209) (lf 1712209)) (lf 1117027413064843444) (lf 810742501865848876)))) (node (node (node (node (lf 10403029131) (lf 963865988708352046) (lf 10403029131) (lf 10403029131)) (node (lf 1098981675319574676) (lf 747678904554364948) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728595) (lf 8560181044298291658772) (lf 1728595) (lf 1728595)) (lf 113643749955258445950812216)) (node (node (lf 14362591384) (lf 1117012565295038554) (lf 14362591384) (lf 14362591384)) (node (lf 1126004372998078618) (lf 945853789087875122) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973401625) (lf 9224470999834437779482) (lf 5973401625) (lf 5973401625)) (lf 3375389)) (node (node (lf 12819095707) (lf 7895918118056491204636) (lf 12819095707) (lf 12819095707)) (node (lf 46734412161093) (lf 7453286323483111211020) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827035) (lf 9002893904764476096550) (lf 1827035) (lf 1827035)) (lf 3449251)) (node (node (lf 7449485359) (lf 8043708244528061857822) (lf 7449485359) (lf 7449485359)) (node (lf 5436448843) (lf 891820483057057806) (lf 5436448843) (lf 5436448843)) (node (lf 7517102126) (lf 9003083073541012045894) (lf 7517102126) (lf 7517102126)) (lf 954852741669879836))) (node (node (node (lf 95118293082253) (lf 837769597188259894) (lf 95118293082253) (lf 95118293082253)) (node (lf 135801968418983) (lf 747686059164614682) (lf 135801968418983) (lf 135801968418983)) (node (lf 46734814781461) (lf 1071941381091786778) (lf 46734814781461) (lf 46734814781461)) (lf 16980599019)) (node (node (lf 14563877013) (lf 6198817656675055681552) (lf 14563877013) (lf 14563877013)) (node (lf 12685058221) (lf 1098993768604794962) (lf 12685058221) (lf 12685058221)) (node (lf 9150562459341049888920) (lf 1044932977064558628) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3522863)) (node (node (lf 28590255439909) (lf 7600896313666168111132) (lf 28590255439909) (lf 28590255439909)) (node (lf 5839069255) (lf 9224443970540092112908) (lf 5839069255) (lf 5839069255)) (node (lf 1777873) (lf 8781596026274342125606) (lf 1777873) (lf 1777873)) (lf 774708755769425936)) (node (node (lf 3288719401) (lf 8043618181331607306286) (lf 3288719401) (lf 3288719401)) (node (lf 112713499443340) (lf 1071967769371164686) (lf 112713499443340) (lf 112713499443340)) (lf 132507192074449) (lf 900809546275553310))) (node (node (node (lf 5301985295) (lf 1080966176089964602) (lf 5301985295) (lf 5301985295)) (node (lf 8120639513) (lf 107756703219745) (lf 8120639513) (lf 8120639513)) (node (lf 972894631594852500) (lf 7453286331179692605466) (lf 972894631594852500) (lf 972894631594852500)) (lf 16980590836)) (node (node (lf 120407194820747) (lf 9297933711458680799248) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564859) (lf 6567707499954620760076) (lf 1564859) (lf 1564859)) (node (lf 104576584825608357357895706) (lf 1107994367903711268) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457353)) (node (node (lf 10920940896786848227366) (lf 9150566931048665137180) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 114912455614661) (lf 1071941381091704846) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 9224263847445717893170) (lf 62129453998121) (lf 62129453998121)) (lf 878288798956634136)) (node (node (lf 11879653521) (lf 88521021857818) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967755) (lf 7305604288900155785236) (lf 131405666967755) (lf 131405666967755)) (lf 139104933028053) (lf 810740302842593320))) (node (node (node (lf 46182978224149) (lf 1117004868713644108) (lf 46182978224149) (lf 46182978224149)) (node (lf 4228341787) (lf 891803990382395425) (lf 4228341787) (lf 4228341787)) (node (lf 16577667287) (lf 8781541976481743814682) (lf 16577667287) (lf 16577667287)) (lf 1056881)) (node (node (lf 85837127663781805736230924) (lf 6641539518842936737816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564861) (lf 945832893064970252) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 1126030756914511908) (lf 8389369947) (lf 8389369947)) (lf 3408225)) (node (node (lf 3288702989) (lf 8043591150937750011934) (lf 3288702989) (lf 3288702989)) (node (lf 8560262142083443769540) (lf 891803990382395406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117024664621220008) (lf 8781541999571487998020) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 981874339165716504)) (node (node (lf 31339638579237) (lf 91270269943822) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465169) (lf 1125981278890655764) (lf 5436465169) (lf 5436465169)) (lf 8054038614) (lf 918828892922937388))))))
set_option maxRecDepth 524288 in
private def p28078 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x130453f82fd0c9a1b5c32786d90b2e1c241cf8e20869b16044ff8b7f062e0d2c326834d0c9e382c2cb83a316f91b361c5805f08951af652c8cad195629546518caf0d7a05e40ba827504ee09f41428181031630c457a801f0d8e109421484fb09821334302822705fa1b5c0748b650db204043848beb08723b0c29b46c794ae1b1a35eccaf14aa2964372822b044e374c0c0818905fa1b3436b87350db21af438481ab1ac6109421484fb099a17fc73f8ec387920e7c1c34dd3844e08ac52a8a5902ee09dc5b2819d05fa1b5c36c87090e66358c212842909f613342ff86131cfe196c1cf85969ac7295452c846508d611b423385fd194e0c5c70f834b07860d3c1c58dd3098614da372ca570c0a1b1e232846d194e0c5c70f834b07860fa41c383a31c1632920a7c6c7029e358c75a8cba829f08b4372814f0dd7001c5b646e58dd606845b646c78dca1b1c6b58eb519791b1e76186c714bb061c0ba46c7997e296c52e817502f206040c486db045e08a417e86cd0dae1cd436c86c70e120a3426b8429084e0e2423584670a060e7c29b46db8db605d2761c6eb1d853b160a481408dd7061c3754ec383422d9a760c6cd05f9053e0a78175027a07b275dc2fd0db21b5a372cde51d761b9475fc00716dd27e60d08b6e8dcb08b46f28ebf0db7002c00386db1d82181236dc429084e0e241c5846b08ce0e7c1d383a30b1a0f6c37386e50e261cd438186db06b2158c4fc8e7e9d7f08b46f2817503422dcc0ba81a10b023afc302846d1d8311942108b6b062e0d2c1a78365064a2da275fc1a108520e241c5846b08da119c1fc83a307860f6c37287350db6066c0a583590ace3af62da85b29d77379475cc00716e13ade0d08b709bcb061c0ba86eb82960502225c38908520e2c22583f908d611b41ed8de50dd5112e1c48429084e0e9c1d1846708953ad60ad818702810fd626a838a87df068c5c241b987ea14ec1f741b5836a0c0c0dc470b8e163ace39a86bc9d63135c1c54eaf840a04fa756c6130c053aae0c381769d53080c0a24ea7898210a2752c6510c753a8e26d838a9d4306140bb4e9f833605e274ec22303e13a6e13a81789d330a2c0bc4e97834205d2472c3510645238647088e500c2232274ac05700b225da749c4db071102c6095807704b602c2748c5e90a9d3a3e28f86789d1b149424a40bd817a024211dc13b047607ec16e809c9d170b243314e89882215122dec67f0b793a1e20c8070822304cc0884e378aa638da742c4ad0a46102c2a24e838ade15c400c4e8182520fe40308e4d8a6e393408e4e7f8cfa128c29b4e7d89420c7c1ac40ad893e02b273dc2050416304a73cc31b08a610c2347c5370d1e02b273bc3b500420122724c0770a0e392273ac7150d231c1c3484e73839e101c03143af89fa0eba738c5510a9d39be244809e9cdb04ec0024e65862e3992735c12d04be12a40568e510c4539a639886a78e0e1a9a733c5550a9d39961b283329cc70c5c2a74db986520f0235ac3171b711a2634486b49cc30a2c0bb4e5f86ca005a340c4a30256097c03b86809c570ad4286865b1c56187a724c12d1c911b4617e80af0da21a5e38f86969cbb1b4417e4e5b8aa615da72cc32908c5395e09680b100ce395634b871f0d191b1639a86c49c0b381407e4e5384be187c0588e518e461a6e383869a9c9f14dc03186850e05393635586fc8d1f1a5c38f87008d0b1a143474e4b8e161aae39a86aa9c9302c435080fe9c8f088c3024e4588ca1092721c139042208f40fb4e418166028271fc33f064938f618a8e309c7713542144e39811217c2718c45b1c6138de1bc83328d271a2434946a18d421cac34a47118d0a1c4271ac7210dbf1c4c36f4e3380e6118a35dc6890d7538c62aa83369c5f00840024e2d825a02c2715c71b0e531cac39446ed88921bb438d469d8d121a72340c0fb0d421a0434a80b09c5302cc04e4e2782760a4c0fd4e258912387a711c20b028924be294854481bb0b7406e8124925724ac15482a5125d24ae49582b31295388633e849d0a1e14da70fc3170699035e06b80049c3b154c19b4e1b803e012a382c5370e0a112a70cc1330576385e16c83129b6b0c341808db49c2b007c0024e1389661182708c4170b911b3e36782fc9c1f0fa42a24e0d8b6e1682705c40b1c16151219ac3150669382e1b083ec9c130c5c0024e07803e011a38ec6890e111a0e341871c9c0b14dc350872b0dfd111e27d850f0932108429b84470e0b1bfc376c72b0dd91a1e34387050a6d380e29c83ec99eb33d426b8cea8d871cac3614e018aa60cd26ffc5750c6537f60ec82bf031d37ee15f82189bf30afc0ec83129bef0a146824df585b20a526f3c3151bcd37ce39a86c69be316042a743af87060eba1a3c317068d37be39586a09bdb19fc2de8deb85fa1c4438986d29bd319ec33f85929bcf114421846f18e6a1bc26f2c7350dc9378e0d081789bc30f0c1c54ddf879e0e2a6eec2050289376e13a8db69bb30c641da83369baf10f421340cd81de03326eac4650851374e2dc85629ba3068c0ba4dcf887a0c9a1c8c391000937360ad81429b970ea41c44dc981de02026e3c22d03e1371610281ee9b87081c0f74dc1873a0e226dfc3a3071136f614281f09b770f342d04db9891210ca6dbc1a302f136d609c81b09b67100c0e6855f0b79) (q (ReplayFast.packedGroup 6 0x181213ec4c11b7d08ae5388a7508ca119c235834b1c3e0d3c1e1823d0ad2159c1c58cc10c3616ec2dc84c304ee1c72113cef519ed083e1158ef50b0204e41078735044e09f40c081891dfa066c0bc860504460b340aa81590bfe184c30c861b06ae31045a78c371cce0d4c6ef43578c3618640aa81590312062c0c083c908520d4e33e84cd09860d4c1d183d30ace0d441ab8a650e390f4e2ad832286a7331452f8b690e3a0f3c1a9834287930c54537427d841e3c02113c22b041e1cd477a858102723c040c081891dfa066c0bc8227169e28dc51d827d0c26186430d8c411cce30d41d1838707120f4c1e484c30e3a0b34302427d8c06088c0aa81590ad215941a7858d1c6e0d22113c18b062e160409c8a6f044e18141118e271c2a2bda113c189030209f421484cd09861814111822702aa05642d885ff069219f430c834f0ace16e42c6871d0646297a537c1391d8e29b430986030446389c0aa8af702b207a42b2858b0bad083e77a813908da29bc548818b15f6083c0cd817904ea1b0c61b8f05850a3b3c65c46c39d8e3bdc662420f9dea11b45378a91031206045328a690b0204e40ab8223047a32e430081ed03e2184c30d827d19ba1b3c73386c3198a083c781c3a31df310fc1934a918b0204e40ba819b02ae088c300861319ba399c66283a3152129be235846708ca3bd41a58e1f069e0f0c1c5838709ae130c1d483a3073e29bc2c6856702b216c40a94a6f862e160409c817702ea37a40cd82cf02ae054c11181590c02159c309861b0b7629bc6208e67186929be09c8a6f14da08f465b4a6f84ee29b452f871c94db399c70a8b0484573bd41158c3d09ae1cd41c5846508da0f0c70f8cd884573bd477c8cd908da08ac0ff8cbe845704e477a8ef919b211b421484c3099a10945378a6d1e0206040c5818916023b1c66583a3086e0e1c1e286050d0e08ac11382fc9e0305d477fc19b1dfb181477dc22302ad3be609c8ef51df2062c7434ef982723bd40ba819b02ae088c30284651c8e0ea47434ef787460c9c21083889deb061c7654ef38e6a3bc61c58eef88ca3922776c4d71bc337841a44eeb828a09d46d94ee9869e0c8a53fc175070e16540cd8a7e9dcf0b1c3324ee5840607b2771c44108493b861118edf82ae066c0ba4edd844605e40cd81569d7b05d42ca819b1d793b6e21a83309db310fc2124ed7840a07b276ac26b06253b4e11e81569da309d4767c23d03f53b361d183869d9705040ba8ec982b2066c0a94ec7803e3b0e18a80049d0f38045804e67862a399a73fc43d08492a0e6258a8309ae0a141c4838b019e05e41d38e7d85ae3a02739c0b3011939ae1a783489ca7193c2da85909c930f0c70f46c787460c9a35ec6130baa16242b1415d82ba0e0420f8635195e1af43638c3109ae1cd41c5846508da0f0c70f8ca68d8f389c111860507021b1a723ce1f1c6f0f0c1c34e31852607e2710c39d0665387600f810101d1380618b8e149a1b0ea41c34a7987460c8a0ffce471c4d05760ff8635030e3874111817502ee37a41698e010e6a343451e814505a609340ae4a3d94f2389c51e415d85460a346f98ec102ba0502686cd0d1c4e3142700c27508da119c2358e2108ca380270ec1ff1c3a1812715c4c11bc138760c3817704ea11b470e8e219ba6341a70ec46b08ce11940c3817502ee0b3c6f48e01828a09d431a81fd054607e453c8e1f07860e2c1c384d709860e7c14686cb0a6d37e60fe81449ba705146d9c1fd03f11cd626b842883ff07fc0c381770e5707a40a241ff830e0e0431a81ff02e91c7e33d8e2a8e2719f47294709894a3922340c5070d0102c625280b08e0f19f47354703880239f2056c12d01591b661348df88c4719f431146218cfa188230ec67d0c3903f609580fc81f704ac07d40f7825603da07cc12b01f103fe09580fe8c3f19f430f4067825e019a031c12f00c502ae09680aa815304b405440af825a02ba32dc67b0cb51b2e36c86ca8d7f1b6435f46a98db21aa2370c7070dc11ace38386b28dcf1c4c37346f38e3e1bca377c71f0ddd1b7638f86dc8def1cac37b46c98e561b2237ac7350de914de38485368e031c0c29b46ff8e0214da37ec6ff0a6d1b5637e853685fb1b5417e46d38da60bf208cc1290231046e094811a80cb04bc032411d825204726b1c1371d0d2a3e0978e72943f0c5470e40dd82620372372c3151c011b5e1348dfa821b04cc0864333862a0cca038c13700e1042e099810a821304cc084410f8266043a1cbc319072d0cc618a8330866f0c5419b442f863610ba216c31b08591b3633f8db2865f0c54197434b862e0d2a1a4c317069110c618d843088670c6c219439586320e521cdc3190735054e09c815287330c641cc41fb827607ea0aac13902a9055e09c815683ef04ec0fb41f5827607d20fcc13b03f1049609881248d6f0c5471b444b8e3e1ada1a6c64f0c9907fe0c381f104ee09f40f681ff040a080c1a681f104fa09dc3028a8f151611ac23684671a520c5c22584c3170e067417e8a1f0dae165c36c87330cb5112e21383890896140c0ce8a1e869b09d40cd81870b021814232846b08da119c36684c1098619b4300867d069a06743728317143e2a462ca838714ff16d41e185b2943f0e741cf83a3143e1c7617e85370e3a1b5a50fca7b152238c450f46e58cfa) (ReplayFast.packedGroup 6 0xf0c0ba81a306b207fc232846d1dee387c6bf4439830e05740ba81a303420d640ff840387462e9a0aec35903fe05746578ca507463d0a0cfc5950b22062432d415d86b207fc0c3815d02ea3cbc1d1819f041334541e68f22833f061c0ba83a314f60ea4585839f074e05dc13a819f034a37a47a484030e6a31241048c031d4e3872104c425028a10e410482a30e39100e7a4846508ce38c470f415d830e05745458d1d0ab20e8c7558175059e05140a083230b2a0a8c12a81bf080637b236fc4651c8d0d660ff83590dbe295452c8f251e123d361c383cd1e953c9652c846d1e4a3d2e1c38f4787aa2daa7a2c5b70b3d3c962368a6914ca11ac233831d073a186c35b8cd89e430d7c1a44a5994b2068c784838707860f542cf85b716e23c3e1b183489e13068c0ba858d1e4a168252cc4650346287c52c85b71d71296623285a107860d941a34a558dbe001c5b946df883e1b7c39a8f270e151b7e0c386df02ea068c0d0846d17691b7e20f86df0e6a1c2c395c55306c60d241e1872b070d1c2e0c3817503460e0431a814f1d6a3c3c64846df830e05dc13a81750346107c1c0863508ca287c6e9814e878f069c0ba435983fe1c2c6578359194e11b41e68f3f070e1cd41a783a91862388457a854b1d8d0d660ff870b195e3d1419c831d06b23c24656435983fe32bc7a48a5914aa16dc7908f470dbe186c0c08189070e0e241e384c306b13d2626683d107153d1e30c8563094210927a2c33914b2295418e846508ce11ac50f8cad1e86186e2db86df1e4206040c4861a9e870e1c1ea8b648c370e9c30d4f21834a167a36fc5b702ee05d42c98595059e067c28482a90c370e7c1acc71d0e02186c36f83590ac528f675e8f2e8e570e74732470b8e56061c790817702ea0b3c7a185590aa61c2c797839d147a1092385cd2908523d141c3859500120f140e185bd0e1606aa7a2ce2107060d3c1a14f43830e05d40ae8f2f030e05d40ae81a7073a109421a8331069e2dfc79fc3cd06853c863958f211e13154c1b1834907863c22790c18702ea05747908f2f870e166c2ca4f21873a0d942dd83309e23061c788472b88da3c64694818702ea069c5bf41ff83fe1cac7908f2f000e3cfc7a0c00b16d53cfe79a8f3d86de0d2279dca6314be3b0279cc6b305f93cde1d18b689e6b0f0c7668b689e4307fc3958f211e5e002c7984f3382763c6a790cf2f06c6287c1a4852307c2001c4fd8f209e63001c5b54f2f830e05d47978ec59d8a1812797c18702ea0684232846d1dee3cac5cf8f2d86de0d2a795c581030e29fc75ec39d0d6d287e1b1834a8e5707fc3958a1f1d7a329c794c00916c93c9e1bc85bb0dc93af62c081871d7a3c9c791cecd1a2a00245be4ebd9e46061c2c085531e120f0c75e839d0706108c1974f23830e16041a783791e463c9e1e18ebd1e4b0e0c2144f2386863b3468a4a3d886a0cda50fc72b03fe287c51e834907863b346528a3d06920f0c2a98f08947b0d3c1b18a791949287e0c3873502ee05d46f486050bfe094c11182cf0c6a05140a082a303d206fc1468a3d143d3c863728f1f8956151278ec4af0c5d3c261c38a83873a16ec1974a1f8d921b3a386c6cd0cb61ca4386472b83fe1604236846708d63c746538ef71a2a154c0c3817707023c6c09d8d0715061cac19a8333086a0e7421384c11e111cae3958a1e9e3b11941a58e1f06c638c61e18e31030e0e2c1c38ef702ee05d46f481450282130c1cf8a7b05460b3c0df82550e393c6e18a85530a9d3c36059801a943f3b94602837103da07f41028d2b08b6287c0498101077938c67668ca494db099404f46db81d20a4e099854483ff16640ae85990702107c31a814f0b023c347898eb50db60a4c39a8a6d03fe3c6a536cf0d0b320e0420f8635029e16047898eb50db60a4c39a813b062e153c2ab81ff186a3b645eb82111e3a07e2149c13b08ca11b41498afb198a0e8c1c484d70d8630da149c13b0b020c5c70f854f0786155c1c583870982135c1d18c351c620a4c2f5864c8db73ad42c08f130db61cd45364f1b80163c6a536c13b1cce29b462086130c06088c0fd8f1d969e09d46f14a6d862a04ec71382231d5a29b236dceb50b3211b478c8b6b0342378c36d8275044607ea78dceb5186d3c662328f1586ca0d2a786cf0d0b320e0420f8635029e3c5439a81ff1e2f002c63e4f1588da33640c3817503422eca787cdf91c613c362cc8381083e18d40a78f0d0e6a3c3a789c18b07523c4678484c107113c3e0ff8f0e9e1b119470f83c307160e1c26b83a91e1a3c3e61e8b5d030e3a5a786c13b1c623a1c0fe8f0b830e0512211c43508453c260bb859704ea0d32783c3a31dfb0e1c1e18dcf86920d3c53c4a9186ca0d2253ac23d03ed29c630985d894df0d4c1e4471b8746373a2ddc435084916e638885bc8acb0e8c1e9c4d707110d4e147835287931604326866f0cba0c4a1abc20703d90d4e148831284570b2408842278e361ca432d420f841e04e41138ef50456336c2368735187e1094214843509820d4c0c58b0306ae2fe470e810104ea0a4c0498cc103fa07ba1abc43f1d8e33321a9cef50456336c0ba819b08da3bf2115cef502720c5c115818b16060d5c39a835286af0c5c2328e1f07860e2c26b83539c2a30fa115cef502ee05d40cd82cf02ae054c11181590456))) (q (q (ReplayFast.packedGroup 6 0x155422684710c9a10cc336864f0cca11942c9830b05920b1c2ff85b50a8a05042d9840f0aba013c0ff4471889a160426084e307160f0c2d9846b0a8a0c442e4446b8836170400c8467802e09bc0b8422f86220c2c0998137041f064402741bf8b02061c0ba819b037e16cc70884170cda0c441bb8544837f0e04205822e833f06040ae819f1b0a3ad468c419f830e05740ba820f08d6349c18a818702ee05d416782751bd216041c08a7f073a0ea41d3839f1622067c23883330662152c2aa84351a821754327864d1c2a19b4279419f950e0d3c0df834308de11a40cf86bf0a6d06fe1e78b82833f00240a081bf035506060cf818102ba130c233872b1bca3472233c489030e05d42ff861106de0d242d38e5b08cd130e0cf84c3041e12040c385fb02ee09d4223836506920f0c1c3838b073a130473285470aaa1376326866505fe19e2266cd491c46302a261c19f0302130c1a484ad0b02061c0ba819b0b66384420b866d06221512261c345078612240c3817502ba119c1c3839d0bfe11ac238cd3d0c263504190c5550665067e1a5836f0696387c1e181810716130419083c3071613040c3817502ee17fc21983e907860e2c2608275081605741c0846706c211c40cf86131786068469e447184ea18d409d8001029e342c36d8285189d06062328f2d0301119e68c81a11745060623281811c8d111e68e8eb51b150f16227842e83030e040ae84651c3e0f0c1c584c10696061c0bb863503020f1409d8433029e313c1428d0a878b0f0c1c584c1069e0e7c0c38de908ca05741e28e2308ce10cc6d48abb088d119e2e584c1069e119418b858108ce10b42a7832b0aad119e0c38e23073e05d40ae846708d7068475a8bc288cf34f45438447888e1af21e2c3c3071613040c3817704ea05d40ae819f064310cc107c15d1a7e3ad46d4419f87860e2c2608317070216041f4820f0342067c1b28ba8833f399c326819f1745083e1078a931c16347a107ce670c9a34640cfce910859060631a815d08ca387c1e1838b0a1e061c0bb83a70182137437c86f309820d2c20583a904ea06040cf41ff95a60684589419f87020fc4060815d0a5603ac219801f0e162c420c0c15d08ca387c1e1838b0a1e0d2c205833907d211942388497093a180411180a5026215120aec1ff02ba3b341ea83cd07860c846e78b6a82bb07fc233846b0e6a0c840ae81390c6a083c2ac8ecd1e0206041c484cd0986109421b843d0b2230fc51b8a3b188216047388317186e0f1437e87010e521c442de819e8b2311ac0ff838909820574107846706423bf4212843d0b210a4600f81011c3a03940468093051e0a440988ed48b233b14764800916e62dd44fd85909d93299c66d8cdd0b2316445374a8b83162bda2b3c5811ce107fe19081ff08d6159c6628a8b070d159e0ff832102ba119c39a8c350ace3bdc57c4ec582d208dc0aa4a8b879e2da2235c32103fe0e8c2358801998a1b7e0048b6888d7119c39a81ff07460c8461a832103fe0e8c1d48af9062e11ac0ae4567862e11ae09c8e1488cf0c84232846d08ce11ac7238f4a88d7119c23681ff06420574107846b19b60f4c2c88581198a04e41c08567004e062c0c98327198a10f466e8e71077e20022b3cc370b22299c57d801f071213040b5815302aa06bc11b831306a60414074446b8dbe119e235846708da11940ff83210746298c52f8cc50696159c30d836f1995159e0ae832103fe11b41d18cc508ca0d2c1b7820e83ff2a2c0ff856714cb0f341c345679d8a1cd40ae83210ace29947648ef783163c02764c1391c613b16545832103fe159c532846d1e953a1e13a8f0495172a2c7624e31862a2bec70a8c3695170ea41ce815d0642159c5328553062a04e42368afb1c2a0cdc61b8435045129961b18a1f06920f0c5328386950715dc534c40d0b8929962a984651505159e190831d03fe159c532873502ba04e4780818b14d23bfc7a24a69862a30f470a8b0094cb11b4233846b19b22994534861b1e95159e545818b1c623bdc39a815d03fe0c8409c838707860d241a78e870b6e3d147648566951738c45454ef79c623b160ae81ff1e0216347624e879d0e30f2762c42907061672718c4651c3e0f0c1c3815d08ca387c1e181ff064238c42c6859c9c6311941a5834f02ea066c0d3815316e2056450d41ff83fe0574793820e8d870de471841ff82ba0c8410786c303161cac2a98315027211b457d8e15186e135c1c484d7073a07fa75ecebd070d38c621a86e48d871b0c545cf0102b929660b5815294ab160473346c382ba083c190813908ca11b450f8cdb0b023ccc65c817714fe0a141d48c370d862bea50dc5b70acd16460d6816502a510e6164864c85270a4c072435986f21b92190cef502b908be33683ec8453135c21341ff866e062621a842682bb16441ac815d087218d40ff83210346295439a838902ea05e426081810316062413a859f0cfe1814116822f04520a346f98f3b1d823b6451b89e91c3a286a52ac4651c8e3d322c8c15d03fe0d6421c83211e120e8c52f8a6308ca11b4233846b198a186c7968cca864333341d18ecd07860e2426084d7001630fc66d83211db22fe42c8817502f2062c13a8e1d160516460d08b7286430e8c1c4846508420d1c1a78320887305740c381751d8a057421c8387030e) (ReplayFast.packedGroup 6 0x1cac7a28cec86d70d2430d834f0c32158a196c04f041205741968cab0336054c0ab815904460dac1f7c4650c090dae50f834b19da0d3c50d43679e0e3322196c20902ba3afa104c04f065a0d9c77a836b030e05d479783a3034608221b5c18702ea3cbc1d181a703460dac5be4367809e0d9c0c381751d96061c797839d0d6e069c0d183ef0b6e2dfc1e6859c86cf0cb4027818702ea069c0d1836706d73c0423284c31c3d0d9e0c386bd08a2113c5a18e2317110cb6027818702ea069c0d1815d1d962e0a117c431030310d4363404f8df206040278cdb02d300245b9404f83021be436d804f1e0e333453985fb02d233dc117843508a211342278bf913f233f41af86130696176423281fd040e180c660822303ed08be2188a5709820d7c6f0419f891238941a5840b06d505a62a98a1f06c611dc1a4819f089e27e4206857b0aee05a4317419f94ae10241974181833e1b6c37c8181045e10d419680090d8e2da2196c6c7198908be21884c107120e8c4004181809e1be42c086db02723c6c733819f0b6a08bc228832d086a0d9c004818116ea18042ec819b040e05e47688b6686cf160409c8e6719ba336471886131d0e3a7c300432d97e209f60048b40845f013c36d813906360e04218842f098213b42718389073a0014198802508f60dcc1178544833f013c36d86f9033e0cb41b3827d086a1b1c53d427d886209f453c432d809e1b6c09c831b0b02153c0cf8557065a17a44d8864d086609d42328eff02f10cb6244842e833f013c36d8139063616042a785b50df229fc196832b13d6067a53fca3b086213041c4839d14ae27ae11789ea94f70d9c2c081391e362984244836b869610cc1b581be94f3298452bc431085e11dc0df4a3b87c23c824fcc1bf0a8a120421949b1898210ac724838a8e1b099c317414f829e01221b3c3e106ce0d2237ccef5009d1b6e027815d1dea33bc36d8cc91d9a0f0c6e786f919ad1c2e1a88a788db7160409c815d1cce33c436d8ced0e56335c75e86f9879e2dba36dc6130c02066c0ba8b6f0bfe119436d800919ad1b6e70f834b07860d3c1c3858d0ac518060ab82230c011afe11181ec8d7b0d941a483c3070e0e74198418196e2184c5ba404f8302002c027466d88620cbc2608dc0829f0b140c8404f8302053c0278f308bab0a146e145b58b02062c1d48a7e8303053c027815d195632bc6538181194a16461d18343871213042188435064d06060ae8cab0b023c4c57a8181068632b42c884c1086610c4232844f1962184c2ff45919bbe2d921a1ca570aa61b947108333089a0e241db84c10a8a1494219418182ba32ac52b8379195a060423284ad0bfe184c6588373068506061a7815d195610cc2608389085e10d422786bd1961053e7838181009e053a266c44f0669130e71584328687113c0df8430829f053c1a18ccd08e30d94235c48906950d0e1a18e25000e3cd21a1c34308d30e1c1d3c3c31c490d0e1ce8365000e27ec0cf41ff898210ca0a7c15d199205746778581070218d40ff838707860d2470f836308ca33b40a785ff0276184c7338cf083ff0e740ff855306c60cca0ffc15d073a33bc2c083810c6a33b40a7813b1cce33c430981ff0b1a163c2b185d5069e3b6a0ffc9f902e906060278caf03023c1c652418182ba32ac52b8181195a07fc1a1838707860d2470f836106be12042a2434394ae0e742c6819f069e158c3098cb10aaa113c19b419f86920fa40cf41ff82ba32ac52b858114fe0e74336819f06c20d7c2a2419f86620d2422683e10a8906062a98363066a0d2422683e11c1d013e31a8187009e0e8c1c485970b2a0c8c1938145028213ec15785d30e19013e0ae8181009e067c2fd81ff074e061c0bb8175034209d41a184ed1ba6130a223c0751c590e9e0c385530d6e0e741c48595098216d42188329089a113c1cfc57b0aee09c431741ff82ba0604027819f0ab2061c0ff8d1d14f616040bb81751e2209d4167839f074e10cc32684650c9e17fc302859304a6088c0e181fb1bda09dc68243a7830e05dc13a84ed1892374c6fb41ff830e154c1d381ff086213041e5c389073a0cda1d3c5530b023c44789839d06660dc41ba866d0a8a08bc4f6419f833e34640058d7a833f061c0ba8f2b027f34fc0d08bc4809f06040c3819f0636013c0bb81751bd209d4167846b088e164426084e307120e2c1ce83a70d7e114422784cd079604fc2a38470827f17ec09f84690db63a04195854f1d1e0bfc18182eb03221eba36dc5fb067611a47408e8f05fe0c0c175819112d11afe198842f095a002c55883730a8904fe2fd86411d1e17fc30282ff06020c0c1728149045a06440b881fb027e26c42e78d768b23061c2188451089e002c266cc211c46367a235c18702ea06842c08f11073a11ac75a8ba489872d541428b8e88d716040cd834309820e2c1e1846b0b6511c6199833709660dcc0df8135062204dc1878171002911ae2388331089a11ac2e48311037d11c6708841706220ddc0df4343886611940a68604809f067c0c08187009e34a422381ff086213046ef8b8683ff114422784cc837f138c2a2404f830e06040bb8275033e1604788804f1a3634540df84c1070619343278593086611942ff855b068506fe6ef8b7c809f061c2c08f131e220e740ba819b02ee09d40df83330662)) (q (ReplayFast.packedGroup 6 0x4dc09888cb1eca07044d385a912ed3ec62cc813702623ebc06188cb1eca0ffc4d385a7133d3ebe2cc8137026622f47b283ff12ba169c4aa4655861618d4331813102663ebc32a89609f5f030c28689aa920704c409981351206030c47b4de18cfa097c2548de10c413eb62cc81370262049c09981351322238c4eb89451212275433d850d04be12a431087210e461c447b289d30b4e273c28c83ff0d0d15c62a183110ae217227d5c0651f531a143694fa784a23e9679c811c9f47124c12380a29d033a044cb4fa186160c440c84f9f94920ea44f34f9d88da3b8a667cf9d17f610fc6674f9d887a11045f74f9b825604bc09488b3001e245a7ccc1a70b413e5e33a85670cf13e56022811088ab11542a24f938696102c70f4f91857e085a7c7c39908120e6a7c6c1930ffd3e2e29686749f1313ac2194f11881210cc78884309f0f11343724f85887e109a7c1c583073538161878131060a04d404e8e05013d3e06232809e9eff04c409a824701393df60ac857c9ef7150c78d83c09ef32abc2758a449eef080c0f74e6f826204d47374f758ca2165a7b9c0fb1ee30464355869e9edf38b434b8e5c9edb0ad432d46498c9219da7b5c40f1ea13da6134826102a938c628d8e30832f07dc15b81fa8327064c18481969ecf006c00a84ad083215127b2c1cf080e16f272ac25f095202bc72a80649ec712b424a4f6180aa0b5c08e4f5f84be187a7aecf5d03f60b740928f5b890a3d6a7aec2e3013604947adc52108653d6626c84269eaf12cc255834a9c230b94292860d0cf1082670882090b913d4e12181569acb3d4c6b283d507ae35526b2cd65079e356a7aac2eb0a5a04927a9cb9917220f345c94f5183aa01c27a7c33b08513d361748a829e4f146c7934f4b8a4e29827a4c6510bb515a62b4865a9e8f13542134f45882e171a7a1c49301413cee2948676950714a45414f3784de027279ac51d0a4610ca799c35106493cbe27484329e57106c0f185c49e4f12b47444f2587aa0e2a791c1d905720c4a6f4c131026a37a2789c29701c53c462558f098a461512782c4e907313c06162810c9dff182c3864efb895e18c277bc48b085d37fe1388dfe815b01d40564ef3859a09343674ed584b2173c30f4ed18a4a0b9430686749d970b1c3314ec9895a12ec0504ec58cc6160475ece710cc93ae6083808a9d6b149c06e4eaf897a18ca5edc2c30a9e1604331429f8a9615e214ec28705162f6a10fc29d05fe0a7a10ec21f060e087274dc02305293a3e0c38eae9d0f06340a24e81818a252a736c3191cd939ae18c8e2e9ccb0a1c0f74e5b8fe61fbc2c587da939b1104213499d88ca3b8a4a8c951133a030c4e64e4989da0392723c90d12da031c4b34e31885613ca715c0fd151e1a143524e2587160f0c6ea8e1e9c4305dc2c7863a9c1f061c76f4e0b87863832702c493049137de4eb80c312c137a611e809c9bc31a0c37f4ddf9cd60c922a4c54b0a91374e2af81409b9f04040494dc1834e05e26ddc021076a0e5a1c9c39300092f0e0118bc28cb3196438e4da988da10926cfce9b1d9d362e09c854e9b0b07cc10b4d7b82560ac40178e049a7b046434485369a370a1c0bc4ccd82e2006263fc20b02852f0e18c80048ad31ca437e415d82ba15a25d4c38d09e12c4e2498e1e95a7124c1a54abb830a3b2a558c18502812a1e14381f0950716c433c4a7f80e2077c00d4a7b8216043c160809094f30aec0874a7383ae1712531c1b5036e074c0aa4a6185ce049252fc5b70b29295e276843094370f345bf49f983363bea2a4c549000927ae29483ea93830d3c1a549b187aa20060d3836786ce05d2395c00916bd1be674e81548db7062c0bb46bd88120fc2336c4ed0865186e0058d4e8c33002468a43a7874e3b320ffc1ff0711180e18d8e148c030f3c76645d78c2615a22dac5ed0c99158e11681ec8aaf184c2eb44e3892a027a261c43d181911a61d483a316150fbe09a81330a82117404643d183ba17121b5c0b3012108be0058c7e841310341a441bf89ae3bca0cfc4350982109a0b2c42502bb0d3c232834a809f05940ae8209009e067c0df8175045e0e8c2c68dbb198906fe0cf804f02ca057410481bf045f0e1c1c483cd098208bc66241bf809e069c0cf82091e6d067e0278165041206fc0cf4367870e16342d041bf809e059410481a7037e0cb41c341bf873a013c0d3816504121adc5b881bf065b0f345b541bf809e16dc2ce419f82ea3d342c685a1079a3d1a0b2c16502ba013c234836b02e905960df819b02ae088c1b3804f037e066c0a9815902ca057410483a314c20cb40cf416582ba11a4027816502ea05741b5c58d074e16821b3c38707860fbc70f41658bf605740df804f0336054c0ab8159034e08242cc8165065b16dc50d834f06920f0c2ce416596e2154c1b18a1f1e1e19b4226844f068a1c345b8855302ca2a0a0dfc15d08d206fc027815d04120e8c6528a61034605d42c685a107860f44196819f833e332a196c3a314be298c19c836a837f013c104832d037e0e1c7a283c31e1e3ae465641bf809e0cb40ba815d041216642c685a107860f541c181b513f60d241b1836106be170c0df89c0865b013c10481a3034e2d920aec209009e05741968cd7079a3b346648ebd19da16dc2d081a716dd0cb6104815d06ce013c104815d065a) (ReplayFast.packedGroup 6 0x24cc49e844707b6251c49884071ca902c609881ab132203c44e980b105ae111c4df40b1826606ac4a281311322217442d8543062203c44e985c50b9203cc6fb82b50a1a04d448480b113aa12a412f84a50a860c442e2813711c604c44c88127088e169c4df89cf038214641ff871c81eb089c31140f386163b12078c1350356242405889d50952097c2528133128a04dc47181311322049c0e78407022a03cc07880f51cad045609a8909026e238c098899102263952079c115080e073c38e82fd01e61a6c7164115839e045c08a82fd0d221a6c14140b1894a06ac42d885d026a24240588251117912960d5885b10ba04c44c8823102660c2c2a183110cfe19ec4f089d31bee09fe31f8ebd0b9102c60d588cb0e1a09fc09a89090266251409b88e3026226441188541061e049c185831105fa1b3c348869b0dd21ca44e584a5136602c44e8868d0cca18cc6fb856f13a6101c2c580671376009c0cc44a58356232c386827f04621292465c85b10ba04c44c882d5117b0f6c4e4470d826606ac4a2813113220c2c15682b513861c346fb44a5826a24240998945026e238c09889910a82049c17e86cf0d361ca437489cb1bfe1a344e884a512711ba634d8691094e1e92346c5cb0bbe37dc286865a84ff04dc47181cb039e26cc2b889d2835704c448181ab01861f3c3e6827f093e12a44d289a90caf150429e830f060a181c3188f970c5d09fe09881ab01861f3409b88cb0f9e0a9c481830f024e0c2c13f89650396096c45e89a70cfe101c32b82cd13060f6c4d4855d0dd2395c033807300ea1a344bf86830c46172c11046e9826204cc1858311004e00a40cc8e468caf096c0e582fd0cae1a4437448bd826e04c446581270a860c442e285a7088e267c4bb83ff1d2a0b3c4ed8faa84ff04c40d580c30f9a1f3c481827f04a2097c4c183db13511c362f0866487b7150429e830f060a18243188f970e1909fe13f83da888f150c188844687b706ac06181370262232c2a1831107b607040e78977134e111e2d485c487b706ac0618131088e25fc48181371196049c1ed82a71cba1a5c17e86910f4a266445e89a7061624b433285ed1272268a223c1270356030c1ed82a71cba1a5c2238902927301dc716492d8356030c098813306160c444d589298b16064472348bd8a860c442b985c88f4b1014392ce2d0dd303bc03343db826219fc33e89a70ae226a20d5c903026e04c40938133061604d449088bd05a206ac4b0866507b617842ef893b011e255c151825700f212944ee8657125215c44ae81cf1edd195e0e58f6e87b70c2c09981ab12c2198c332813112420b443d287a31206150c188895f04be12a41ed85c912ba18fc32b82a3127617ac2a74657826604dc45e8407039e12a412f867d0b96049c75d8ec105fa1c9435586911ebe195c0998137117a04c4490811500c9195e18285fb026604dc45e813112423d8449c81751506062c4aa8057151d0f6e099895f0cfa0c2c33186650b9604c449082d1026e22f43d287a3024e150c18885590ace188c2e2872512ba073c75d82a5032224b2179c63f1ce106ae098813312420b4409b88bd1206150c15482f312be195c2ac89490952097c33d8133026e22f409889210a7a049c1828ebb1d821c9437487171d6618842fd86790b323ebc6f6895d0b4e16a44aa89390a32015c1ed800b0355195e12f84a90cf604cc09b88bd0a7a049c2a18311060a17244ae81cf080e3aec17e87250d221a6c32b86211bda17ec2cc86788caf04cc18885430b9225742ad894d0e661c9409b88bd080e12a412f867b0262248411881270b12254432b865b0a6e17342e78115151e372471646578952150429e81330a860c1432b85051ebe255c2fd83290cf20ee41e0837f00420f947c14949838e07040e7892d127225742d483d08ca704dc09a801685e7193c29e830505e619e433a84cb8b021932179c131026a0bca118c53d02620c1409a86350cea08c4179c6090c0e028a13dc6ff0de611ca118c30b0c6a198c0988133046209ec06480c70c6e249a13dc6350a7a0c1433a85fb0cee04dc099893104f6132c17980c51172101c1ff89470b4e24fa265c2ef0952097c18586350cc61b1433d84d3099604dc09381330a860c446f086870ab21c8c2e4861f0ca61c7432a80c51172073c4a34655826e04c446381cf132509ee18586350cc61b14177853d060a19dc33a85fb0caa09ea498c1310266265406289488d8b04c40998e808cab04dc09982f3018a0b5c45c8933080e16a44a342f3826e04c4463840707fe264c2d3898a85df04c4099813511da0314480427b85de0bcc26984cb024e12a434387230ca908c631a853d060a19d42fd830b0cc604dc09881270a860c4409a82310b92256c13d899111c6275c48489d513a619ec15a825f0952073c36286930d3a3aec0898283951e03bc716427b826e04c4093827b0506240c06189a91356232c49889a692b704dc0938133026a25144b0895f117a23dc4ae827b050624c633d825f0952073c75d86c58e4a1956328861e846318d429e83050cea17ec33b830b0cc604c409985591f5a0a2413d82830caa08c44af80c3135108c648185fb026e049c099867d04be12a431087190e421c9436287111d763ec46f08fb30186146428b88bd12aa256c11881c10b6218344984fb38b32)))) (q (q (ReplayFast.packedGroup 6 0x73c33f813511ce08c42a0830f024e0c2c188855904b617ec3338663124e13fc154858b0dfa1bfc3438e470e521a0c32d85cb0c66249412f855d1daa0bf44858911059a1b5c489823f02e1096e2ac81cb026604dc09888b3080e073c33f813511ce15041878631124a097c2ad8917026604dc09888b3026a239c0938543015e1a6434b86850dfe019c27e84fb004e24646dc891c8357282400589fe833306ac09980b101e2032409880c70616199449384ff022a04dc45981131246101c0e7867f0a7a049c2a183050cee072c32687010b0a1a142c4891903320ef20e5c13302621e2c09a88e70f12072a0d5c115026602c407880c9026e04c406388b30226248c203867f0f1604d447387890462049c2e581ab124e13fc154865b0e621a1c0e5c49f0952247c32b8924835704cc05880f1019204c4063878b0f120c2c33181ab0bd618fc2a741ab822a04cc05880f1019204c40638113124604cc09889110616198c09b88b3080e1e2c09a88e70f1214f409383050cf218fc2fd854f1d22177448e808f124a13ec03c8de10b6e28ba08ac0b101e203240998131018e1e2c09a88e70f1214f418583050a1e13442678511123e246c08a86790cee183417889130b0a153c32686650bd217ac48e8911011e07d403c81e91445045609980b101e2031c06481310f161e24185811505520a8c49389110cca045e2f58bda822b03c405880c9018e04c40998511123616c448782cf0b5a166409a88e70f161e24287891f0cae249412f81371166044c4918407039e08c40938ded0ab6245c1a281151da22acc0ab800b152d044e05880f1018e032409881330a860c442e281130a22169c48d4113816203c406480c7022e044c09881330f161e242a183110b8a17240798927055213fc33d8559026e04d411881270d0e14dc37f87310d3a1b7432d81ab122e0d7418e81cb124a15c400e41cb8b9604c409a813311ce150412f85cd1c5a38cc48e41ab8b96045c09881330f161e242a183110b8a17240798927026a239c187830b0356249412f85cf122238b40398220822f04c409a813311ce129c254891703562492089c0f1026202c406480c7026604dc45983ff0396246a078c137026203c44638113080e0ffc4c981cb1315044e05882ef022624c4254825f04fe04c409980f1122a140409b88c7024e150c18881170a6e096c2e283ea84b709fc05882ef022624c42548131026603c448a8501024e045c29b869d0d261a1c391825f0f7604dc46387bd0a860c44252898b0ade1724223855901e625d431186c5038201642e687a500c6263412d89868adf04c4078827f01620bbc0898931095204cc48a8501024e045c29b825f026e0fac46344a584fe02c41778113126212a4098813301e224542808127022e14dc12f8137118e072c1f5c6550d3a1a4c39241178162044c4988131026603c448a85010f761ef4177830b0622143c26884cf0a22263c4c581cb1326045c1f585ad094a045433189290d8904563338114894b04c41a283e5130e156c55b41158a8214f418584950c9a045421843eb895204c43dd8133122a1ef429e830b060a19e433b85fb05e21614326854f0cca17ac2e585e912fa3d7c4c680750dd90bc629e854307d6121c55a411781e204c405885111316072c32a850f131e0bbc08989310952097c3dd8137118e04cc48a87bd0a7a0c2c2a183050ab2045c33c86770bf6188439186e9130e0d144f58585050739c4332864c822f156407886550262264c05881330f7604dc46387bd0b3203cc7b286c50e2a1a4408b41cb8a860c442d385c4822709fc09880f10f761ef405881cb05e2044c287828284ff04c407887bb0f7a08c41858543062219fc33d89e1132609fc4cb42f1826203c43dd87bd01620bbc24f82838cae263a12dc131026e231c09989150a86009c0158db9131106ae2a183110355072e0988137118e150c1888407080a264c4c381ab8ade1722089c0b1026204cc07889150a0204dc46382ef024e150c18886870a6e1cc4349869d0226264c2e485710ade258c4c381cb04b61e92089c0b1026204cc07889150a0204dc46382ef04620c2c0e781130b96199436281178b16391c0988137118e045c0ccc02700cd045e18583110331044e0988133122a0c2c7b689970cca177c2f0898d12fa095c49c40f181e204dc09980b1018a22e43cb87950a2608c42a0830f024e150c1888113128e17142e484470b4e16940798933127e045c36281c100aa0ffc50b867b0cce159c50a862f142224c430a86170cb1044e09980b1018a1e5c3ca8131026a044c14181ab12610a0e09b8133018a22e449984070cfe144c177812709520a0c36a86ab1ec10a0e099830b09fe252c2528662822703c405880c50a7a04cc18281130cf219dc2fd828312620bc427f894b094b18fc08b42f181620bbc254825f026e04cc06288b9080e073c33f80f10a26049c18583110e3a1a1c391861f0b9619940c8892a850704cc06287970f2a04c409a81ab87b6195c0514113826e04cc06288b9080e19fc3cb87950a260bbc09385af0b6224fc02b8117022624c432b8943093e3932089c4a90225045e09987970f2a0c2c27f84fb1296250408ace910cc9044e09b81331172101c0e7867f024e14dc349806481e304dc09980b1018a22e43cb879505de0bc408982d705aa) (q (ReplayFast.packedGroup 6 0x1c4e11b8f3702a91c3616d81568e1314fc23146fb82ce0552376c61313891ba65ac8b5f079a2d5a36bc16b02a91b3e09a8133011515fe1a286cf0afd1b2e3658b4d04062e6a2bfc3450afe10342d585c48da30ba433b46cf83ae15fa365c20504162d12362c20505e30bc40a1469d847e07da2b5c56b0c1d1a661b483488d2f0a2c6db469387ca387a348c4b10121195672286548d1b13a42538f11073519666f28b888caf0f0c589465593820c9231fc36f15a5185e26a83a3070a3d3c191461589aa36fa2f5c2871d5517a61f28b128bbb081478545b5840a39922d7c4f500a116961f283491c3e0e5c793839a8b3f2d2c2228bc68b3b10f421f8b4c8ae304b47d34117825a045a2b7c50b1af50a4e00f8292833304bc0cc450185463bca1e4c05107911346096871285531024154425183860942056c25701590ebe1fc83ae839712a40e544cf8a1a3db2265c55508b60cd21bac3751f0d129e2c28f04841f0b7c10744a5858a3e52223c2eb1f150fae1398eae87b712bc77f435d881e01c2179c3171b150bc60ac86bf02a90bbe0c58ac6855314fc20583330662155423042838166390475a809c8503091c0ab427f848207da12dc1d1036109462cd85bc84632ecc5e683cd177905460e982e102a206c210dc30d06123612107c64b0a3e19da0e5c25f0c41066615281c71d75045e254825f0da10456010839881cf122c21940b1890e10ca047c28702ed0146098813301ce02c40288187147101461858311032204540138051016204cc047813711aa237445a82d10a2614041538f7101f9045602880b1026204cc07381370616150c18889e7032a062c08a83bd1f3e235a08ac1310266039c058805106220c2c0ca89e7031604dc46a88dd022a18d445a82a70a02023c28982d1026a22b418783810b0a137c37d86cb0d520a3407d81e700e601d403b88d311b616d410d4115826e0c2c3318a530c6e237a028c1310266039c058808f00a227d2089c5510c4a15da079c4d5071103c612b8708811f02c4098813301ce03c40478113022a045c18c820f0c7e0c2c3328137026603cc0cc817b0316279c010804683331504333830f0c620664525813702620c2c1888191118225c42ad89690396279c0158e67064629020ccc13106160c440cc40f3861604c4188819901e5083e185866502620c4452685b714960bcc0ccca390322061c3d74117826204cc07380b10226292408b8667009e294208bc117026e04cc1858311073a083c7cf411784b6293208ac0f1022a0a9c089808f026204cc07380b1022e293432685851492066412885890461094629e813702620c2c2a183111356233c4b98501032a009c71583d507e226820ccc13106220c142c58173036e25ea08bc4cb0225045608981150b02193408b8113022a160433381310f7604dc46387bd011e03c4058813301ce1504187830b0cca03cc5258631132a156c4c381cb13ce00ac0cc89888397150409b81330a86008473b839b07ca0dfa0ccc1310f76150c0138e670781045e0898115026204cc07380b10616292408b8665039606644c441cb8b0204c43dd83a31cce29020ccc58102621eec2a18e670771045e08984cb022b03c409889910a021eec09b88c70f7a044c047813301ce02c42a18a4d0b6e292c08a85850c7e29244cb82b50b1226241c383bd07aa009c715411586160a0a089c1310266039c0588a530226023c2c5830b0622045431b819112d904560988113011e162c18583110322259a089c1310266039c0588a530616198c04780f113be26ac4cb8501054e044c1408131026e233c0e7812705fa1a9c07e80290056165a089c1350262241c3eb87d904a2097c4c283db135d023e05881310266039c09b830b0a860c44047866314a6044c2e28117119e111c0e5811512f5045e188854302620c2c0478663016204cc0738a53022617242e28651149e06643de87bb022d066609886370f9e1f3408bc5a51ce1044e4c989a70c6e26b2047c11701e202c4098813301ce0c2c09a81990b02044c0e589050fa21f4c4d6808f0cc9072e0988543062217242d387c50f8603cc4d04199822e02c4098813301ce1674526411781e202c4098813301ce066409b81310a860c4408b85c50b92111c4fa81cb119e01644bd41cb826e04c418586650396016439d873d01e5072e3da87b30acd045e09b8131119a26b431f8117022a25e208bc30b026226b433287d30fa204d448281330336167c526808f822e3a444c0808f00ea28620ccc0b1026204cc073864f02262934326858503962922089c64f099503c605881310266039c09b8543062222cc07889230b8a111c2d3819881e304c40998921122a039c05880f1149a044c49386370b12294c326858504b72924118c38703970f544fa4113826204cc07380b101e229342db8a4b0f161e24185866305e61992078c133026202c407380f10226249a0ccc90f1236045602c89f482270c2c33185810cca04cc098878b026a239c3c481171d22244448e808f00f22862078c1310266248448a80e70162193c31b84cb14a502c60cc8599022a04cc05880f1019204dc09880c71166044c49184070cfe1e2c3c481270616072c1188f650e2a1a1c27f84fb124e247433186650c7e3a42118c0b101e2032406381cb033204540998137026222cc0898923080e) (ReplayFast.packedGroup 6 0x230c3de81730f69230e094801f1c2a23140b987b28f6304a43d787b11c2922fe01d812f025200fc39ec73b0e7a38523e4c75f0eba0012119c187031627a201dc233016608cc45f803b021600d403487c904ca386409488c302e623163dd87bd0009230e09488c48f9322fc0858069006a08cc46182c10f9123163d787b100091f2645f810b046600d403487c911870994093812906260b8446147c9846622fc085804100d200d4007812905fe0b243e488c38f6a1ecc00247c9836204e43e484b70a920014199831b08bd1f2609483311186231451287c9151d231618d8a8e918715242fc48bf917e230c08548bf825e04a439e873b117e232401e8004917f04bc09488bf118e1f4c461c0b3046522fe01d8233025204bc46081731186054445f82e104ca233418482c10362231411e8a36919b04a409788c1024e075c2c688cc807704bc09482c511f21cec39e810f00760012119c12d025e04a4455823311f30b1401f810e846704bc094812d1156049c47d8aa7120205cc47e815105c207540db81b111f208cc18982c9120e162c2d48904846704a409688fb04c208cc47f8a37827a28dc1428a5a954f04a4096812f11561d7c3ae8a79006a0012552c01504c638d2518c31f18d928ae20d8dfe944b28945528a2b088a2af2512ca31144a11045534a31887a10fc5184e35858a0c4c0ec8e349beb034c15d8df49c6b076c00a4e3385820442715c2d70235385e1308e16835f06bc7a94d83821e022a637cb5b1776136c5e54c6d98da31bc26b84d91b0531be6c484db1b0131b663b8c6f09aa31b267accf5188a30ec26a8c3899eb33d426d84d919c527064e08d43189e136c69849c19382136426a8c4c9383270462c4a73881a16ac539438d871a13da604c48b04820292601c4c31a32347c2208c02898738ac2618c089c57111421f8d409c1f106c2e34e0d810604326ffc1e300e1075e17081d7062518b625c862c9bef12ac3924ded8b1220f26f0c4ab0a36151269fcd3f0669374e20780169b9322047c6862b8b1621f2313c4af0c4e18aa6dcc0b9014118ae31584bd0142027c6cbc2e3049118e626a8638811317cc2f8860f0582098404482169b0b0a5c16c80a49af7087c14b82dd01c934fe19b8f27086134ee2a5826904da15f25edc82d10620cec41a4bbd9e3e0cd25cdc18d0ff90e7e2a5839e968b162c4404ae781c614840744ab7876a0cca559c1a1034e34fa54bc8230fea162c4134a8f82720012541c2111b9d2996010802315d1294e7c783c08ae30b542b84a518a3239f246ec4ab11b91a362c2868c93c315444f046038272180a128c3fd04a125de01189769277008c49d4a21826a04cc0468a2084d709ac10c45a580421692527c36f0af9293618c81390b0a39c2525ccb51493001c5bc4a39879a109479f831f070d28be2368e7e92ef16144bb493b8b0a24ea511c4350bf1285e255860e9423109c26a8cd493d707842e249e780122de24f0c6250be1265e0f789970c75277e1e68eb093bb13646cb49db8a4a19ca4ebc26304912756175867893a7006c00b81df02e1274623e87d8939f13cc02849cb895213424e4c6f108e9271626a8ef11c7516be26a8dd685330c1418582990b5d270626b8d3a937f030405147a5850e1e924ddcd0f000e2e624d9c007172526be0c38dd0935b02e400d49ab8c9e17e22c0cd350b0234ea4d4c6250bed269e0038b58934b001c5dd49a388be17da4d0c28718b1267e16f86789333001c5ca43e38b0a0f8a051c0a305022c4c2958a608b4b160c2d249978c9e07f42fc4995840e33724c9c007175d26460d38e98931f124c307498d85d216c479d498b846e1bea4c4c43d0ca9261e14281f1029a05e2051c24709262b4c0aa8013014526160038b4e9307387c1e18ecc9303069c706497f8c4238d41ad497d92d22f7a4bdc3a5064d25e6181819092ef13bc1cc4903976a16dc5d945a187aa16821f1c3e309ce240a2bfc57f1e590f8e1cd83e30731245617081b082cb10fc0b2891492eb0e7452f4971875a063452f496d8c1e0b9479d496184be25824b4c18712cf3b847724965987a154462049638396258672880ae8ddf0cf419144498dde11224afc00916d925760058ca892b7155461a495780122dba489c185075a244a4aac2471dbd254614286da929b0eb4193494b887e252671f8424928f077c1ae494589b20a247524943802a358c00d494184062b9a35dc6cd02be1aec38b493f875a239249ec43d1e651be60b586f8927713bc1cd49398406050a499c00900162df21a6c4c1069a176a498c00b194924b60c38e609257139c1f94929850a05da493c2471c1d24960fe814292433ba400b491392260c8a48ec24702a924660c38ea8922f082c220807e922b10fc19249139ba61652488c4410451242628e84f68aff3cf40b5815302aa0f6c2bf4903804222e42a283dd072d238e0ee81e300950f8e1f188b8857f0afc0c848df84320b0404648dd896212b40468035002d118e255846291b7135c39a83410715235e15b821891ab3d045b248d380d6012a467c285030e3a7476f48cb850a3aaa45ec3b9009922e61d985448b3f16742cf48b586d2005a386c2d90e191f661b6834a8fa70aec08647cf88ee3d5c21747c5850a1e9676e81f08f2f0a146e2478b87462992392c39b1f1e3c2238ece150249))) (q (q (ReplayFast.packedGroup 6 0x4dc2a18311026a15542a8837f0039000e1f78f7f05321ec40988135013e11947bf85430d720004001801f004637c41de86bf11660cda35fc00b14fa2a3451c8a8487df0a6419c83ef09c500760b8801c8c17157438343ef826a04c40f3809f08ca0c2c182829500a2130421488ac853304c409a809d11760a6451386bf07de079c1878131061604d4271809f0c16085c4578435087e17dc2aa8aa089c7150429e8131026a138a14cc6bf07de079c09881351c0a027404f81390f92088c23288b705321c5445f88c10eca2a8a460cbc31b7a290245fc1e71c0a0fbc45d8131026a02743e4809f08ca088c09c8ed903ce1c5451a88bf009e28a245fcbc31b7a286235cc131026622fa14cc13903ce04c409982991d8e1ae445fcea701c91ae609c82990aaa150c01183bd066d0a6635c8298917704cc09a808d116f22cc1f746bf87de04cc09a86bf011a22ce21a88af826204d4722809e8d7f1afc5198131026a02741118ed714391b3e2a98f7c8d7f1afc101820714ed1afe09881350d7e02722f7c131026a267404f43ef826204d455783ef044602721f7c8af0f922b0409c831703ce04cc09a88b707de22ec516808d0d9e17bc2a788b30e2922ee0f6820314d50fbe55f83ef06ae28b245bc135026e397a38ac299026204cc18583050e2a0a5c01180e2916716140278ab49163056463f46b99cce161435c42998a7a0a62457c1e71c0922b60988135013a027c12384931512002c5574787826204d43c348ab8752062c7ba48a9800e27923b4c13702621da445488ab005e230403088d0915704dc0988133116e018445948a9826204cc0168057005624323b4c8a900561da2454c1370266236401788ba8f9304c409a8fa28f7b069c2d147b5801227fa3d8c00b15111e1e120809c8eef06ac37bc00700122a02370c6e10dee1c523b8c00715011da60988133126e015448d475b8eb62a123b2c04f15511d6e0038a0c8dc314f418583050dc11c5629e830b060a0a5c27880508d7314f418583050d711bde098813306160c147248f128dc30a6c27b80508d9b00540b5837e8d730a544e745358a8214f4098830b0a860c1402882930529115e09b81351241112e22b854486b7026400d434785be0a6a19fc5530af908ee059823a86430be40ab82e706250bee25a842e85f305540e98156846b12c425b842e84672e0450d8b86841b0a2c1438c3283e70b8416d830105fe07ec10b418f85c602820b0c60f0ce9057e3218446829709340f4820c824f117c19084608213042463c89dd1b1d042606f8d9b09b631ea06fc4d709aa321206ec38309fa00ee37e86f709bd00de19d835a806b00dc01a812b025e04a406e803b11663e6c0068a2b1216248c2af80df12360d747b581db121e2434084844b0e1e1b340d3818b13c5042617d82f902be05840d0818513c5037e2af812f025204ac45985350a660b9406f82510d9a243c2cc81d5036d037e38a86e106b60cec06f40dd806e025401b8035025604bc09488b31f3600340358069121603742ac855f0b92248a06ec12b006a04a401b812f1166003448580691f36042406e812b0252242c29a853305f60be40af86b90dc20cfc1ad4109806e00d40958129012a037e04c891e81bb051c48a814b121d00ee04a8037806a04ac096812911ce026c47a82e30eb204bc454875b000a00ec47481db006e01c41ae8d630a761054479834711de0494478833b0046037c555838311ed00ee096812b006a1d643ad812911ce001409788a900761064084807103aa23ac0b988ed0a5a0372084c12b025a04bc01a88a90eb21d6c09488e7013600141718e150072008409288f10a4214ac47b88f30706282c70f8009155500ee096812b006a1d643ad812911ce026c47a8005025e22a4477801b03be0544475817311da037429d85210a5601c447b88f3068e00e4010833b11e20e0c5554035846600d401d82e3025a049c084826105820c4c0c781f303b61ddc08741f3846600ec160812d025e063c171812704c20c4c3b88e350469063e0f98df48213042415d8309031e08cc01a803b05c604b4097876902a21d92068c0d102491da6119803512851d9611a80710a760494068875e821300ec3b4818f046600d4171812d024e1d9408483130eef034439e823703aa1dc60e980148ed308cc01a830d04c6250a084cd8302111d960698a788ebf1cf411bc75f0ee2001211ac8af115a05cc458418f846600d401d82e3024e0b1471a830d031d08ce04a803a806b00ec04a803b05c604b40938233007e00d40348041046a08dc18982c90e7a1d940028a8f0ec624543b44765825a1ddc3b2858f0f0d08de01d823300d208d401a803f05c604b439e87b1000a1d7c11b81b08f6336d43b8c7630ed305cc3b3475f8eca05cc3b4473d8ede1dc400242359bea08d470c423380760b8c0968127025e2a9400a88ad02a222bc0b988b101a63d5201dc12d0e7a04a4119803b003e1f22119c129025a1cf43af87b1046623ea3d8c2c5031d1d7e0978129025a1cf445581db03aa23ec47e8173120200ec094812d0e7a1d7c3ae80d68e7b02cc39e822b0f621cf43da812902220c24162897300e228ac20a896b0b1225ba3dac73d04651ec639e8111058a04a4097823311811cf601d812f02521cf401d8265117e1ec40828127025201a470c831305c2) (ReplayFast.packedGroup 6 0x12e420581949417282c0ad8daf040a35ca505cd49040a343a425c54d00020e6c09d8885109635923afc0010ebd28262468e1e940f392c08e4a03802a106400d49ff8a9616fc2bd49fb96ca37145c449cf8a9a16fc2d9426784e2099c13989cf0a760d4c05049cf84e6099c05089fb04e6099c4e749fb84e6099c25780a093eb21a420c874c9097212c41b81e910b527ce247819493e30ab407b49ef8a9613324f6c7dd027a1fd24e7c9cf032927a6293849493cb200c19d880693c71e643d0833b0f39277603c80750f3d275e05089cf8a4e02724dac1390276098c497499d83c204e4258826f032a16fc0b8499b827204ec4eb49738cfe0734760461f8ba2096430f496f8276020c10b496b8a4a002c70f8937800e2ee249ac265125f0b94124492383a606c2490c4b3095a10ba48fc34b0692148c48dc3e103292456217851b0861243e2408e1f0a3a10ca486c1390002003413780b902e206540ec84090095242e03d80790eb1241e000854d07660e5c2078048919323243fb4905914e224c2e8883c9203000442d80c5118923fe2a58411082615da05fc0bf011923f63f787f10ab61f9247dc889067621ca0c7c18f024923e615e829691eb1da43c748f38916111a476c13b11d923c60c58ae891df062c56e48ed841a23b2222cccf199233c42228bf491db04ec6618285188923ae2c787f691d339a407d48e78b4e3cea470c1870fed236668288d1800e2e3a466c18d07523e32463c4db118d2326402807b0f1d231e145885a91872f941018c6491832304101820b1ae923066158205183122fe16381dd83ba064245dc0010572064c02481db032122e6000813b1af522de0248192916720f403d8892915f04e40e881b2915b39a426748a9800204ec15b8d7a90cf219c593828515e5219e145828715d91f3e0c38af907462bf23e4c18715d11ed6431858f10a51ec643188610b9a215a3c3c79f063e1e6a08bc2a5022d1dde402802f10f100ae014802b0ffd112628784210932112437f43f98a220fe406e477182760c2418682168ed31eac2c7879a8ecb09742ae86208eb7073c032473d88a2000a392ce1f1f2614740ca47159812122c09980e108651bde059809e8dc3058c0b381548db30b24086432b865615141a546cd88120dc419946bf8a460ccc204856c8d732424219468d889e000a329cc8f050e31822f7c28b050a35c47588d68846f08dc39e870710c108de2f7823702e61c1c40645ef8ece1c1c4124003800610ba2f1c86510ce153a2d2c6b5091204da001c0031a7d15b60018bbc8897000c225454580063c7a0ebc00303ad150e0018df68a83000c392453d8006378229ac0031c2d0c86001832088af000c71a43e380060f8a22ac0030d190fbe00188b88777000c2d24391800611521a9c0031ecd0d160018f268627000c7914311800629ba187c00306a50c160018e888533000c7424293800624ba0d5c0030db10656001854482ab000c18941378006387c28e8f930f9e151209ac24702aa183c2b682710bc612d43194133848207ea098ca6302ad01460c28928803b06843fa40038006065400e80510a6a27ba028c0511bd21d6c09985430a7a06542a08131052604d404f84651bd204dc51f89ff00122a047378735151104de09985430a7a06542a08131052604d404f84651bd204dc737800b035504de00389f50e6a283a099cde9003a22a44f6401d8266000c1878137062204d472f8653002a0de40b88de9003904ce0288299141a04cc5034299826a04c4028809f05320c441828de90362150c01383bb1f4214f42f783ed068a194a185c43f12990a660288003153a2a64099c3a508ad01460ca8051060a0c2c14c8023053616141c88395026604c409a809f1bd2194c1a2877687230654028830506160a64011829b026604c409a8021013e1e1c2a0853d0a860e4432983ef092a0dfc194843087df04dc2a181351cbe0f021c9c1870b2d0e462c2813b1ef50a667368133832a0144098813306160c1414a829901c906561f78de9032a39bc0d5800b07de06546f48e6f0f6a06ae3b88a08832b04c409a8f8107de06ac18c813b1c5e0c44185819507de0c441828de9036206ac18c813b0d7227fc4f68393063204ec1c885ee8d7313040038429141d17be09b813102661da447085ef136a00a449a45ef80aa01644cd41ab87de37a429e81ab09e613c471382410eb617bc0278a948bdf001c0278a1483570fbc6f48e6f035639bc6f486f687df000c1f78a9f098204c409a8dd5013d138e0c28e6087df000c737801d953600245014003826204d40018e6f003a027411183ef09c613b46de8a4489c700740018e6f03ce299c028853504ea3a844f843ef803a000c737813502620274111841f03ce0c2c182829700a20fbc6de8f7887df04d40988003013e079c1858305052e0144215801d1cde299c29e81330dc213dc00f808d13e2289c0c28ea8803b04d40988003013e079c18281371cde0074187809d0916092400b8541026e150c09a86cc85330c2c1828e9a803b000c00e8135026e00540ac800913e624e44fd401d826604d4228808c80070a64001801d1efe1ec2001c299000617bc00e8131026a0274123800b11662882001c299000600747bf800b1525007614c833909c5000e14c833909c6079c38a829906723dfc0018541061e)) (q (ReplayFast.packedGroup 6 0x11cc37887191daa1b543c98509010e1dc43cd8305082a23fc666452f813e152c000813b010a0224085870900d60edc61542a78002127424d87a910e6021420c84111856042a13dc3f7112a0a9c13d851701860b4408c86ad0d5e1ca437984730a5e127424d8f73114e21cc03984cf0b960dcc384427b82560fdc3ea87d70cfa1274286827b0a2a1f0c2048935881a1f042c487d0912b04ac3dd886110c6145c33e849d0a1a09ea3e5c139027617ec0528935013d1e860ea81b084ef09dc05246d38b9a03d2334c13913a50db61b68a7684ef29b417281390276092404f86691c2d019609c813b014a027c1728265049219a40328e070329086e0d081a71a8906760ce81390276086a032c139014a04ec172809f04ca09243338e2d103e01940ce821b9c5e2dea0cec139027606840d38d0e80cb1f2c05282e5027204ec04f82650492199c716881f05ae1bdc30488990c6a019442c86430c96086c44d8895106a13fc15785cf0a261e8412c819c80cb0fdc44c867d0f9604a409d827505a20a1413b8173100e3e4441a825917ca05540dd806f0da61d3c342806497cb20d444c854b00020b1c162889b0be6038c2e78a4517c938be0d18b989c5b04e40da47338a9604ec16082171c720862393c00102760adc4b780e50529067633d81290272196c39387330d563aec08d81bb033a38b23d0c13b0182031414a82bb0f4138b60aa8aa9103d2ade4308173104926564ca8203040a308a4cac99517e1256609d8ab712b204ec1018ab69c4f061c3fa4e1781720652392c34b09721c92703c0b9013d381609c83df0369380e28385030f3537fe0428460808b01140c94df78f961f0c3df89c989360cec1fd89c90da937d62c6858f114937a620780189bc32b541d68ba69bb3163c43a48d78276235a6eac80f0b1a2292285c5090a161eaa480c901018e030c3e64dbd8cfe19f445146278c4e06526cdc51904a1267e292899e9b0705242cd8b869af70b5c5144d758f4e278c3cc87910f3a166c2af8d9c9ae7002c6354d3f801631ea202c12f093610123dec51b03290dfe25c837e8397072c2548e511c591a761eb87bc85f327847298112841f083c099423f8d3a08fc17c4529862e04ec09985290a9d33c610884530121333e0f38941040e081456e4cbd8752297a5d4c1a71a35276619b83330816112a377c3a50dde0e1a35dc55f0d75271e09c8e08937b040470349b98166005a346c5550d192566678820719790ace15989bd0556271a159c2b3055e26e237ec5391751101620286fc92a7055c0b8494f92b2253c282850712a5253e4ac894f0a1a27624acc5030a12142c4ac426d858609b2250c129094101de03a8077106530a660b85c903c6005260bc1e102e12fd63d78f610e7d12862008503094109ce25e82730c6109c61388170956f2fd46148205182d25065828941164919160c38afc8bc31914331426d84da178410c48ad915a03f20fbc23d03ed2ad62c28dbb156e37642058ab49993113c21843dd87ba3c820fbc1f705f30be40fd4c1983fa07da17cc2b70e1a0be460c45db8882082c2ed4c7980420c640028c2b0a9a103c1cb4c2b80923c040254c199ed2055210dc21b05592a8652b8aa112ed179630785e503ed13362aa84cc977b1194720491b87d2246a54acf15152a0d2253fc41514fd2e3e1e783f4964f08440fb4aaf8a3613da530c465147120061e788008d9314fc701464982d62aba2d8c1d10321121e2908a60871f0cc41c78348826f121c09b45359c3e3e4c28e8f57032914a670f852905be16b43244501854607a428086c9051903ee06280fa87c700841f141b783aa16c417481b6855b0adc29a40ad80ea0ab405686a101f52be628e840903292bb6291856c9583154c79683591e7a12ac29186cd0329285e25a8a16957f16147334abd85523c8255ac58507220ca42738398955f054c18a83790d6e006420a8a8f00723d42554c2ff061206c2553c3ad0316165a552ca1f1e1e0d8c54ac52315292a8e217847903292a8627583b50762008c228844d032a2a7c2938f88953f03ac07282bb02212a7618a80050a963d5c19a40d78aaa17e409d831503f2024c15e80d7021d2a6e130824905fe086254cc2670472183a54ac333066a102422542f38122098446f42e78b0a0bca121cf5304860b9c04e4a8d816602440468f6915192a4e059842f0122023424282c1043209a41a948df91be0242546c2c104312a26184830d04312a16130809c826b122c09a8ef69503114c52b4a7d8962023209bc137086529de70f8f93052529be27484308a8710cc2a1843094d71c547ae8c08946b078413181548d1f04b428380770d1d281e2e88a3484a3094403082d7140d03f628682b501f9047616a85190239299e17f8309036d296e1748674948b080c1038c4094830c0c33a4a3f891e15b251bc4ad03291c167b28e750eb515ce0f085731e891286250831f0e0928d612c86229467190433a81130cbd23c6168811a8c3f061c478406580aa070403244a38946187a514c12907fe015c5144a2d8842143c13d4a298a323932513c0c30a2e15ba2fac1fd0c2210d42e885f5063e01ec60d4a2596922e7c21f842f176128863038f1c8eb7101c3ad4a1d830e062c57d4a1b89620652241c483086528665598b82942b07bc21385d30c75283e31b8176941b) (ReplayFast.packedGroup 6 0x66609c81990836105c60b8018833304e409d806505d609240508f550cda030429f86310a7627547c983f70c6a36f40cc825903aa2134451875304a617f424e812f049e3d340d8825b110e074c40585150fde0bdc438841110fa0fe42b7889d01aa1e9a17bc49d067615844bf424f8a7e18c445181390a9a16cc411840b10e2093c3f781490ac2351a127c40910fa102c2a58333114614fc29d8139027605c448680b303b21dc409389a3101620e4447802d0ba225020eac2590a7e18c409c813b049216642a681d5109e1d541ec85b3104a102420582f710e6093c3f881d902e1093e0e78149049e1aea1ecc1390362096c0e982f70822006217bc80d0b1a21fa12cc1390a9a103c3d085b283ab14fc31881390a9a07542ae855b04b223f40b881d903a61ff42d984090b1a219212cc1390a9a102c20885b30362096c0e987db0b1a1f9a0eac53f0c6236f409c813b049216641fb854b0a9a07543a2812f1eca1c3c388868305ee16cc204840b0666210c42083d904b2097441487e102e202cc3b843d9893a188c31085cb08ba211c281831f0e0211bc6be42f7893a04e409d81b11552096c0e987f90fc209743b286230b960864414813d19da11b466c41d5893a04e412985fd17a2351c31081a10e421c447b285bd0e8206ec0d841999b7a02842cc81391092226444b825303321fb40b881d90166004c00681bb03a6201c3b8886d0e9e207c41a855b025e3d9416982ab1bd5066612988970b320fdc2a6855d039a16f40cc85b3103e102c0a486bb10d9066638b806505d604e40d8825b03aa201c3a782f710b20b340cc42f78c86162c44d42ed8d0a1b9c03183a907b10b462ae8704854f16fc2a5827786f615da128c4cf0a1a23a2113c1391245046608c87b300b21cea08cc06100ae1d0207dc41b04ce04e406e8e83182d037620d84170031021e2a6866f02aa170403785b308160062032c7cb04ee3e4c29f83f700ca152c09c854d027618d4052809f05ca099412486670c12021c21980dd0c9a0464393867b0be603ec3e6889f106e04a428b849d1daa09642e787230e3e1a1c3d185051bfe223207dc53f07ee04e428784ff044e03ec24e849905ee094420c869f036a1d543558f61104903ee09484ff0a1e19ec29b86ff145a1aa434182511daa20cc2308073010a1e4c15a80fa84a313fc448883b08c20abc039808501f61ea2113c7d50f6e12741578ed50b9e089a06ec54d00023e3c31a864303720a9c00080eb0a9a3e3c1fb8e2d04a2106c20b88bf009603743e6888510de1d4443d88090676015c0168ace81bb0bb406e87d50f821efc3e1873b0cfa13f409789c881bb0bdc06e867d10c223ec0648a4684a30bb400080eb0a9a3e3c1fb825108320b4424e889f0faa2184412888910fe228c06483830b36321a168cdbd000203ac25187cd10b6221444e8751104221ec168859b00ae28a45e28503084d128e06e87c10f861f4439d87b3070609ee2cd8059177d09466de800105da03ac17b84a304a203743e087bf0f861f443d984fd0706166c55c89c881bb04a406e885510ee032416884fd1a790376094827b102a206406480dc8947227c3ea882504f62222153c54d00023e3c1fb84090822104c20a88ff1c5a0a9c17bc49d093621ca153cdbd00020bb407582f7113e1f54153888885ef000417680eb04a20bdc3df87c30fa21cec3d9855b067601645d942f7854e21543a6881b110e21a406480550ab62d72153c27b102a1d0406480570dd109ee09482d700c2393437484c9098a2eea128c7cd110a21bc44e82a71041046629f853b07ee152c2a6864d1142229c393850f0cfa12742f98119081210442098e2d05ed04663eb81290a96220427e8a2d1126117423089d91c5a222c5288826810f029409c813b05ca027c13282490c12199c3e582770a760fdc03280010a9a18d4320864b04f6021c2848251023203b407184f3072e3814483840d081e064c6de84a30fae218c4408a27101d128e076894f0946145c3e0858f0f5d128e09585370d122a5c5fa858f0c550946284853f0a760fdc18284090826105471682ed1b7a0bdc35681290a5e094444884a311111ab63e3873b0a0a04bc6fb4251825214bc128888f0946221a297c86b102e21a43a485051af50946094855b04a2207440d84a38a0a2722128c12905ae0944441874d0a0a015472642f78fae229c43a888b114a209c153c55b04a1046628480a5013e09941fb81190fae224c3d588a7110204a428b85030e6619f437f883d0d06128a08cc5090232145c49a82ec8233029404f82650a760fdc000854d023203042798397081a0a9c37b82f6894319ec41d88330f6e20b42e684a085ef31e408542a78f3616243d341198a9617c4000813b02321ccc6fd80e3009a187c3c74119854e046409482f70faa1f1c3db8ed50b9a089a284c49d09322242176c5170a2a1f0a08cc67b054e14dc37f86870d121a0c39881190faa3b543db411982320bb416887b10cb50a9e282850910f1021e29f853b0a96000409d808709e6038c042808908c1021e29f853b0a9600042a682a7010e17cc22e83b113b20e5a153c53f0002153422f82a907620e5a13dc64b0c82029409c813b05ca027c13282490c121f2c13b80650c6a107c3368ef704f60a9c29787890f5604a428b87a90cfa14fc29d83f70272))))) (q (q (q (ReplayFast.packedGroup 6 0x21da015c1e500561ffa0afc8890aba221a036c06d1146157c439406d8aba1584438403780ca00dc7aa404584be072a01bc04500ca057c01b82eb012a2a6422b804500ca066416482eb02be2a640aa866d006e182429f854b02760efc0368e1b02020edc332821713450efe022806503320b240af8037012a0354060860909fe199c2fd8635022201cc2a680011f1e3e4c0dc8dbd0cca172c237841109960efa237c03508de1df43c187790efe12743ba446f93962264444846f10fd127624e83f888df227c24f83f884ef2184383876e846f000411b404582be00dc30484ff0a9609dc02242cd80021412022c2cd008a00dc032846f0a011416320864301d114062a584f386e60cca267c78f0fee01d43b142cd808a057c01b860909fe019429f8139059a104411c8095140605c418481d91eaa19b4267866500cd133e2a584c50116268a262c771011a17b4033402b83ca00ac3c742cd808a00dc166806488df1044166c095002d011627f854b02be00dc30484190aee019404a8a0304c619a201bc065000200dc3208643008a03a47aa412b90161fe43c787fb0e7e1fdc404867f039e0b3409580c70a010a9e0c38afe84f721ec2c6889c83cb079401484f283cb1ce4016879a81ef061c47740458a9a000401b86411f1e04ec0af860f04da190c13384ff0cce01941758f93027218d41648155037606d47aa81b90182212c202867f01ee076c15382f71aca01140f2846f025e093c1fc838304f6207c24c881c88df1d140f4874683cb20d43a1882f1066126409783f881ef3e4c0af866709fe00dc321813b0c1e09b42a680010c823e3c20281b900ca3d5406082eb027206d413382c902aa06ec2a5863503ca077c07b82a7083a0cd417b8665077e18944de846f0e862f6c408805912050bde3a6812f05ed11be2a58335027206d409d8d65098a07a442487451082204c2378846898b152c19a874710b22054428885708df016419d8a24880b06e409d8887109a217c41c81e91ac9079613382eb0592055403781e4854f177c332403780ca00dc7aa81998a9a0354262403782be183c13384ff0cce17ec03282eb1f2614fc2a580010c6a00dc0ac8405033222bc0c9802700921064207857b1aea18cc09585cb099e226c4528881111621d433f850b08dd066601b81990816103c15344f380561d2a153c1590031066627f8037080a0a9c20c8067800200be0cc804d00cd00ae015802f0e7d0a9e31a806502be13fc3078037080a0004026815904ce3e4c29f854b0af60a9c2828633056a14342e5865b0e5a1b742678f550cda3c3427981270eee142443e858b0ffd14262c789e50e05133e45680c11ea910160ac80fd8822105400c40378a9a000401b864b1f1e057c307826709fe17ec03284050812104420a8f5501820c3c0dd80fd008e076400c40fd9f260fdc0c9850505ea04ac153867b0a1a03f440388030ffa11be28a89c881fb287401480fd0c890a9e0c982a7111503f601480fd0d4a1a1403183cf0b16221a202c00111760134165cdc9038337d423740f78026028201bc4ff000200dc20c841101ed066600080491b9100de27f8001006e102420780f780923724000804900cf064c6ea81931bea1624405403782be13fc2fd8037082a028400687ef0fda1f9c3f487e50f1a19fc28a850b0256272201bc0651eaa030403282eb02be199c27f8e2d1eaa19b4050860f04ce14fc1fb8139027618d400c80b3033205540b882a10ab2189410e8461059610140c9802701ee1a8c35286dd0d0a019c3a7874d0e92126c01b406780ce073c0e0882281ef03dc07e88b2880b1ce43ce87a70f2201642cd8704833300641338f930a7e00040dd816d03b21dc431980470332172c09782f7054e19ec28288ad0a1a133c0148729100e1ff428a84048a0b1e3c4f18a1c854f226c40782a710e913fe0af806509fe03ec30744ff812a1322279c54b0a9a1ff46ec85e28993106c20b801682bf0194175853b13aa057c18884c9082e128c06e44c980ca0bac29d89d50622057c18681390a9a06c42d9840b0946006205ac0b50142098404844c581a61932251c26f002d11be4058589101d0c4620d825885eb1d3c39f874d0e920a9e19d8a1c82bf01940af8f5483331d4c3ab858b0e7d057e29d806513aa066417585bf0272152c2a6815f081210442d989230af5057e29d806513aa066417585bf04b200040af817f02aa0b1445b417f83a207644e7840b13fd057e4bb80c10a7601944ea8199051a0bac2df82590c6a386c0af80d501a60c442a5853b13aa16fc14685cb05d6096409c813b04920fdc0dd8309014225bc17a81110d9a01cc04282a7025e093c0bf8449805a1f3a17ac37b08390a9e3a287430e8e052e151814a82ff05fc403424f908621f4429824f105d05fe40588090ffe201433f84fd0891057e29d806513aa066414685cb05d6057c0bf428d8a7e18bc153417f8b7e030412c85590b320fdc31a828d02fe23d445684cf00561cbc2dc875282ff03042df85590b3214fc31a81bb05ea055418782a7059618bc2f3894f0cb61cbc39887110d4e11bc07e802b02fe1cfa237c7a71eca1ce20afc00102be1904074428d914a22042c6880e82970b340a581e90d8237cc14641d58a6214cc0ea43d9907a23ac41742f7908a221c42a8831049f19fc0eac2cd0a01) (q (ReplayFast.packedGroup 6 0x93c2ad87728297213c430814b10750fe601b852705d6019c17b854d0b66275423f83af80d6065218ec07103be0d4a17bc1390f410afe29f83b884ef00040aa830f077a03a2033c037012e019a116c13902762b24565822d15b109b61758527095e13fc303891f13d1093e13b87070eda052c3b5406780ce005a11bc54b027602342f8821c83ab10342098396824b08b44b140679eaa047c0338037012e0754045812504da153400082990a4e12b40ca8411072e105c2a5813b032600ac11b85b3059a19e42f983d90916124c2998ccf08c235944414237806e149c7aa811f012e04e40d881d306a507561d781250a9a07540878a790871075601b809700ce04941d78527095a065420b826d0532104423a86350182047c1de80d3033204443328e7903aa199c11b41d59b7a0f442a68001072e04e433c81b509260afc4258405063a093c17b83f909521db43b581d50edd0ebe092826d00ce00dc04b854d00020a6429384ad032a10441cb854b0c8217cc1d780d51c6229ea1d7c1930a9a000414c83970a9600ac04583af066e01dc07b8ae315c20e8c3ff43af8856384a18ec1c3039e1d02092c001006e149c25681950822012c02482c5004e09b4033809707a2105c14c84750a96153431a83bf032206ec0e881250b66030408080d501a6066433c824f05ee3b9c24584931346212c18e8511070613f41d784df0dea1b8a136c267006e149c25681950c0e0dec318401d832604e456a81e5003a2c52033c037012e149c09c806704ce09b43b884ad032a0d4c1bd817084db00dc03380971eaa099c01b826d1441019e0338f54846f0da44f44067806e025c2a680010532149c25681950822105c09c813b023e019c039835306f622d413481ab02e2012c54481d30b962a042d989e9098a17ec0698237057e272c3b18775005a1cda15fc54d0b66141441242378ebe08dc4e581e5101908de3af8237139616dc4514067806e000429384ad032a104420b8771057e012c71982cd00cd14160c98889101a228c43f8755005a166c0f2426d8276179c1368199011901de28280770f2513fe303867888eb026c01b4473932a357473d8cb880cb04ec10e877d0f061dac3b987850ef2173c19d89951ab900de03280371ea911be2e2857687fb258430e43f38fee05cc41540a98c5219a201bc0370a12065405c80a886db1f640ca422b8bee1992054c22b07e60db405443d1825e0f421f9c22b069602a21e8c12d0e6d02a628480a9006e01941f986670a1602821dec2c9033108ae01b8509032a02e403282eb006e02a409c813b01420924333822b077a0ff42ac83d100e61dc42e243fd806e170a1e8c03701521424032813902760bac05082490bf6199c304822b077a11bc0da8e1f032a0ff4239889907a212fc47d84591842069c5a443d180ca028409c80a902760bac1248609006e1424333822b077a11bc0da85cb032a152c25985f107a2190c11b44738b9617ec01b8509032a125c2a5861d008a1c643be87790de21454239847506761dcc25985f10ef61904210877e88df04ec54485c487fb20940228766877b08ac09c80a90276019417580a10492182401b8509032a152c1de821d07fa237a1dec065014204e4054813b05d609243048dbd045617ec49d80c1006e14242a586350b9613fc2f882cd0c82190c164821700e638741de846e89ff04e409d82eb049218240ca854b07fb12cc297422b827202a409d806505d602841248609127600dc28481950a9600041fe85f7072211642f9865d09660ee4166822b02aa238c29743fd827202a409d806505d602841248667036a18242fd893b1c3e19b401b8509032a125c28b84b3012214c41fe8533110620744478d650b3613fc102820717f114ce09c81b50a6622243bc881b0ba201e427f81a7169914ce09d8d6512b2265429984ff088208145fc453382760f5c1e686cb16d90ff66de883510761dac41988311072097c096851507fa1a3c3c980d5106e13ee27d8a2c8a6315cc00a837d03c6383a28bc065014204e4054813b05d60924304854b0a2e14be2bb86688a2f01940508139015204ec1758249006e199c4f5801a80ef141403b876a8a1704e409d8d968a1314b40324507827225ac6a540bb82420652054c0a9006e019429680bb032914066678ade856320ec3b587f710661e4c158868089ff04ec6168d77040633f224ec1a10b3e2e9205ac29f027204ec05a87eb11222074447855d11823adc65640b5827204ec2228c0311821b2c0ad81a10fb902a60548307006e019427f8665033214b4086819501422a6405a84b3136a006a054c5010142098424e830d006e019431a84ff0152169c53440a98a56065400d84b3060e199424b830d0322099c12580a90fee20ec3c987df107a20cc41c82b10aba141a054c267060e199418681910496396c282801500e23d5401380c10a1202a434a8def13e21ea43d387ab0b9e182a284c7810ec6162c3c244ff806e0194280852b032a0284130849d04ce152c27f450180ca14047aa45078a0e1b4a07ac26704961e7c44988910a1a173c07a4505921627743bd4501814208e401b806504ce04840ca849d061a0c042a581390a9a06c433c85b30b920df42be44ff8bee127e259801a893b098c050426b827609aa22bc30903650efe17f897883cb061c58141cb8b1a) (ReplayFast.packedGroup 6 0x94c0f482fd0ae220443598767043a046c04180c30f2105fe42f88150b36215207fc0ff006d01be01b806f01ff099c510406f81fe00dc03681b700ce049c07a803f04da152c2bb806b02fe01bc0d5811984d6027207fc03700da06dc033812701ea0d2401f854b0a9a0bfc184830702320b0c160864d09fe15dc4a9817f01fe10543de84b1003503fe000854d072e013402180ff034e1fd440d83d714390466183803700da06dc033812701ea01ac01f854b0356046425786330af609b6006809c82330c1c184854b0aee254c0bf806e81eb12b420c819480df04e410d813b102a27b40f48cbe80db0004033803f006e152c09d806d00de06dc07a82df0c8613fc14a8309060e0adc15d804d04da358c2bb895302fe04640d38a9682330464055881084db0004026813b04d903d6000813b01ea0134515826d824e00ac5658ad7158e1e5c56240f5800204ec15d87d3052a043c180804b11ae106c0ca84ab0d2101be0db8067006e077409d841508220b7c27f829511fe0064184830712a501b60008067006e153409d806d00de0e6c0ed87bd082a049c5af80f5173101be036806f0692019c01b80430322049c20a825d836e07760ca81db896202720d5c811106201843db419181ea2d7a036c13b000201bc2a683970692010c03682df052901b601f80670a9600041848307057a0aec026801d005601c4515853f013a00342bd8e5b0c6601b407fcdaf19221e5c67b406f807e019c07f8309057606ac03740ff806e019c01f813b052a0c0418188d701fe06440d58067007e01bc042809c8323000401f80930122043c0d5800f009503fe256800108ca1534086806f08220d1472c81950a82245407f80bf024d03fe5af8bbf0e6a2f12037c001009a358c093802b15a900fe01b806f007e03c62568419033102fe007809c80d71ee44228061102500fe033806b003600fc0c88668808704ec021406b832601bc0358037010f12c40cc403f832601bc035854b006e00fc2bb84af033100fe0c9806f00d6076c01f85c4808735940ce881a807f064c03780870a9600dc03588bf036e065425784b1007e12ac11b80770bee010c4a780bf092e1564013806703ba22ec15085a701e220c43db882f107a146425040f18a960ccc09d80f101fe2fbc6088205183503c63b9879901e221aa07fc78701fe1a7c35186ab0d0609743e3881d1106215c0308519018623c212ec31f140e21fa127c13903462dfa0e8c8710b3621a2037c03700de12c425680168323098c04e417f80da23f2043c13905d2096a037c087117e0b1c03781d10b6215342d9829302fe0642115c1a316c9084e0d18b8883a301bc04388bf006e152c29281d10aee0efc27f41d1806e14940ca837b00df019c09c806f03b205c41318f3680df021c16381930032005401b80010a4a01bc0ca8411009202cc08640ab82722e140d18bcc810f064c00081b7032a021c20988e3029d021e0db8195006e04e42a683bf010e06ac204825b0b6613fc09c88ff003207642334087832606dc1df819507ee009c033803700020124162819103760c340ec81d1010e13fc39982130a960a7c2f980ab04560974127887f105e157408c425d9b7a1f4445187531072229409482d704ba018c1578fa8849f152c2f98ded023215742c488a6823304ec5cb8b71040a2f3a055c54b0be6046405581a70457208c4138589103102ae14f8019053202aa043c001032606dc02482c5032207440ec830d010e0652109c7f30fce16243f741ab806e12b40d541b78a4a00da0d5c037082206662928194824f04643e1874d00aa206a07cc7bb0e8e015440a40f597a61e5c5b940ab827204ec418815f141633da037c0670002190c32080ea80cf02ac0c9854d000203d403380370a4e02ac0a58415072e10641a4853f145601bc2a58f5509da035424a80970cce0b3413681268157019c01b8527075e009c07a806f00ce00dc293854b0002153429f8497095612bc25884ad066a3d5406080d5011a047c23f82f7033201340ed8353035601dc1668679129e16cc2e4855901f202ac3ba87830eb21dac3bd85f50ee503e634a869b1bde1c8c07c87930f52281c3cf41999eaa00dc255854b095a0cd407a893b057d03d67aa80370a4e019c207819500de13bc0cc406f81ea00dc293806700de103c0a581950a9a010408a819988fa1b2207ac0370a4e019c037840f029601a407a819509620d4c25784ab1eaa152c00080e9057a0c3c134822a81eb00dc293806700de103c0a5819509563d541488431096212bc24b82990a962bb409c80010a9a18d432681990be20bac0db830f046e11fc23e80770cf20fb42d38399008603d46018a9703422d2c2ce8b4681eb21ac44782b3106622442ad80f482970654258831c80df3d5403380370a4e152c000854d073601bc0cc864d05d6025c0a581950832105420d83110692275427f88bb0916049e2bb83530cd209a404585f307b2049c29981c110f1052e0338f5500de0bac17b80370a4e025c2a6864d0a7e11fc33c85b303c60d4c0a5830e80df019c1758037012e3d54293806f0836078c1a98277029705bc2e4406f9eaa0b341de806705d60bdc01b86430a9a00041cd85270b66275427f85fb08fe124c0ca841907f20444332806f0b9601cc01b80971eaa030423a863504ee084c202814b1396))) (q (q (ReplayFast.packedGroup 6 0x104440d81270692061c5b9832d16d903163a087f50a960004025881909e61122031ce2d008f19bc11380370a4a065409c854d008e16cc4e784170836128c60b404780ce00dc2928195005200fc33389b50cde000409d85a7081e10241f0804b1d1a0274137804702aa02cc32e816d005639240b780f7143a018c32582b7018a002456382031595018e03380011c9200fc031416f8ff21fd405e822c82db00a415d810b09da0f22023c03f0002012c0148309008e030e0888a81021d011e1848067136a027401f8001006e00a409d86351c920a54059804680c71f243da806303821f02031c0c30ed1011e015830904de0004025854b0276085c0b68efb0bee10ac09587c9120209ec3c480c90f2900a601f80370a9600042a6813b0052018c0c88073043a06cc0de85250cce060c0ca830d03be07840bf80470b660a6420483df00560ccc0b787f70f9e20ba0c1c1b30306018a0dec06303a606cc0c1c02900ce00dc0de85250cde060c0ca41bd8cce00a20d9c0630052019c01b84b1036506e63fb876300f220120c8c0630052019c33389b51e6e00dc014866700c626d42928191007e019c0ed817e80d701ac48285cd107505fe000854d032a0a340bf85c10612074c0ef85b305321024334804b00dd06ce33389b5013906ae2558a7c8323019c0db8063005200fc01b866f0cce266c0ee80010a9a060c184830d0b82074c0ef828d0b66011c14c84090cd200ac33280b3152e2b0c07b80bc8307266c79b817f82720a340b841498cf619f44534063836e00dc03184ad053200a401f81390a9a065420884170b662aa433281c10ffe2d1443e406b8ba62412031c067006e018c12e806b060605f4014406b805200dc03584b102920bfc0db819502fb006406e8258829300a40a4815f8cde05520a4c0b700d701ac031c35b006d010e606800b184500a601b8e1100c600dc0148523007e0004021804b081e0654258806b80ce0272031c13b029201ac544806280d700dc01f8029008601ac0a4815f0532152c1998067027200042a6808b012612c422e842b1c9205f4326866505d2115a0bec13902760b6c22b8294818b1edc3fb8793106e03143e4415f9ed600ac14c854b0666148c09d821d02be118c03b84b1032a05bc702882f0f9e23220b7c13b199e25041058af682bf04ec10e802b15be2b7466788e0829301ac01b80290086148c01f806703ba103c206802b003a01b408cc7f501ff208c041c58d103101b609c81a703462b22035c03700d600a414c854b008601b42078017081a020c29f839f006e124c05981b912ee042a05fc1a1195d02f63d780550e7d020e035803700520a642a5806d081e005c137813902e20c24037c0b3022101b62918299032a12ac25784b1002e077c7b5846f12a60c1c13480bd022101ae01b80290a460a6400c8353081e286a031c13905d206ca021c067006e00a4291840903b900a6716803f00ce04ec03680c100d6010c04187f50f66206c409874102520b5428c83ff038e046c35886ab0d0a018c0148791013a01bc40882ab049a3b045098a05040a27f2041c06b00da019c01f808304ea03fc09e4083800204f40a480e307e60274037c2c104d5010e035806d12760004033803f006e01bc07580e3036e130407a83490086020c05f813c810704ec409881503d2204410e82c1043209a40418352817f03d41a48139029202fc13b823307162e02078c1a3174d02fe3fc8173107d01be033806d00d60304147806f0496099c05f811901e103fe07f8dc5033902fe13a806b017e04f40bc40bf80de099c035806d00ce00fc0a487f50f66206c40980bf104a27b415585190cfa09bc2b887668293067410280fe81e3019c01f881110621edc41487f7107604f409482d50a3206f433e8e2b0d56060c760406f80d601b40608067007e04e446b830f03be078c03780f101fe04f41028839106220a46c187de827b04e41158b7281ff04e41098bd281e31fd43d9881b102620443ee882302520b5428c824d055625cc355811a80df04ec5b3819d13da2042035c06d1276019c01b812700d6010c1a481b701e901ae033806b00da000409d806f04ea07a407181ab043a2a24160826b04320404134894280df01bc0bc40bf807e1fd40dd81c503920c3c3ee882302de383a037c06700d6049c036893b007e00dc09c81a705a601bc05f87c30f5e06f407f87ad029234d41e78d2901e20d2207fc03f00ce1ebc093803703be0c3c125826704de09a43ea875d035619f409684a905563974341899f0c8617ec76a87d6817f069c033806b024e01b401f8061100602fc07f830f04ce09b42a581390fd215e40a4815f1a8903fe0d38127027204ec0ef8a890fd206ac0a4813d195d02fe033854b0836078c2e3830f04ce05bc05f857c80df03fc3dd406d80ce01bc0368f2b024d03fe030885480db00fc09d817f00da019c01f819101fe0a443fa87b31036204c28c817c844b0b04706417d85aa04a41528139050a2d445a789f7023608940be8f38852304e414281a316a109de0a4814281ff20540d1813913f501be03780ff007e04ec0bfcb67033a389a07fc06d00de03fc033803f032205fc13b880302e6206a13bcdbd04ee1f44451880b109a208c094851905aa094c15281bd1f4909de09d859b0fea1ecc4128813054a0724094851905aa) (ReplayFast.packedGroup 6 0x20aa182c0290276087c476830510aa13e427b851b121e21641a08cb8860b0bf4014813b043e30cc4638cba831f08d423d818f013d0bf609d80290272344c0038b9c85f33d6c27b42ef882e0652176caa309c210c216fc2df0ced072e2c1839507be072a16dc489058d0b560d381a317010b4e2cc81a314310b362c1839707320f7c14842c788a210ba15fc2bf050a0a2c6af42bf98ba0a1c64242b588a210b2153c18b054d0abe1af82af065d0ace1af8331055f102479042ab933e137207ec55501f90a9628d852307290a8626a8427086a0cdc1ce80f2851b02cc67841ff891607fa137c365099508261f2828d0bd2387c247826f1e7a2904104429f9796001c6a14295800e32aa137c28d07ca160c2d9826f14b50a462708194851f0a2c1438c5a851b0f94146858306920e542738693095a0da40ca425184a22bd2146c3e507760d242088365078109ee1a48e1f091e0c1213bcd19000e2e8a137c5250d2509b66fc806684d708440fc42699a46135468c425d9e1a0d244a389b8849b0904126425983be005a128c007158d034605989b90036077c0b8830104d20344045424d9e860fac4c7424b84220daa061c211018508b60118454845700a46f84213886a0daa0f4c3a51df9079625887bc83c712bc20a87bc82331b840a940c5818a04620eec00b186d076e1458ea483ab013c61c41cb87ce06520e4ce230bb6163c1e941c7978e001c6a041c5800e342a0e0c1c11ae2136c6b041c189ae13646b441bd86ca3bb20ddcf191dc506de2a3834d084d06ce01f8018835312c472f41998a462af41f8419189263c520c1c187078d05fe0c58cbc82df15442bf40f182de03c45be416f8342069c68e416d87461b1c1918435069e0be20aec61302ba3ab20afc49316261bdc059852b031d053e0d485a08257091c052411d88a21b9208ccf1506ca2af451f41138a3e28ca07fc49909f503f60108ab481eb0d8454e406b886a01aa06bc2b504a103161b28a948187116c06b40bf8dfa2be2041c553154901b628e838c80cf15444d44063857a178202ac4b3060900fe0c981d9029d00de2578194805b105419a83b8805300dc01680290a7212bc2a584ab0bee17c432e84ad0a7e12c401f85770afa34ec0f0815f13d500fe1a982690cd100b601f80670002020c036802d00aa031420d841700960d2405f87af1006015c39f405581ea00b601b819900da020c0168029007e019c01b854b027200042a6813b0c6a14ec02a80630cce36d4554866f0362096412480fd08220e5c0258a0306d20dcc1bd82731ec6030c059802b1c921dc414a85f7085604ac30f87cf12021e6a061c0c3005103f629d80550cde00b40be40bf80122872041c02d006e020c14c85231bd20652041c037017e020c292805580aa00b401f819501fa04e40da8118810700b40db808281eb104c06240bf817e00b401b8525032a19bc208817c817f00b405f80c5836e065205fc03f0a9a00042cc8067027204ec1fb80dd0cce16cc3378db515520bdc0d88249009606ec05e87af10061cfc3ff87f90a320bb411682d50d6200ac08d80c1021d02f60c382ee80ab00b401b854d033601b402a85250b66020e06e819480ab00dc0cc806d00aa00b401f80fd000215341cb88d30a9613cc00e406d805a00dc291819500da00da02ac19b005a019c01b80550a4a0654031806d853237a2031c54d0b66106c0934055834e00fc01b8139000215340d080550a46146c2a08d3500c61234027850680ab015401f8067032a061c3d780bd00c2103c401402d806e1494016406380aa04e40d08d351a52061c1e78802808f3aac09e402d80c6011c01b8465027200042a6802d08aa1504260806d0106068c2148b82810710a45e2406d8002115401b8465027210a45594055834e04e405f402d80ce018c0ca803f008e00dc2a58001005a0a64207840900960ccc00e80bd034e062c0f2401d833604f400e806d031a1ffc1d483ad174100b602a806700c6066c0ca803f008e00dc0008083069e03d42088127009604f400e806d0b36200c4fa802d10ed00765df88cd0039020e02a806700c60654014803f008e00dc23280c501fe1634041819b024e018420a87c081ff00dc2328067007e00a40238063032a0154062819b01fe049c20a81ca81ff011c0338063032a04f401b8029007e01542328187018b0d242a587af0ffa200c030859b177e2ed406284150e7e03fc5d3833513de10d42128bc481ff0d4438240c58a960ccc20187fe80ab019c031819b032a00fc02380370a9604e40008055018a03fc2b9840d08360ccc1a48127009604f40c387ff100637840d1823281ff152c00087d1101621f407f8299081e0ccc02584490ea503fe4438061010503160cd86bd0826105440581270107061c09e4055805200fc0ca8063008e019c01b854b027200042a684550a8201542098af9082210541d88349092a044c2518017016605c43038771134501562a580010a9a0e5c14c840f081a0ccc02587d110161d4c43e8055005a01b46f04063807e019c01b80010a9a018c062854109ce065404181d51045020e000854d0a821fd407f881b15f2020a07fc1950f6600042a683c3072e104420a8741024e005c3ad80990d16204c355811c818b00dc292803f00c61fd40238067032a031420a841b01fd03163fa80c50d7a)) (q (ReplayFast.packedGroup 6 0x144c480879509fa1d1c0e7867f025e0fdc2c687fb058a04340878085004e10c442b8e4f18da10dc63740479eaa000c14280290276087c02b810b019208d40ca83df1c0a205420780f9008d03260858003050a00a409d821f0a9604e427a810910b6065425884b7097a216442b886108423d544808795044a03242fb85d1038d042e001828500ae00a409d821f027200042a685390a4614742958f3510b2216c4808795031e0f9c1cc81b5102a04fc2108857010a117c1da810a827f04e4169813e831f00a409d821f00060a1402b851d10b63cd402a818f118e13644d2418f80ae3cd402a80290276087c00182850a3a216c0038bc109ae31ba0bdc19507da12c425d834a829714740bd4109805200042a6853b09ea3e3a064c82b0f6e032441b40578006015c1428057005201b60018139050e2d8c0038c5880af05cc014813b043e00042a6885500da0e5c1cd8057102a063c0dc817b076604240a541b980da0676000854d0a3e0e6a0bdc02909ea08d40ca410982f6387c000854d072e0ecc20a841102120bd20c7c1e5076610540c987470ff6042602c80bc80af1534000806d07360e5c014813b043e21540b98139155216c43fd8001005204ec10f8487118a147c17484f505ee08d43a383ef00ae02f2036c029061e0004014813b043e3d54462885502e6216c03684b10a4a3b440ca8109102a01840c786730cee181c1808303033a0e0c42988ff082a10444a98018833b04e416a8bbe831f12c40ca854d0b66267406e41098a4a00044628855005204e40da85a914b60ba42cc885f0c0e0bdc1138861033a1d1a036c18f005204ec10f885510b210cc42d8e1f02120cec42881731eaa02941328001118a04e4304886100da06d4554800f03ae05442cc874710be06763f1805705a101b60c78173005204ec10f885510b210cc42d8e1f02120cec42884bb00aa153440a81a300da16cc33882ee831f05cc7aa80a504ca04ec09c892e80db00a409d821f034201b20b9c0291eaa02c604f8ed1013901b65af8bbf118e2f5202ac02909f2000c09d821f0272270442d82851341000e01480010a9a02c418680030336067402a83970b66104c28f8195031e13d202ac003033a0c3405880290002147403684f5031e0b32020c1b9033605cc3af885700f220aa001c30d016200a409d821f0002153402080550a36000c1cb81e3095e0fbc13c41e3808200a409d821f061a015400080b10a9a000c1cb834510a2146c43081e30f7a0fbc20988ff0326217c3fd855b030e32fa0f1c30d00aa00a428d847b09e9000e014813b043e010418680550a3613d421588570a96000c40a80b1027201b414c8e0510a621440ca831f08ee186c6824055805204ec10f8041102a0c34058805503c6147470284f505f606520f1c0290276087c020885910aa0d040f1427983261fec0c38a8a83c70c3402a872505fa04ec74c8c5c8297064c3fd4055805204ec10f804110b2205418680b10a9600042a688610a3e263436885a909ea0e5c70f885510be10bc02a88510aee0cec2ad8d5880830cb418680b105fa00a42a580010a9a04ec28f84f506be10ac001828f06c20e5c1a28349057e010452d82ed08f2181c18e88ff06a20d4a020c2fd02760c34014851f09ea152c1af842b00060a3c1b08001016215341cb88f3103a0a2c13c8b53024e10540a581e30082079441287910d021d9a1b0c0290a3e13d4215806d131a0a6440c881d063e205a1afc30d0052147c27a82fd027204ec2178535057e0a2c1af431d805204ec1f7886703262e6a186c2fd005204ec10f830d10b60a2c014813b061a02c42a68001073604e4623898d063a2082186c02901621534000839b131a0c34058830505fa00a409d821f027220541b084d91a1606845ca4361861a00a409d821f102a04e4623831d83422d4a186c0b10a9a00041cd82fd005204e409d832d0c6e0a2c6238187131a2d4c0d088271d961fd2182c0010a9a150a058c2fd005204ec10f830506c20c741ad830d0d7202c44638c5c816310c425580290162246c4ed430d860a0d6c18e836105fa00a409d821f02720c3442d82bf06da0f841b4436d82760bf418e830d060a0d6c1b6829910de00a410f885b06e60f0c2a5856d032a0a3c255888d063e0e121b6c361027600a410f830506b6216c15f83731f260db21b9c30506b60c741b082fd005204ec10f81390a4610cc186885b057e0fa41b4c19d036a20821adc02912110c761b08029027635541ad890f09ee0dca182c029060a13e41ad838d00160c721adc02909f204ec10f8c5f06b6070442d431d85fa00a409d821f061a216c15f83491c3e12b41b489f2860b0c1417e80290276087c18e843106c20dcc1bd885510b6136c1c18c5d10a6243c02a8348871b0bf4014813b043e04e44638c4686f710c421a80290276377c15f437382761ad46aa4361863a0bf4014813b043e04e41b088c7001634221b0c13902760d7e0058c4686b70bf409d828b18bd0d4e17e813b0516318a1a6c0290cbd0c1618282fd005204ec10f8c5b1aa20c3c463432d805223b2186c4d509b63182182c305063a0c3417e80290276087c463832c865f002c15f432d827204ec623800b15223172186c2fd005204ec10f854b18be0a2c42d81c10e7a332460a821d061a359a18ec029061f147c27b430d8416) (ReplayFast.packedGroup 6 0x4ec02080e501d60aec0254041808a012400880030052152c000854d0276027c28d853d00de06542f8821d00ae0274021807701b611fc23d84f1072e129402082e11336006a020c13b043a0102021c011069204e402140458092000c2a5813b008a01ac06a806d0be2024454288de80df146c51b406d8006011403580d50a7a027a035c06b0006011408180490052152c000813b01d6111c29682eb032a11fc0448a9902aa237c2598259000601ac00080eb0052111c296819508fe04ec02480450a96022454c849f11bd01ae0018045020600a409d80d300970a5c16c809c808b000c014808b008a0654035810b1152048c025406b800600045734045811a022c0398139027606ac22c8045153636e2022c13b151214e40088029027215342fd8a1705ca0ab41308677043237ec55485b30b9215643af804500d90126014806f016a000c00080491d1603a2024c06b05860c2401480110a9a3b2c03780b10cee000c02481950cea02fc06a85fb092e02d409c81b108fe16cc30780950cbe17242e58559010a1d7c26783fd156d02fe05a80030052000474580e2816314b428f80b0816b00a409d88f88163000c01480010276039407582c9052d02a616c89d680df00a417f866280d700a4331404980520124331406380220672025c51b013d01261a6813b000604e400082c9057a038c07485210c4d00ae05080a90a15004601580490022012c29184af1ba60652025c01104ce00ac024809f01421824285402b80220a640158a0c8093000403580970006012c07280e3002212f403180010a460654204840f00921034056404b802212f40358523032a102420680030096041416282c90595012e00884bd00d6148c0ca840f0812000403781b3009501ae00884bd01620654015c0c900560aec03540b1800600a4000840d0812103c00c80b11d1600fc70d82ca81630004204840f009200642068011000600a409c80ad0cc60bfc18482bd04e2044c07440ad83260b2a035c0030002048428e80e48057000c014813b02423614064401180560044001802900aa047c473405780d604344194055805202c2015c0b9005500460088055135a00aa02ac54b002215dc0158029017219a4131809d0142011e23f844680570044001802b024206542078017012e025408f802902c100ae008802b00ae03240ca840f01f20062015c0110006152c000802b0192038c0ca840d081e15dc00c8011027205c43348309121a01ba015c0110052152c09c813b0056148c0ca840d081e15dc00c8171005f0c0c1848296805700a4000813b014a0b6414b82bb05720af414988e70812103c017401188160a4c14c8003018200a40008497097612cc4908ec9013e047c023805504c6266c00885fb07a2239c05a802b11321e0c44880ff017e038406a80491c06046c3d48dfd015a20ea015c003053212ec02a89d10d92125c259809f1d92098c008811f133617ec01488e7016a011c490854b0272000409d8117021202fc070804906fa05c40ec8771023600ac2fb883300ee140208bcdbd096612ec00180010a9a034c06a8399094a046c4478857103a1dec40281c3059e045a08dc4b30976125c014854b02720df40b883090ee217dc330806b0082021205acdbd07a2000c09d8073011a237c06a85cb01fe13443be87810efe1dec05a873681ff36f444c88911146227c3aa80b5880e03fa02ac003053212ec04f811f1d9212cc014854b027204ec05a82610492015410b8219011a3a2c044410b805204ec15b8296816b0a6400184bb013e047c023892109660304014854b027602442fb810b01a60a5c15c88e706ee02d4158410b80060a6425d809f023e00a4473810a821b01ac48285cf1121042e2a584b30bee12ec0488921092e36f42bc810b06ee02d4408883302721114601815b0939042e3f187eb0fde1d843ee87df038604b412b82cf054601e47b741098816000c0148139000203a445c80e500ae0c24295817106fa065207cc40f0945032600180010a3a14ac075404180821d7c40e8079102102163af84d100db2adc4064057805204ec1808307052d015616182c1046d000e0b98f550006015c023c0291319000e02a804700ae000c0368007021101b6014813b043e04e440a80f90342069c2078c5302960f9c182885b032a313c25884b700d9000e0238057000600a409d821f02722d8c5a88287102a068c5af83e707be052c0ca830510b612c425b8b5b00db2164210885680ab011c02b80290276087c09c800106b6021403688c510b62054094851305ae01545ac8b6302362d444fb84d5098e1aac0d18c6f16be3cd435c80c902f60a645ab83f7081e103442886d50e8e217c1aa870480ab0214014813b043e01b440a805701f2068420780551e6a05ea036c029008e01b2042c04700ae00a409c813b036a021406482bf00160426001802902722682064c3e907c205ea042c139036a015c2d58029155204ec10f885f010a00a409d821f00ae011c1e18853081205ec79a8055070e269a042c0290b12198c431404780ae000c014813b043e152c09c82850216011c1ad817b10b6103c205840910a20ccc4298f5512021e5406480f91552043404284311462215a064c0290276087c0018285008e015c1ad885b021605ec207840d10be102c2a584090666214c7aa8001118a)))) (q (q (ReplayFast.packedGroup 6 0x2c05ccbdf18fe320205bc4511bce10bc24284f6816b01ac2aa80b5001602a463d40b580d202ac035406f808a02d435b839d00de0e2205acac1012102360348045188a02344e281dc8163155405440af879a0fd2056cead06ae11941638bd681570f145578cc8811b023461d406980da01a2054cf1506ca1afc1a440a1958234fa04bc44f06b100b601683c480d701ac624800716a901be0c38a0f0b2d01ae035806918ad01ae0378097008a01ac62c809f138a312a035c0a100de025c022806300d6024426a809f18fa37347c281fd17be084c213406b808a024426a8f85013e2f7c0358c5d084e01842b1406b89aa3e1404f8bdf00d6154413582110d8e09d421a89ab0c7502961a584651c7502864c28c30813f11b471d409b8346168a04bc045012a37944c240958b22313a048c00b190902362d281dc80df01bc043c087008901be037804500da32541d188e51dfa320a044c3a5068501d63858c4a80df011403a806f010f013c63a406f808a01b4621806f0e363272037cc5700de0c5c042c00b190501de0058c8080eb01140368c750b223232037c00118ae159c4d78c9880db013c022406b8e363202034c00716c1019638d8c5480c73c1c0224061886a00d202bc09d1e96028202ac00101663904121809d09221c72022cc391dea0112006c0010aaa0c54059800508b60cdc739809105820032026c36315a5012e1b28040809300e44dc404780020c542aa821104d6116c04982bb066e003400240439372010c7864045934e3132020c9b91e1a0104021c1df04c605c2020c0011c123904714848f01a100ae000802a807f000418d81350866153c01ec51f0c8e13da01bc433041e302433382f8806b07f41b5402f88a22a4a016c48108ee155422782af032900ae2a88e62805300047044027879e2d3a00ec46d1d59006e0048b4e8023172c4b28011186e256c49f8ae912b6003c5a78601187100560ca891b0d3100460088027002a30e4532854880330f5476640159e0e256a008cae912b60eb42e58965002230fc30f8a5e8023000410480251c11003e0008e6a801b00f4087400380d2058c00a400180360004264800d003614ec014867705d6000a006c0010036004409c854d0b660ba40d881d31405000e02a8001803600442a6800d0822104c20a8019000216cc174822680030004008802b0036003420a853f04f6104c208853b027206d4093803507de064c05e88030f5e1fd43fe880b1b3603c41a8802c8003006c0068411082a00640088001005614fc13d8413016614ec00180290a96153409d833507620edc0c98a9f09e210ac4f780a5043a05442d98127008a02f436587f6801b006c2a584f3005602dc00e8001002215341cb80b3001a003c01780358056006c29d800300520004339867705be091407580a5091613c2017c011000600a409c80010a9a04ec2d98aa905d20a5c12d80e31c360442006c001002215341cb801b083a003401785b305d205f2017c54b0af6004409c803501e200bc44388690fd2157c10d80aa805f00d42a5857b00220d2401780370fca1eb41a88061005900de09c81b500220d2401b87bf03a201845c3815b008900de1a8855f005a01843e84035827206d42a5857b00220d2440d8823102e1f742af802f846200bc6d383cf1b3900be1eb83d51b21007600080110a9a0e5c00d80030a9604e420b80dd08360ccc60b85bf036a00fc0938e1b003900b61278bb48057025c001811f012a004400d853b000600a409c854d02c219dc07d83110b662aa40d8825b03a605f42088e1b0cc602b200dc003003600ac01680a5017202ea016c01b04ca000c00080b9012a065428f80eb01ca00bc70c401d817a00743fa402b810e006e01a8267005600bc0018001003612bc01b81950a4e039470c89d68037006c01a813904ce00ac01781710aea00b401582dd013d00b6015802f006a099c00d801700e200442a680030052152c000813b052e042c18982bb1d72013404f80e107360ee4016804102420e42017c029027600ba00dc01b006a12e40ca802b04ce01240088015008618c43198a0906fe02a4014854b000204ec14b810b06120aec15c85f91ac60ca4026404386f200d425c819500c600ac014813b0086000418482bb057222f46b1402b8006000402380eb006a099c0908195097212bc0154047806a099c01b80470a42065425c802a808f00d404f80378a3600da022c01116e604f45b68b6b079a206a021c0a9052d010613384b50082065423084830c5d010600184b5032a13942304035806a010c0238239000601040908195013612fc01482e30cee004409c854d06fa011461485b2808b0bdc0a88014806b010402180030242026c02382390bf6065424b8011008a01240a4813b0966012c10e87330b9600d4334855900ca0ff43be87790ee61e1402b875880cb052400888890f52226443988a700af145428689c88097010c02082e300960bdc00b404b8022010c020802905c6000c09086770a9a16cc00d80110086010404d8e1f008a01242a585f300ca011c11c85fb000604840ca849705c6030409c813b146a078460b80170ab201c40138105009611cc12b89e3015e01d435089f0809700445ed8831107620b412f83fb12fd011e0208029088d010e02080030052048405080470329010600180290002) (q (ReplayFast.packedGroup 6 0x91c1408057033602cc5f48075853a05e2032c0630056009c022866700de1caa031c027008a018c032807480c7018c013802b0036011411f80a318ba0e8c0c38a43148e18d476f82230d8e0c8c76683891dae07b421b843b0a220fec10085690b2d019600d80a30055018e015801b014630da015c027083e018c032802b18ea11b40438c6d0851021e013806300ca021c015c045003600ac0488ca1008a13541c583411c7502462368091013e31a46d482f11db210d40fe836b17d102462368da91cfe10fc71d8be91c86327a015c045009e00aa037c3cd14722524210838a80c7009c022806318d601bc03ac0df1b7d01be0368c8280c7009c022806318ea013c4e28c7680d70f541fa406982d629642bf836f1e7a1544539857a80cb009c20f8045186a310c6df81d519e900fe245803e80c300245a94041830e00f67758176804f009c77a801a806b05ac527402b80122d82013c045186a30ec0138c35074e011200dc045003600d462c802b007a010462a8c590ca218e2020c0b118960fd41e78b50807b006c01a804100de313a015c045003600ac62480751e0e3122015c01b008a00d4020803d189200ac625861718b100ae62c8c51005616bc62a403d8036313c020801b18a230c401a8c59007a315401b85b5188d00f600d8041186231240258044806b006c02080351862061c0308c5502ee09d4099803c80c3061c04b8c53078e2d4201ac01b006a3124022807500c6312201ecddd188d00d600d8c51008230c4022803518920c542a9822b18a6061c51e8a5c806b011404a80d500c9006e034803d008a018401a809100d6006c05b8c3d1926325c631820509aa07b44e6822317c62ef4214409180c200d40358091003602de0ad800b18ba3a3c6404091808200f433380b6806b01a40308045006a0344069855501b6024426a8f47086a0cbc4cb40db800e2d4a068c0b100690186020804500c2034413f8133056e0d1a00dc01b186d0346099866704ea3aac06840d3812e3794068cc37187e03260d180b9879a0d9a05bcc3d135e3242050c425070e0e7476d406980d601a469f406f89160c3c219406980de01ac034803d006a077478b800b02b600bc05c406f808200d42278ef680d700d40c8804080d3018469f803700810186020803d009b02dc126403d807a00d4020804500c201bc026809080c3154c18a822b00d201340304069987e068c1b3800b07863c3c61b403d806a01040508085091600f201ac0d10192010401a8c3518e2316c0ad893917ba057c6b94035808201a403580c9008a034c06e80db006903760228f070121034e20f804519ea36fa068c0c90082034461a8c7102b6249413f40d180820324034806b008a034406984d5026609d431e40d3992e327c21e824d1e663212068c0c900d20104035804501a2034c26a8f8504fe07f41088dcd17c5034e05b809081a3107c6228cf500223e145eb821104d609d431d864f1446109a064c06b00d2107c0208045019230d46368c7701ba316c0688c73040a27340f68bdd04462ef471d40d181a231da015c6250056034a06ec0bb1ae5036e32b83f481a33d1c21a89e10c9e18e2064c06900d6010402280d50c7e03242d780d081ab05b4022402b805616b458940d39626124c4b640d18c2e3202064c71b193d02ee120849315a615ac2944027986e009c766403d807a10ca035c04100d2379403540359e2e1c2c3638f0317be10d401a8dcc816f124c12085e50a5100060008abe816b0004761409780022952046c001178502160008f1a80ff0004763407b8002380203cc0011c290016000800480ef00042a7404b830e012a035c045186a01ac61e83a30e36310403b88e5186d01de0008011062e37c461f85b7029e2d3a035c0450e3605b4620406980d2001c5ad406980d235cc0228041074607fa01bc48b006d01a609b804080c3061c6e8822e809706041364041808a01040308c4f009631644e08c571c4a027c625406180820184618806b008a01a40558c5518a2315c62c80b717b2082c328855680d3013c62b40618082315c0358ac106b2312c21a80611b52313a030c04100d60d6421a8379186204742668bd918aa082c2ec861111620cfa025c04100da315a020c06b008a01a40208ca11886012c6338061192a056c49c8be700ee323426a84271c7610d423280b3001a0bcc7204077988632540ad8c6712722f9c16d808480c33284633804500ee156404b8c9d040a0de41ac811d086a2f9c2ec835704a601fc25481248097011403480411942310c035804b193a018464a815b18fe2f9c05b8c8d014a0212030c04500c201de0378c8c80c3154c39e8be704160de41ac84350bb2184436781428097011465085550156323427c84d500de011c64a8be702b63d1c21a814303fa01ec03c85f70bf209cc36c88f6808301a4020808d00d6011405a80bb0096024426a80610192056c079839d00ee27342eb8bdf069e11b4211833081932f8c63e8f9d19250186064814300c23d1a064c15b013e31f205fc043017d012e05a804500d601a402080bb0096029464f81bb17d102961b280a48177155405882a1012102d6035804100d20114560809100df1b0c7a34041811a01ac034806f016a02ec6448c8b02b6175c1a78c7f17c2010469f40bf9c52390429380d08177169405b8f1702b6) (ReplayFast.packedGroup 6 0x4140a240c1862e01e458780ad024501a603980e10072014c02280c1062e331c03c8afd0bf601a44c589d10c6226246738655086a17c43278aa681a3004c674407380a60c5c01c804500f203840398d1719522c3c4c48d370aa2048a039c053062e00e4022807901c203046638afd00e60c2c5f94073862e011403c8afd198e01cc4c487a503160eb42cb803381ae00ca060c053062e00e4022807901c2030455d80f2818303840298039008a030419c8abb01a103ce594816515c5038602985a51b0234c402985a50072011467180691b460c5c03c85a512262ce2029c05301e61694070410986ca169478a8199069103ce07980538036014a079c10900a60d94079834882673b8476b41098072014c00685a5062e01e457f8b11018a15541538967002e2b92029c0531dfa0e8c02940f580f20032013c251004e2d02079c3c31a19014e0298de5012103c61d480f281db0e9407940c185e2016e0fe82130ca9014e01c80530026003418b807908d238dc58940538072014c0068f07062e01e423485a51a42013c134838880a7016c0298f0719a21e94051c04f19a5014e18b80791e0e028c1d4818d021200c4686805301e22eb2051cb2b009e1e94596401395a6247412380131e85016e006803980b603d41b280c1062e0d2c1a48465000a00942dd852306ca0acc19883f1007206a448d405b8146016c0768d0900b6028c4d940ed80b6028c77a8cba80b7261c099805b01461f145c0405b814603d414287c502f207bc32a805b020a10d406580ed1ce504ce05187c51a2d04b63e28ca88247244c69940f58b4a028c07a8d311ac216941428de3177503d605185a50f8a3582051c0a3037a048a051c5a5025a2e540e285a502460d941a4812d015203042aa8ac11ad60f0c05185a51ada35bc07a804f0bdd04b60918365015215542d2812d050a371c5698cf31b8a36b2096c123015215542d287c519561e5c6a041299a36053454341278132387a091c1230252049c2d281c11b7d049e09481230f8a06fc09385a5025a0a240998b831b8e2f22099c289025f136c02e412d8b4a0a7a02ec38b00ba033a094c129037e169413b4129824606fc2d28d530b4a1e946c44123837e048c2d289bf04ee049e2498982823f047c5b34123837e048a092c24300060552091cf070b4a013c6c34105820a32a201ac16f0069048677785fe81eb3a7c07a411f800e328a08dc08d132230c208cc20d1b81045e55d8aca82271e945bc411195762b6a087c10b1889043655d8af282170a146e04109830a3b7c1118a86820b080c603410395762c7a07fcb811bca2db207dc4db03b503e60aa81ad023102260448ac881eb055c0a9822302b20572078c04f175503ae0278b7681d3073435d40378e2a00da072c1291c99038e0278cde81c3379475f40df809e33ca016c02d084d03760278c2481ab267c32640d391960032068cd7900f62ca201dc327064a109401d8426816f373c0cf8e1c8077143c27e849b080200ea056cf3d06de26e44a38f0c80931adc1bc804880c70c540998063000902ae05f8004814b0c6400240a1929a2bea04ac02101ea0f8a048c00716d1021e5b5820916e50156007805480eb062c74b4055801637947988209000e01545b9406d800e2b2a032c4e91bcd01861d8806080c7090414140619e5e14942a24055817a3742016c435079500ae1028e86804f10fc4bd401b86ca3c541a4846507860282006c00d004e0c5400d8045050200fc0cd802d00c2018c68d823f0502066c48e8159048e00ac558805515e5018e11f802d014602b411f8c6080c3028c6228c3b012a30da016c0a30502066c3338a5d186e02e461f402b92d201d4068400d80c60114015800d18ce3284143802d09aa02da016c063001a319c621801b191a019401580ab004d0036016801b00c60114015800d00c2021c056806d01220294068406d815a01b426a8287016f3884079406d80da3212056cc6918ba2e3c5a94087883e30cc6228c41041a33d450a4061801a00ac031802d0036009c04380ad01a20184052809080c3018463240ad810e02b402b8c8f014a322a056c05718c101860688061014b08141438d1b13f207aa030c06118b9027e0ac8ab0810f30cc6228c41187608343248c3d02f2066c0ab8223015900360158063005a006c0228027010e027c00680d11c7611b44be8c5c813f021c0158063004e00340558c610ca63ddc5f04087805a00ac0228c37188a027c01380ab187500b60318027005a310c63380b1193a0814043801a805b006c03180450056009c01680b701a6005c05280d081a7107c0158063188a33d4620820d1d4902de0138555016d03465f4896918d102de0548026805b00ac0318027003600b405b84710ca631846e28c8a816f006c013802b00c600b410f8c3b18663114620848908d60b6c1068a1f0c5a08745eb8c3d148a1bb2016c02d191e1e946304095971e2d3a015c02700360114031802b009e310c6418c67012a326404b8064812b20045b0409191860bc2036c98b016636a421a88de8057018c00d806d1886319c0c3802b1886319c00d802704de019200bc36506923c540598017151a123c207844a810f0bc462140658d8a3272031c1f70035015e2288a8c8057259c5f34027804e30d401589270035009e0328063004e00ac00d823f1296))) (q (q (ReplayFast.packedGroup 6 0x3c4a68af4814700e40518b6f014f003c15383c6814700e40518bed196e10fc007894d15ed028e01a80a3001e05945a0810315b9028e5b48ccb034e1f1461a8e0b127500d601a8f2d149a0f6c36b409d80de00e40468039001e015404c8ca315ea2544618409987ba0d94062834b0692148c4e3832b071d01be0108cd700de331404c80211e062fc204ccbf119ae331421f8cd5001e0282037c02100de33544d88b6a80df00840348cb916d6042c61b83c712ee0ed450e4069804201bc0344075800e329a037c5a500dd01a603a8cc300d230cc4c88b6680eb026401c809d014602ac0078075014e2ea45b7407596822fac03a8adc814f136414480cd014d02ae3e2809c814f264456340a3813a042c5bc409d80d2311408c8b4e813301a40108ce1186e26445b54069804201a41c0801719c2335c26a8f2516d501f65f5843f194901a6010806901a2047c5258287175236dc5b2406f997233845d48b6a80d300e466a4065862a2a3a010c169004201943c586de80cb257c0518069001e033c0378f5d00ca02ac7ae823d14ea02bc004809d03fa2b1c5a08b4f014e03bc03e4065813216142748a6f1e5e019406a823d14ea1c4c2f681971c520882037c0ab00d2033c065806f0192279c2c284e91e5e39e424282aa819308346e080b916cd01be067800f019201bc4f340cb89160a040738487025501be1068dc100de2d9c4fe8ac7169e1be40778b7106a223940bc863d064a140c1d581a509a6110c07280ca8193032453740cf801e13ac21880c9886a00244a68ac6817b10d44a640af847a07ec0cb823b053501be6e08b4080d305a44ab802100d201bc3c5893080df028c0378281123a059c123806914ce0c84530812a8147008436f406f804201a41e6806f19a20fd40514069804201a40578cc712ba08f436b8ce5127a252c6738b2717e502be01080690dbe02ac18c823d015e2a3c1418ece815f252c13e406980d202bc65d800d001604b2057c0af023902e63e28b4e815f00240078b4f017a24a2034c009011a2db2032c0551e5100860b48069015e07dc010811c80af38a44f48e40807f2d940358cb480430084032806901560f340f3803f00fe19240048ac702fe2dc201fc68d001a00fc75180b900ae2ffc0278bfc81731a3405c85d5009e340205cc5d51a0501a6010806912b9019603280b9015f002405740b980ca00844ae40af81922d92032c065004201a4400804f0172066c1408b7680d3192467285b701b62db2032c0210b0e19240328ce319da0f34400817f071601a467a4065815e192418a80cf050e1b6c03240cf99d633ec1e6817f07162c1c03c8cf4815f0c542aa8d8a80cb0c5403280af19ce251407a4065815e2bf2010c0f301560084660808d0f8a30fa010c0ab0c92008409180ab00ca03f43d280e080cb0004067402181561924091806501ae161407b8021076a045207bc0d701ee2dc4580810383160f1a07bc5b701b602f452f8929073a25dc5a740d7819e008405a40cf81c20a1c5d480bd02ed0196032812301560c5419c80cf0b0a035c081813104ea0a1409a813717ee03dc0828bd6826f16141038441036e362a09acc3b054e33b4082c97512ed040e67c8b050316297c494839d12ee3102067c1050245019609180cf020601940708287175205dc00780bc819f02ac32480ce8263370c07b8176819f048c0678021076a129c082c10501c20a1c5d48dc31681038667d80e116f104166818ba916e9033e09180cf17ee2fec07b85b7125204145eb8aa117fd033e05580cf0b0a3cbc2748a6f00c20a94155860d0cd604c2067c315026a370c1438285019e311209acb051a0604ce0c5808e822b36ec08a84e70a922762091c0f3023b00245b341058ca2164a081c11d06ea0dc40ca8291090a0ad2079c1f7015503861eb898081b70f5c7cc40d780420ed46dd8399055224aa068c319019f008c54740c19e62329a055c00b1e510266245820f086501ce2aa802c80e30614099406d94a2033a034c07f15a10176142805c80a71f1400640458702079c02940398072004c00b89b28073004c00b8cbb1a12005c18b8039008a01e40098103002f1694009801700d2006c4cc4069802e004c18b88d100d201e40f4806c80d3005c009803901b5005e01c800d00d22b041b280130b4a0c5c00b8d0b0152155468881bb0156300200bc07f06ca004c2d280c506960d242aa8523078601cc04c8a3b035e005c4c580f9061201c472f80a71a1a2bdc592891715bd02662d283f100ee0aa2039cd0d164101a618b8039001a01e400980691a0a07a45844069862e01e47838cb715762c6a009c05300261bac6f2801380d22b0402985a500e6338c6548ce5018a1554673801717e61104103801314e233a200bc5a5018a155400b407380d200e4029804500e6030418b807901a202a42aa8099180e06ec69b40999e2a0d942d28abd0692148c1f88185035e262c07c830906ba397c04c8ede81a3169457180c50376155459d40c180a600e4022806906ca0c5c03c825c80ef0d9412e40738b4a0c5c69880c50aaa01e46d282a7026501a602980730dd601a2039cde500d300e40298045062e01cc03480c1195201dc18b8079161e06145c083c70bd61602060c0d1062e01e40098abb167901a601c8053008a0c5c0348d17195201e458781850182) (ReplayFast.packedGroup 6 0x27340588b748027001c0098b6704de001c5bc8b75002e2db44a2808d169d005e0038b75050e135450a4013804a00040038b6500262dcc5ba804d01062ddc5b886130242026a009c00716ea2de41048b6d000e135418b8dcb1d4a2b1c1458079169d001e0008013052a009c0048001000e329c00b8ca9041232bc081800f15e9005e6538381002e329c027804d1965008603d8020804f001c0008cb50012329c0138ca90412046c6574027801200040038027194d0096023807b018500861358b2704220b6414d82bb0126022c22c891b024d004e00085a5001201d2001c4d5139900060fb80011dea047477a800302263bd4001801316da0004010866701d5004e0018ef50109000e0048001800600040098cb90f4a3382009c0390002000c0098cc316ce0824660801f0231004e0098039004a0824543822302ae1bec53383211c51009601c8209000600045bc8cff011a043a009c0030002006401c82090f4a33fa001c025002600a40298b91000600043018d551abe317415f812e804b00a4009804a8007000400980291aae00ec0298d55000600a400980011abe13540128d4f01da2c74080805a804b2e4403f8b1d00d6356c05981af131603e4184803e8007357c6ab8d5509aa13e415f821f10ba357c6aa84d517223c946ad8005016606bc4c5802500060554083805b831239ca029c08d0002004c01482bf001e3a8458e403f813e250a01dc001002600a46ab8d5f182600ec0298d55007e135418a805b00f22c7202dc1851c4601cc6ae4053801e012e55d8b1c8077004c0148c130002355c6af8c5d09b20afc10f803b1aaa13e40258f8500e6353a025c21d08e6270a01dc4e3001e2c72014c7a50002004c4b48c2715762cdc059807d01021b146d04013802600a4000803b173a2e4c2d289c5172900ee0078116805300a401ac00f007100a601c801304122aec0c18b2280271e940098001062e1f145b180790221004e0098001005200d43d285a5041236ac0b28c2f011a326c142805b03dd00d63d282091b1a003c59f8071123236c41378c2e80532ea400787c5021a007e01180288003000477a8cb916ce00e40078af70412040c6604011870200e2000c01f0022000466a80e30cce007c0088b6b000233544d88cda803f0004008803500a6007c5d88baf119600342768a57199210d45cf897b0c062b3a00fcbaf1196003400f804f030e2ee40258b9f028a07f4101806708b62d2200fcbb3030e007c5da8097173e1b1c1d18ef9028a10d45a481fd1b9e2aec567401f830e05fc52f8acf0746007c01d4053802200d43628bb6807701945cf4035806a29640cd8a5c806b00d40008011007601740298603009e061c4aa8d9880bb00ec01a80010022363c30180d2807700040088035007601a4037805d001a061c0a281fd04063b7c11181f104ea02dc33380dc80bb135c02e406f812a232c037800c812b26c46bf4069800200d44658068807702546bc8aad155618d40c38145119e07f4101800d183a373c21a803a812b061c1e38d93012e36543cb806980fe003201ac00100222aec5978187009e255459a4001802200040078afb06322a3c0118951186d00060088035001e0004467809100d100d6008800f06322a3c01188cb15de01c464040118026004401a8085811a02e201ac2090022021401a800f0132025404e87c516ba25c4562409995762b32008c0850026169410480110132029c67740118132028417380950f8a0042050c029004602843e28989186902863e28c40813308240078095013202764678abb15e102663e2809c812b003c048c58509de25dc0118a52810b169404c80388103085475c407d8166262c092406f830e24641d18abb1dbe088c1c481f1098209d40378a5f18423874599406f9662387460f406995762bba01ec185007900fe30a8d4e8033166400c85a500422dac0378074804f271465a4019804e02046718599003200fc034804d01bd009e2cc8069010201f43758147062e02140038b41087e109c01384d701e90216042809100fb16640348081010a025418b806f194a01f45b283d51d6225ec006807915e902562cc801903ee32a2042c59900d20424040c5990032023402a808500de2d946558c3117d601f40d3842702f2031c13a8db3010101be2cc806e810b1664034803f0b0a0f74042809500aa02845b281b5034e32b457a85990b86064c2db818b136d02862cc809900d1027630f83c6807f00fc5b7806f052900fe050806f007e027400381a31d322d3a050c06f007e292404eccb5186226445b2403f80de0274050803f1492001c30a8b688143006c034409d80de027404686ea813b0234654404d81760132037c019047a3b4c531870d03e607d2034c021018201bc00c80690042335411f80e280df008400c8b6b034e01546cf8ca680d3008466b8ce117e201a4662843f142200845f88cd700d2331421f8ce100de3d6461b406f8042335c0348cc506322fc421f8079014101a60108cd719c22fc40348cd509aa27340398cdc80d300846708b6b034e023474c8c36803301bc2d28021013a33145b58cb900d2028c00c8cd4814716945b5822d021630da04ec06f0b4a00845b58cb917e201a401085a5013a26c466a409d8b4a13a45508cc9186e175466e406f80de00e40348055013a028c6528cab00fa)) (q (ReplayFast.packedGroup 6 0x541ce8d07119600cc1c94017802e006448c802c802f000400b400b803200741c080010016010c68a400b80020074016838100fe003401e8c051196002c031801a807b00140008d2709ae00b40e48073002500e60008b0d1bca2bea00ec01d00aa264c00ec01d0002008200ec001194e0234625801d1196341a00ec00f007a2c3200bc0390035002e00b800b1a59005e00c8d07000e00f4586804f003a009c00b80791895010e0028d27004200bc2b28c4a802f24b400340058032005c00280070002169448c80410035001600080170b4a001c01c8d07180a010c00288cb1895010e2d28001002e00ee01c8d070076001a01cc041000d005e00080168013002401f4037830e00dc4dd402b919600ac01c8c52807f3bd4001403b8bba004a002c31b000a114c73c80d91ce500e60178b14806300bc5854027807632d4018803f004e00e403b8c0e807f010c0134039804e350c0dd80b10025009e6a18027181e348c01c894b1a5d00e66918d43004e303c21f8044804f348c65a8047004e00e401f86ef004100e601f80391a5d011e0248d4318b2011c013c0271631011e01f802111b6011a024c03f004200bc58c86ef008d00fe00b803f1a5d009e0138030808f011c009821103f209d475040458b4a0112023cd2f0b4a350c21e8046804f16946a18655006a16946a1843f181e10f40098435042209ac59382d9004d011e69780458caa350a01fccb5007e023462c4043807e01fc62c403f800616946a181bf004208240c18d4c80771694018c0171a5d00b60008ca6805301044658d04804b01140104023806205d402c80028037006468340138046352400b8d2b0b4a08246a080210026009400d8d1e804b169426186c68027008c6a480171a56082401080131e0e347a009c0171a56008c6a48365016a004c12e4023802e34ac0118d41005200940df80208053315465880291a5601ec58b8185006d00a634e8002804b000c1e3818b001e2c5a011c5a5002e34aa010c023008e32a40108d17004a00b469280211a2e00a46038d370882082c6d48d390bb2109430884650482183a016c0211a2e00a4603803f0042345c01d80431a66008468b8029180e1104538802c8087008468b8029180e287c23280251dc634da01fc20b0077009469b40218042011c32a843d1a6e10d421f824b180d00de1e38002805f007403c402d809a34e2011c0231a6100a60148ca90042061c0bb827506ca010c0fd402981060082012c0030aaa00240548d2480471694010c0171a490076000831706320064001803f000200640018315062e186400080190006001c0c38ecd00be05d200bc0090007000c5be801717020e8c1c3832307860d3c19e834916fd000e0108b83002e2e040118b8d09aa000c2aa801c8047005c0118003012e2dfc18a8017170200845c18b870466277c014807916a1000e00b802f00062dfc011c0211706006c5c04017801e2b2400b8b7b000e0294011805116a1005e012803d000d000e5c080211706000c5a1802d171a135400b803716a1005e19c801700422e0c2e584290452119421a8e410166018c179403780422e0c18a80f100f22b22016c33900062d0c00b8667067200845c18b81170e08cc4ef802d16a1000e0108b8306722e047ce891100062e2c5a88b8d0cce08cc016c31500f200a200ec021005a2e0a00bc02117062e2c5bf8017170a0074111803700420ddc02b4037817e02d200bcb8b00422e0c00b8b7d006e2dfc18b836f015a01e40078b511dda2e0201bc021145e2e0a00bc6b706f2005c4dc80b314fd00be0008659000d00860108006804b003c564402180422e34012892d16a100960128b8b005e13ac2198465030e18141118049171239e401d80370289012601784eb086611940108b8d004a2e2c3028223086210d42da8f49006f30645bd402f805e2d4401b8b7d00fe2b240248b89170200844558b8c809300dc3468b7c806f00bc5a88b81063601e4044402f970200bc5bd8037051a2d0c0248b7d00422e3426d85a516fe2804749838b07420cf4192828b02f2110c03640498d1a00de0108b8d170203ec5c4402f80422e342f58006804b0094564818b00422e34535808f16f50096010800f0636039c03c830e8043169400c8001000e2dfc02489330d1a00840128b8b006e2dec017803a804b000400c85a516fe0124499868d0042013c5c0402189d200945378f2f00c211340e580208093000400c85911702003c53780bd1591011e0238b808017002c49b4047807200fe0048d24807724645a140299a1a2b22013cdcf0126041c14d402589d2039a010c5850a4a0aaa00fc01f007100666f28006802f0c540248004802b116c0618a83008d004e1b283491e2a0fa446e8014800f0004003801316de169446a40138002001c46a800700022d9402a80390026001c0008b6500aa03fc02680ea80270ce40038b7900262da400b8019010e18545b64017800e004c5bc833900022d9400b802116da021c0d180251a362d9a012c001000e2d9419c80871bb609aa010c0070026005c5bc800116ca1354010812916cd0086003800116ca09ac13a80211b6e2dca010c0071b9600845634017800e2de419c800116ca005c5b680870d2e007c5a74017800e2de426a800716d2375c5ba4013800e2de419c801300322d040438b6d09aa) (ReplayFast.packedGroup 3 0x32000400380410006003400a800b11b200c40178133004e0244012400380060084020800900220012001c009000a08240c3800f1232000c1e3802b181609bc009400f808200240028209006d0036020800d003e002a006c01b1196005c575800f0019006e0058017006a2c2200bc18b002e0eb40a283230b2a050412a80e8802f061c1e3803e802b00a4624400b80120016000800b007200640168185000a345400e83a500460e1a002c0050032000400a80271a4e007426a800b1b9600e200ac019000200ec31a8019005a00040058039030a172c00b8c051c7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28078 : (runProg 6 (evenMask 217) (s28078,get4 s28078 0) p28078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h71 h73 h75 h82 h85 h110 h115 h118 h121 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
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
  have good : Claims4 f s28078 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z4336,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1312,(R Z6119 u71 71),Z1312,Z1312⟩,⟨(R u48 Z2041 48),Z7216,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187)⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4614,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u21 Z1481 21),Z6414,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2226,Z7458,Z2226,Z2226⟩,Z3331⟩,⟨⟨Z702,Z4926,Z702,Z702⟩,⟨(R u96 Z1644 96),(R Z6953 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2352 48),(R Z7564 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3760⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5243,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1871,(R Z7099 u71 71),Z1871,Z1871⟩,⟨(R u113 Z2718 113),Z7741,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4402,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1359 u82 82),Z6182,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2084,Z7261,Z2084,Z2084⟩,Z3077⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4702,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1519,Z6534,Z1519,Z1519⟩,⟨(R u48 Z2253 48),Z7488,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3452⟩,⟨⟨(R u75 Z763 75),Z5068,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6985,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2431 112),Z7595,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3862⟩,⟨⟨(R u21 Z1160 21),Z5290,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1929,(R Z7129 u71 71),Z1929,Z1929⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7795,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4166⟩⟩,⟨⟨⟨Z288,Z4474,Z288,Z288⟩,⟨(R u75 Z1402 75),Z6310,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2146,(R Z7408 u82 82),Z2146,Z2146⟩,(R u127 Z3134 127)⟩,⟨⟨Z618,Z4769,Z618,Z618⟩,⟨(R u96 Z1557 96),Z6646,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,(R Z7518 u82 82),Z2295,Z2295⟩,Z3563⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5141,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u3 Z1783 3),(R (R Z7039 u71 71) u82 82),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2483 112),Z7615,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3994⟩,⟨⟨(R u32 Z1209 32),Z5577,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7151 u71 71),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2876,Z4218⟩⟩,⟨⟨⟨Z320,Z4542,Z320,Z320⟩,⟨(R u96 Z1440 96),(R Z6362 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2185 u110 110),Z7437,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z660,Z4817,Z660,Z660⟩,⟨(R u96 Z1603 96),Z6907,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,(R Z7538 u82 82),Z2332,Z2332⟩,Z3658⟩,⟨⟨(R Z1015 u4 4),Z5185,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1846,(R Z7080 u71 71),Z1846,Z1846⟩,⟨Z2648,Z7705,Z2648,Z2648⟩,Z4058⟩,⟨⟨(R u96 Z1245 96),Z5951,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2009,Z7195,Z2009,Z2009⟩,Z2985,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4350,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1321,(R Z6134 u71 71),Z1321,Z1321⟩,⟨(R u112 Z2058 112),Z7220,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u127 Z3032 127)⟩,⟨⟨Z504,Z4638,Z504,Z504⟩,⟨Z1485,Z6422,Z1485,Z1485⟩,⟨(R u75 Z2230 75),Z7468,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3339⟩,⟨⟨Z718,Z5007,Z718,Z718⟩,⟨(R u96 Z1649 96),Z6960,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2362 48),Z7580,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3764⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5259,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7104 u71 71),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u54 Z2748 54),Z7753,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z4122⟩⟩,⟨⟨⟨Z261,Z4422,Z261,Z261⟩,⟨Z1369,Z6202,Z1369,Z1369⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7275,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3086⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z4733,(R (R Z586 u4 4) u11 11),(R (R Z586 u4 4) u11 11)⟩,⟨(R u32 Z1523 32),Z6562,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),(R Z7493 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3458⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5083,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,Z6993,Z1749,Z1749⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7601,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3874⟩,⟨⟨Z1167,Z5304,Z1167,Z1167⟩,⟨(R u54 Z1934 54),(R Z7134 u71 71),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u127 Z2822 127),Z7819,(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z4178⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4490,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1408,Z6318,Z1408,Z1408⟩,⟨Z2159,Z7413,Z2159,Z2159⟩,(R u127 Z3146 127)⟩,⟨⟨Z634,Z4775,Z634,Z634⟩,⟨(R u96 Z1561 96),(R Z6888 u71 71),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2304,(R Z7524 u82 82),Z2304,Z2304⟩,Z3591⟩,⟨⟨Z941,Z5145,Z941,Z941⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7044 u71 71),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2509 113),Z7627,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z4010⟩,⟨⟨(R u32 Z1216 32),Z5658,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1981,(R Z7156 u71 71),Z1981,Z1981⟩,(R (R Z2892 u118 118) u128 128),Z4228⟩⟩,⟨⟨⟨(R u68 Z391 68),Z4558,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1450 96),(R Z6367 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2197,Z7443,Z2197,Z2197⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z669 u73 73),Z4906,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z6932 u82 82),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨Z2338,(R Z7544 u82 82),Z2338,Z2338⟩,Z3688⟩,⟨⟨Z1024,Z5212,Z1024,Z1024⟩,⟨(R u68 Z1851 68),(R (R Z7085 u71 71) u82 82),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z7711,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4068⟩,⟨⟨Z1255,(R Z6045 u82 82),Z1255,Z1255⟩,⟨Z2020,Z7201,Z2020,Z2020⟩,Z2989,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4370,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1343,(R Z6158 u71 71),Z1343,Z1343⟩,⟨(R u112 Z2067 112),Z7238,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3052⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4662,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1508,Z6437,Z1508,Z1508⟩,⟨(R u75 Z2234 75),Z7475,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3397⟩,⟨⟨(R Z723 u110 110),Z5060,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u96 Z1655 96),Z6964,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),Z7585,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3829⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5263,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1906,(R Z7119 u71 71),Z1906,Z1906⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z7770,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z4134⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4438,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R Z1383 u11 11),Z6221,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7398 u82 82),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z591 u4 4),Z4740,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1533 32),Z6586,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),(R Z7498 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3464⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5103,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1760 u66 66),Z7003,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2466 48),Z7605,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3878⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z5325,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z1951,(R Z7138 u71 71),Z1951,Z1951⟩,⟨(R u127 Z2833 127),Z7850,(R u127 Z2833 127),(R u127 Z2833 127)⟩,Z4196⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4514,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1419 32),Z6342,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2171,Z7417,Z2171,Z2171⟩,(R u54 Z3163 54)⟩,⟨⟨Z646,Z4799,Z646,Z646⟩,⟨(R u32 Z1575 32),(R Z6894 u71 71),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2310,(R Z7529 u82 82),Z2310,Z2310⟩,Z3616⟩,⟨⟨Z967,Z5160,Z967,Z967⟩,⟨Z1821,(R Z7069 u71 71),Z1821,Z1821⟩,⟨(R u113 Z2550 113),Z7689,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4030⟩,⟨⟨(R u96 Z1229 96),Z5733,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1991,(R Z7161 u71 71),Z1991,Z1991⟩,Z2962,Z4238⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4574,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1457 96),(R Z6385 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2211 u11 11),Z7447,(R Z2211 u11 11),(R Z2211 u11 11)⟩,(R u127 Z3254 127)⟩,⟨⟨Z677,Z4912,Z677,Z677⟩,⟨(R u32 Z1629 32),Z6942,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2342 u110 110),(R Z7549 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3716⟩,⟨⟨(R Z1037 u82 82),Z5219,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1856,(R (R Z7089 u71 71) u82 82),Z1856,Z1856⟩,⟨Z2672,Z7717,Z2672,Z2672⟩,Z4080⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6066,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2027 u71 71),(R Z7206 u82 82),(R Z2027 u71 71),(R Z2027 u71 71)⟩,(R Z2993 u121 121),Z4302⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4386,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R Z1355 u82 82),Z6174,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u112 Z2074 112),Z7242,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3060⟩,⟨⟨(R u75 Z548 75),Z4682,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1515,Z6494,Z1515,Z1515⟩,⟨(R u48 Z2243 48),Z7484,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3436⟩,⟨⟨(R Z747 u11 11),Z5064,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6970,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2410 48),Z7590,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3858⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5272,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1922,(R Z7124 u71 71),Z1922,Z1922⟩,⟨Z2787,Z7780,Z2787,Z2787⟩,Z4150⟩⟩,⟨⟨⟨Z277,Z4454,Z277,Z277⟩,⟨(R u75 Z1396 75),(R Z6294 u82 82),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2140,(R Z7403 u82 82),Z2140,Z2140⟩,(R (R (R (R Z3126 u53 53) u57 57) u63 63) u189 189)⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4757,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1547 96),Z6613,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),(R Z7513 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3514⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5110,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,Z7009,Z1765,Z1765⟩,⟨(R u112 Z2473 112),Z7610,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3978⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z5436,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7143 u71 71),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u54 Z2852 54),Z4206⟩⟩,⟨⟨⟨Z310,Z4530,Z310,Z310⟩,⟨(R u32 Z1426 32),(R Z6351 u82 82),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2178,Z7422,Z2178,Z2178⟩,(R u54 Z3176 54)⟩,⟨⟨Z653,Z4805,Z653,Z653⟩,⟨(R u96 Z1599 96),(R Z6899 u71 71),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2314,(R Z7533 u82 82),Z2314,Z2314⟩,Z3620⟩,⟨⟨Z989,Z5176,Z989,Z989⟩,⟨(R Z1840 u4 4),(R Z7074 u71 71),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2628,Z7699,Z2628,Z2628⟩,Z4050⟩,⟨⟨(R u96 Z1238 96),Z5800,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2001,Z7189,Z2001,Z2001⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z4248⟩⟩,⟨⟨⟨Z475,Z4594,Z475,Z475⟩,⟨(R u21 Z1475 21),Z6405,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2218,Z7453,Z2218,Z2218⟩,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z693,Z4921,Z693,Z693⟩,⟨(R u32 Z1637 32),(R Z6949 u82 82),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R Z2346 u110 110),(R Z7554 u82 82),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3737⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5231,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u68 Z1860 68),(R (R Z7094 u71 71) u82 82),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2676 u115 115),Z7733,(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z4090⟩,⟨⟨(R (R Z1305 u73 73) u121 121),(R (R Z6113 u71 71) u82 82),(R (R Z1305 u73 73) u121 121),(R (R Z1305 u73 73) u121 121)⟩,⟨(R u48 Z2032 48),(R Z7211 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z2997 u121 121),Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4338,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1315,(R Z6126 u71 71),Z1315,Z1315⟩,⟨(R u48 Z2047 48),Z7217,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨⟨Z497,Z4622,Z497,Z497⟩,⟨Z1482,Z6415,Z1482,Z1482⟩,⟨Z2227,Z7459,Z2227,Z2227⟩,Z3333⟩,⟨⟨Z703,Z4932,Z703,Z703⟩,⟨(R u96 Z1645 96),(R Z6955 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2359 48),(R Z7565 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3761⟩,⟨⟨(R u21 Z1100 21),Z5253,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1873,(R Z7100 u71 71),Z1873,Z1873⟩,⟨(R u113 Z2719 113),Z7747,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4110⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4406,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1360,Z6190,Z1360,Z1360⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7262,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3078⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4710,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1520 32),Z6538,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),(R Z7490 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3454⟩,⟨⟨Z766,Z5069,Z766,Z766⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6988,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2432 112),Z7596,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3863⟩,⟨⟨(R u21 Z1161 21),Z5293,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u54 Z1930 54),(R Z7130 u71 71),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R (R (R Z2813 u51 51) u53 53) u63 63) u183 183),Z7797,(R (R (R (R Z2813 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2813 u51 51) u53 53) u63 63) u183 183)⟩,Z4170⟩⟩,⟨⟨⟨Z289,Z4478,Z289,Z289⟩,⟨(R u75 Z1403 75),Z6313,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2151,(R Z7409 u82 82),Z2151,Z2151⟩,(R u127 Z3135 127)⟩,⟨⟨Z621,Z4770,Z621,Z621⟩,⟨(R u96 Z1558 96),(R Z6884 u71 71),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2300,(R Z7521 u82 82),Z2300,Z2300⟩,Z3564⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5142,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z7040 u71 71),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2485 112),Z7617,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3998⟩,⟨⟨(R u32 Z1210 32),Z5603,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1977,(R Z7152 u71 71),Z1977,Z1977⟩,(R (R Z2887 u118 118) u128 128),Z4222⟩⟩,⟨⟨⟨Z377,Z4546,Z377,Z377⟩,⟨(R u96 Z1444 96),(R Z6363 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2188 u110 110),Z7438,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R (R Z3208 u110 110) u118 118) u128 128)⟩,⟨⟨(R Z665 u73 73),Z4854,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1604 96),Z6909,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,(R Z7539 u82 82),Z2333,Z2333⟩,Z3671⟩,⟨⟨(R u68 Z1021 68),Z5197,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1847,(R Z7081 u71 71),Z1847,Z1847⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7706,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4062⟩,⟨⟨(R u96 Z1247 96),(R Z6029 u71 71),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2014,Z7196,Z2014,Z2014⟩,Z2986,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4354,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1327,(R Z6137 u71 71),Z1327,Z1327⟩,⟨(R u112 Z2061 112),Z7223,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3035⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4642,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u21 Z1486 21),Z6433,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u75 Z2231 75),Z7471,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3392⟩,⟨⟨(R Z719 u110 110),Z5057,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u96 Z1650 96),Z6961,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2363 48),Z7581,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3826⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5260,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7105 u71 71),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u54 Z2749 54),Z7755,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z4124⟩⟩,⟨⟨⟨Z262,Z4426,Z262,Z262⟩,⟨Z1373,Z6205,Z1373,Z1373⟩,⟨Z2110,Z7280,Z2110,Z2110⟩,Z3094⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z4734,(R (R Z587 u4 4) u11 11),(R (R Z587 u4 4) u11 11)⟩,⟨(R u32 Z1530 32),Z6569,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),(R Z7494 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5091,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1752,Z6999,Z1752,Z1752⟩,⟨(R u112 Z2436 112),Z7602,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3875⟩,⟨⟨Z1173,Z5305,Z1173,Z1173⟩,⟨Z1937,(R Z7135 u71 71),Z1937,Z1937⟩,⟨Z2823,Z7829,Z2823,Z2823⟩,Z4182⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4494,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1413,Z6326,Z1413,Z1413⟩,⟨Z2162,Z7414,Z2162,Z2162⟩,(R u127 Z3147 127)⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z4779,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1570,(R Z6890 u71 71),Z1570,Z1570⟩,⟨Z2305,(R Z7525 u82 82),Z2305,Z2305⟩,Z3596⟩,⟨⟨(R u3 Z942 3),Z5146,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7046 u71 71),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2510 113),Z7628,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z4014⟩,⟨⟨(R u32 Z1218 32),Z5712,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1988,(R Z7157 u71 71),Z1988,Z1988⟩,Z2946,Z4230⟩⟩,⟨⟨⟨(R u68 Z392 68),Z4562,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1451 96),(R Z6374 u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2201,Z7444,Z2201,Z2201⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z670 u73 73),Z4907,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6933,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨Z2339,(R Z7545 u82 82),Z2339,Z2339⟩,Z3707⟩,⟨⟨(R u68 Z1025 68),Z5213,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1852,(R (R Z7086 u71 71) u82 82),Z1852,Z1852⟩,⟨Z2668,Z7712,Z2668,Z2668⟩,Z4070⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z6046 u82 82),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2024,(R Z7202 u82 82),Z2024,Z2024⟩,Z2990,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4374,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1349,(R Z6159 u71 71),Z1349,Z1349⟩,⟨(R u112 Z2070 112),Z7239,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3054⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4666,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1511,Z6438,Z1511,Z1511⟩,⟨(R u75 Z2235 75),Z7476,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3399⟩,⟨⟨Z738,Z5061,Z738,Z738⟩,⟨(R (R u96 Z1658 96) u128 128),Z6965,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2405 48),Z7587,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3830⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5264,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1912,(R Z7120 u71 71),Z1912,Z1912⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z7772,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z4138⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4442,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1388,Z6222,Z1388,Z1388⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7400 u82 82),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4751,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u32 Z1534 32),Z6598,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),(R Z7499 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3465⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5104,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1761 u66 66),Z7005,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2467 48),Z7606,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3879⟩,⟨⟨(R Z1196 u85 85),Z5368,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1954,(R Z7139 u71 71),Z1954,Z1954⟩,(R Z2836 u115 115),Z4198⟩⟩,⟨⟨⟨(R u3 Z307 3),Z4518,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u32 Z1420 32),Z6346,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2172,Z7419,Z2172,Z2172⟩,Z3165⟩,⟨⟨Z647,Z4800,Z647,Z647⟩,⟨(R u32 Z1577 32),(R Z6895 u71 71),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2311,(R Z7530 u82 82),Z2311,Z2311⟩,Z3617⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5163,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1824,(R Z7071 u71 71),Z1824,Z1824⟩,⟨(R u113 Z2551 113),Z7690,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4034⟩,⟨⟨(R u96 Z1232 96),Z5743,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1992,(R Z7167 u71 71),Z1992,Z1992⟩,Z2965,Z4240⟩⟩,⟨⟨⟨Z459,Z4578,Z459,Z459⟩,⟨(R u96 Z1458 96),(R Z6386 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2212 u11 11),Z7450,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨Z678,Z4913,Z678,Z678⟩,⟨(R u32 Z1631 32),Z6945,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2343 u110 110),(R Z7550 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3719⟩,⟨⟨(R u21 Z1044 21),Z5220,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u68 Z1857 68),(R (R Z7091 u71 71) u82 82),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2673,Z7719,Z2673,Z2673⟩,Z4082⟩,⟨⟨Z1281,(R Z6102 u71 71),Z1281,Z1281⟩,⟨(R Z2028 u71 71),(R Z7207 u82 82),(R Z2028 u71 71),(R Z2028 u71 71)⟩,(R Z2994 u121 121),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4390,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1356,(R Z6177 u82 82),Z1356,Z1356⟩,⟨(R u112 Z2076 112),Z7254,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3061⟩,⟨⟨(R u75 Z557 75),Z4686,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R Z1516 u85 85),Z6498,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2247 48),Z7485,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3437⟩,⟨⟨Z748,Z5065,Z748,Z748⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6982,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2428 112),Z7591,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3859⟩,⟨⟨Z1148,Z5277,Z1148,Z1148⟩,⟨Z1923,(R Z7125 u71 71),Z1923,Z1923⟩,⟨Z2797,Z7781,Z2797,Z2797⟩,Z4154⟩⟩,⟨⟨⟨Z281,Z4458,Z281,Z281⟩,⟨(R u75 Z1398 75),(R Z6295 u82 82),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2141,(R Z7404 u82 82),Z2141,Z2141⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨(R u75 Z601 75),Z4760,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1548 96),Z6637,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),(R Z7514 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3515⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5122,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,Z7013,Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z7611,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3982⟩,⟨⟨Z1201,Z5459,Z1201,Z1201⟩,⟨(R Z1972 u110 110),(R Z7145 u71 71),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u54 Z2853 54),Z4210⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4534,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u32 Z1430 32),(R Z6357 u82 82),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2182,Z7434,Z2182,Z2182⟩,Z3181⟩,⟨⟨Z654,Z4806,Z654,Z654⟩,⟨(R u96 Z1600 96),(R Z6900 u71 71),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2315,(R Z7535 u82 82),Z2315,Z2315⟩,Z3652⟩,⟨⟨Z993,Z5178,Z993,Z993⟩,⟨(R Z1843 u4 4),(R Z7075 u71 71),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2645,Z7701,Z2645,Z2645⟩,Z4052⟩,⟨⟨(R u96 Z1241 96),(R Z5883 u71 71),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2002,Z7191,Z2002,Z2002⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z4254⟩⟩,⟨⟨⟨Z478,Z4602,Z478,Z478⟩,⟨Z1476,Z6409,Z1476,Z1476⟩,⟨(R u75 Z2219 75),Z7454,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z694,Z4922,Z694,Z694⟩,⟨(R u32 Z1639 32),(R Z6950 u82 82),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2349 48),(R Z7556 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3741⟩,⟨⟨Z1095,Z5233,Z1095,Z1095⟩,⟨(R u68 Z1863 68),(R Z7096 u71 71),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2677 u115 115),Z7734,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z4094⟩,⟨⟨(R (R Z1306 u73 73) u121 121),(R (R Z6114 u71 71) u82 82),(R (R Z1306 u73 73) u121 121),(R (R Z1306 u73 73) u121 121)⟩,⟨(R u48 Z2035 48),(R Z7212 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2999,Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4342,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1316,(R Z6127 u71 71),Z1316,Z1316⟩,⟨(R u48 Z2048 48),Z7218,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187)⟩,⟨⟨Z498,Z4630,Z498,Z498⟩,⟨(R u21 Z1483 21),Z6418,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u75 Z2228 75),Z7460,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3335⟩,⟨⟨Z705,Z4933,Z705,Z705⟩,⟨(R u96 Z1646 96),(R Z6956 u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2360 48),Z7578,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3762⟩,⟨⟨(R u21 Z1101 21),Z5256,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z7101 u71 71),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2724 113),Z7748,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4114⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u85 85),Z4410,(R (R Z244 u71 71) u85 85),(R (R Z244 u71 71) u85 85)⟩,⟨Z1362,Z6193,Z1362,Z1362⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7263,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3080⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4714,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1521 32),Z6541,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),(R Z7491 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3455⟩,⟨⟨(R Z774 u71 71),Z5070,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6989,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7597,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3864⟩,⟨⟨(R u21 Z1163 21),Z5298,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1931,(R Z7131 u71 71),Z1931,Z1931⟩,⟨(R u127 Z2815 127),Z7800,(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z4172⟩⟩,⟨⟨⟨Z293,Z4482,Z293,Z293⟩,⟨(R u75 Z1405 75),Z6314,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2156,(R Z7410 u82 82),Z2156,Z2156⟩,Z3141⟩,⟨⟨Z622,Z4771,Z622,Z622⟩,⟨(R u96 Z1559 96),(R Z6886 u71 71),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2302,(R Z7522 u82 82),Z2302,Z2302⟩,Z3572⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5143,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1796,(R Z7042 u71 71),Z1796,Z1796⟩,⟨(R (R u112 (R Z2487 u110 110) 112) u128 128),Z7619,(R (R u112 (R Z2487 u110 110) 112) u128 128),(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩,Z4002⟩,⟨⟨(R u32 Z1212 32),Z5605,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1978,(R Z7154 u71 71),Z1978,Z1978⟩,(R (R Z2890 u118 118) u128 128),Z4224⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4554,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1445 96),(R Z6365 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,Z7441,Z2189,Z2189⟩,(R (R (R Z3210 u110 110) u118 118) u128 128)⟩,⟨⟨(R Z666 u73 73),Z4868,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6910,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨Z2334,(R Z7540 u82 82),Z2334,Z2334⟩,Z3680⟩,⟨⟨Z1022,Z5203,Z1022,Z1022⟩,⟨(R u68 Z1848 68),(R (R Z7082 u71 71) u82 82),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z7708,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4064⟩,⟨⟨Z1250,(R Z6030 u71 71),Z1250,Z1250⟩,⟨Z2015,Z7199,Z2015,Z2015⟩,Z2987,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4358,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1330,(R Z6138 u71 71),Z1330,Z1330⟩,⟨(R u112 Z2064 112),Z7224,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u127 Z3044 127)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4654,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1489,Z6434,Z1489,Z1489⟩,⟨Z2232,Z7472,Z2232,Z2232⟩,Z3394⟩,⟨⟨(R Z720 u110 110),Z5058,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u96 Z1652 96),Z6962,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2364 48),Z7582,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3827⟩,⟨⟨(R u54 Z1114 54),Z5261,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1899,(R Z7106 u71 71),Z1899,Z1899⟩,⟨(R u54 Z2750 54),Z7765,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z4126⟩⟩,⟨⟨⟨Z263,Z4430,Z263,Z263⟩,⟨Z1375,Z6206,Z1375,Z1375⟩,⟨(R Z2130 u121 121),Z7287,(R Z2130 u121 121),(R Z2130 u121 121)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z588 u11 11),Z4736,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1531 32),Z6571,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),(R Z7495 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3462⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5097,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1755,Z7000,Z1755,Z1755⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7603,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3876⟩,⟨⟨Z1181,Z5308,Z1181,Z1181⟩,⟨(R u54 Z1943 54),(R Z7136 u71 71),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u127 Z2827 127),Z7830,(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z4190⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4498,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1414 32),Z6334,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,Z7415,Z2164,Z2164⟩,(R Z3156 u121 121)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4780,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1573 32),(R Z6891 u71 71),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2306,(R Z7527 u82 82),Z2306,Z2306⟩,Z3614⟩,⟨⟨(R u3 Z953 3),Z5152,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7050 u71 71),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2517 113),Z7629,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4018⟩,⟨⟨(R u32 Z1219 32),Z5720,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1989,(R Z7159 u71 71),Z1989,Z1989⟩,Z2958,Z4234⟩⟩,⟨⟨⟨Z395,Z4566,Z395,Z395⟩,⟨(R u96 Z1452 96),(R Z6377 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2203,Z7445,Z2203,Z2203⟩,(R u127 Z3251 127)⟩,⟨⟨Z671,Z4910,Z671,Z671⟩,⟨(R u32 Z1627 32),Z6935,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2340,(R Z7546 u82 82),Z2340,Z2340⟩,Z3708⟩,⟨⟨(R u68 Z1034 68),Z5217,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u68 Z1853 68),(R (R Z7087 u71 71) u82 82),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2669,Z7715,Z2669,Z2669⟩,Z4074⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6050,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2025 u71 71),(R Z7204 u82 82),(R Z2025 u71 71),(R Z2025 u71 71)⟩,Z2991,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4378,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1352,(R Z6162 u71 71),Z1352,Z1352⟩,⟨(R u112 Z2071 112),Z7240,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3055⟩,⟨⟨(R u75 Z544 75),Z4674,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R Z1513 u85 85),Z6442,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2236,Z7477,Z2236,Z2236⟩,Z3433⟩,⟨⟨Z739,Z5062,Z739,Z739⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6967,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2406 48),Z7588,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3831⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5265,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1918,(R Z7121 u71 71),Z1918,Z1918⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z7773,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z4146⟩⟩,⟨⟨⟨Z275,Z4446,Z275,Z275⟩,⟨(R u75 Z1389 75),Z6226,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2136,(R Z7401 u82 82),Z2136,Z2136⟩,Z3105⟩,⟨⟨(R u75 Z594 75),Z4753,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1535 32),Z6602,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),(R Z7500 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3467⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5106,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1762 u66 66),Z7007,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2469 48),Z7608,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3881⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z5422,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z1957,(R Z7141 u71 71),Z1957,Z1957⟩,Z2840,Z4200⟩⟩,⟨⟨⟨Z308,Z4522,Z308,Z308⟩,⟨(R u32 Z1424 32),(R Z6349 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2176,Z7420,Z2176,Z2176⟩,(R u54 Z3166 54)⟩,⟨⟨Z648,Z4802,Z648,Z648⟩,⟨(R u32 Z1578 32),(R Z6897 u71 71),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,(R Z7531 u82 82),Z2312,Z2312⟩,Z3618⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5167,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1826,(R Z7072 u71 71),Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z7697,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4038⟩,⟨⟨(R u96 Z1235 96),Z5744,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1993,(R Z7169 u71 71),Z1993,Z1993⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z4242⟩⟩,⟨⟨⟨Z471,Z4582,Z471,Z471⟩,⟨Z1466,(R Z6387 u82 82),Z1466,Z1466⟩,⟨(R Z2214 u11 11),Z7451,(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨Z679,Z4915,Z679,Z679⟩,⟨(R u32 Z1633 32),(R Z6946 u82 82),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2344 u110 110),(R Z7551 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3733⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5224,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1858,(R (R Z7092 u71 71) u82 82),Z1858,Z1858⟩,⟨Z2674,Z7720,Z2674,Z2674⟩,Z4086⟩,⟨⟨(R Z1301 u73 73),(R Z6110 u71 71),(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R Z2029 u71 71),(R Z7208 u82 82),(R Z2029 u71 71),(R Z2029 u71 71)⟩,(R Z2995 u121 121),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4394,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R Z1357 u82 82),(R Z6178 u82 82),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2079,Z7257,Z2079,Z2079⟩,Z3073⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4694,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R Z1517 u85 85),Z6502,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2248 48),Z7486,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3439⟩,⟨⟨(R Z749 u11 11),Z5066,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1712,Z6983,Z1712,Z1712⟩,⟨(R u112 Z2429 112),Z7593,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3860⟩,⟨⟨(R u21 Z1151 21),Z5280,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1924,(R Z7127 u71 71),Z1924,Z1924⟩,⟨(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),Z7783,(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183)⟩,Z4158⟩⟩,⟨⟨⟨Z282,Z4462,Z282,Z282⟩,⟨(R u75 Z1400 75),Z6297,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2144,(R Z7405 u82 82),Z2144,Z2144⟩,(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189)⟩,⟨⟨(R u68 Z605 68),Z4763,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1549 96),Z6641,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),(R Z7515 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3536⟩,⟨⟨Z894,Z5127,Z894,Z894⟩,⟨(R u3 Z1772 3),Z7014,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2476 112),Z7612,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3984⟩,⟨⟨(R u32 Z1203 32),Z5492,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7146 u71 71),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2865,Z4212⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4536,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u32 Z1431 32),(R Z6359 u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2183 u110 110),Z7435,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3191⟩,⟨⟨Z658,Z4808,Z658,Z658⟩,⟨(R u96 Z1601 96),(R Z6903 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2318,(R Z7536 u82 82),Z2318,Z2318⟩,Z3654⟩,⟨⟨Z1002,Z5183,Z1002,Z1002⟩,⟨(R Z1844 u4 4),(R Z7076 u71 71),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2646,Z7702,Z2646,Z2646⟩,Z4054⟩,⟨⟨(R u96 Z1242 96),Z5887,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2004,Z7192,Z2004,Z2004⟩,Z2983,Z4258⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4606,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u21 Z1477 21),Z6410,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u75 Z2224 75),Z7455,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z695,Z4923,Z695,Z695⟩,⟨(R u32 Z1642 32),(R Z6951 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),(R Z7561 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3758⟩,⟨⟨(R u21 Z1096 21),Z5236,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u68 Z1864 68),(R Z7097 u71 71),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2678 u115 115),Z7735,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z4098⟩,⟨⟨Z1307,(R (R Z6115 u71 71) u82 82),Z1307,Z1307⟩,⟨(R u48 Z2038 48),(R Z7213 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3009,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4346,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1317,(R Z6130 u71 71),Z1317,Z1317⟩,⟨(R u48 Z2050 48),Z7219,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u127 Z3031 127)⟩,⟨⟨Z501,Z4634,Z501,Z501⟩,⟨(R u21 Z1484 21),Z6421,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2229,Z7464,Z2229,Z2229⟩,Z3337⟩,⟨⟨Z714,Z4935,Z714,Z714⟩,⟨(R u96 Z1648 96),(R Z6958 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),Z7579,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3763⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5258,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7103 u71 71),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2731 u85 85) u118 118),Z7752,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z4116⟩⟩,⟨⟨⟨Z247,Z4414,Z247,Z247⟩,⟨Z1364,Z6198,Z1364,Z1364⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7264,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3081⟩,⟨⟨Z565,Z4722,Z565,Z565⟩,⟨(R u32 Z1522 32),Z6557,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),(R Z7492 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3456⟩,⟨⟨Z777,Z5071,Z777,Z777⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6991,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2434 112),Z7598,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3873⟩,⟨⟨(R u21 Z1164 21),Z5303,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u54 Z1932 54),(R Z7133 u71 71),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u127 Z2821 127),Z7804,(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z4174⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4486,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u75 Z1406 75),Z6315,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2158,Z7412,Z2158,Z2158⟩,(R u127 Z3145 127)⟩,⟨⟨Z628,Z4773,Z628,Z628⟩,⟨(R u96 Z1560 96),(R (R Z6887 u71 71) u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2303,(R Z7523 u82 82),Z2303,Z2303⟩,Z3589⟩,⟨⟨Z936,Z5144,Z936,Z936⟩,⟨(R Z1812 u115 115),(R Z7043 u71 71),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2507 113),Z7621,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4006⟩,⟨⟨(R u32 Z1215 32),Z5636,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1980,(R Z7155 u71 71),Z1980,Z1980⟩,(R Z2891 u128 128),Z4226⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4556,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1446 96),(R Z6366 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2192,Z7442,Z2192,Z2192⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z667 u73 73),Z4904,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1606 96),Z6914,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2335,(R Z7543 u82 82),Z2335,Z2335⟩,Z3684⟩,⟨⟨(R u68 Z1023 68),Z5211,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1850,(R (R Z7084 u71 71) u82 82),Z1850,Z1850⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7709,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4066⟩,⟨⟨Z1254,Z6042,Z1254,Z1254⟩,⟨Z2017,Z7200,Z2017,Z2017⟩,Z2988,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4362,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1333,(R Z6142 u71 71),Z1333,Z1333⟩,⟨(R u112 Z2065 112),Z7226,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨(R Z508 u73 73),Z4658,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1502,Z6435,Z1502,Z1502⟩,⟨(R u75 Z2233 75),Z7473,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3395⟩,⟨⟨(R Z721 u110 110),Z5059,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1653 96),Z6963,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),Z7584,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3828⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5262,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1901,(R Z7118 u71 71),Z1901,Z1901⟩,⟨(R u54 Z2754 54),Z7769,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z4130⟩⟩,⟨⟨⟨Z267,Z4434,Z267,Z267⟩,⟨Z1378,Z6218,Z1378,Z1378⟩,⟨(R (R Z2133 u73 73) u121 121),Z7289,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4737,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1532 32),Z6574,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),(R Z7497 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3463⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5100,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1759,Z7001,Z1759,Z1759⟩,⟨(R u48 Z2461 48),Z7604,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3877⟩,⟨⟨Z1192,Z5310,Z1192,Z1192⟩,⟨Z1946,(R Z7137 u71 71),Z1946,Z1946⟩,⟨(R u127 Z2828 127),Z7837,(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z4194⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4502,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1418 32),Z6338,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2170,Z7416,Z2170,Z2170⟩,Z3158⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4782,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1574 32),(R Z6892 u71 71),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2308,(R Z7528 u82 82),Z2308,Z2308⟩,Z3615⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5158,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1818,(R (R Z7068 u71 71) u82 82),Z1818,Z1818⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z7688,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,Z4026⟩,⟨⟨(R u32 Z1221 32),Z5727,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1990,(R Z7160 u71 71),Z1990,Z1990⟩,Z2959,Z4236⟩⟩,⟨⟨⟨(R u68 Z398 68),Z4570,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u96 Z1456 96),(R Z6379 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2206,Z7446,Z2206,Z2206⟩,(R u127 Z3252 127)⟩,⟨⟨Z676,Z4911,Z676,Z676⟩,⟨(R u32 Z1628 32),Z6937,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2341,(R Z7548 u82 82),Z2341,Z2341⟩,Z3710⟩,⟨⟨(R u68 Z1035 68),Z5218,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u68 Z1854 68),(R (R Z7088 u71 71) u82 82),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,Z7716,Z2671,Z2671⟩,Z4078⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6058,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2026 u71 71),(R Z7205 u82 82),(R Z2026 u71 71),(R Z2026 u71 71)⟩,Z2992,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4382,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R Z1354 u82 82),(R Z6166 u71 71),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u112 Z2073 112),Z7241,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3056⟩,⟨⟨(R u75 Z545 75),Z4678,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R Z1514 u85 85),Z6446,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2242,Z7478,Z2242,Z2242⟩,Z3434⟩,⟨⟨Z740,Z5063,Z740,Z740⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6968,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2408 48),Z7589,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3832⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5266,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1920,(R Z7122 u71 71),Z1920,Z1920⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z7775,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z4148⟩⟩,⟨⟨⟨Z276,Z4450,Z276,Z276⟩,⟨(R u75 Z1394 75),(R Z6293 u82 82),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2138,(R Z7402 u82 82),Z2138,Z2138⟩,Z3115⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4754,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1546 96),Z6606,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),(R Z7512 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3510⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5107,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1763 u66 66),Z7008,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2471 48),Z7609,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3974⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5427,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z1963,(R Z7142 u71 71),Z1963,Z1963⟩,(R u54 Z2841 54),Z4202⟩⟩,⟨⟨⟨Z309,Z4526,Z309,Z309⟩,⟨(R u32 Z1425 32),(R Z6350 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2177,Z7421,Z2177,Z2177⟩,(R u54 Z3175 54)⟩,⟨⟨Z652,Z4804,Z652,Z652⟩,⟨(R u32 Z1580 32),(R Z6898 u71 71),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2313,(R Z7532 u82 82),Z2313,Z2313⟩,Z3619⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5173,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1830,(R Z7073 u71 71),Z1830,Z1830⟩,⟨(R (R Z2574 u82 82) u118 118),Z7698,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z4042⟩,⟨⟨(R u96 Z1236 96),Z5745,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1996,(R Z7188 u82 82),Z1996,Z1996⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z4246⟩⟩,⟨⟨⟨Z472,Z4590,Z472,Z472⟩,⟨(R u21 Z1471 21),(R Z6390 u82 82),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2217,Z7452,Z2217,Z2217⟩,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z692,Z4916,Z692,Z692⟩,⟨(R u32 Z1634 32),(R Z6948 u82 82),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2345 u110 110),(R Z7553 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3735⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5230,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u68 Z1859 68),(R (R Z7093 u71 71) u82 82),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2675 u115 115),Z7727,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z4088⟩,⟨⟨(R (R Z1304 u73 73) u121 121),(R Z6111 u71 71),(R (R Z1304 u73 73) u121 121),(R (R Z1304 u73 73) u121 121)⟩,⟨Z2030,(R Z7209 u82 82),Z2030,Z2030⟩,(R Z2996 u121 121),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z4398,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1358 u82 82),Z6181,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2083,Z7259,Z2083,Z2083⟩,Z3075⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4698,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R Z1518 u85 85),Z6506,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2249 48),Z7487,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3451⟩,⟨⟨(R u75 Z762 75),Z5067,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1723,Z6984,Z1723,Z1723⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7594,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3861⟩,⟨⟨(R u21 Z1152 21),Z5287,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u54 Z1927 54),(R Z7128 u71 71),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),Z7791,(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183)⟩,Z4162⟩⟩,⟨⟨⟨Z287,Z4470,Z287,Z287⟩,⟨Z1401,Z6298,Z1401,Z1401⟩,⟨Z2145,(R Z7407 u82 82),Z2145,Z2145⟩,(R u127 Z3133 127)⟩,⟨⟨(R u68 Z606 68),Z4768,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1556 96),Z6642,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2292,(R Z7516 u82 82),Z2292,Z2292⟩,Z3543⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5140,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u3 Z1774 3),Z7033,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2481 112),Z7614,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3990⟩,⟨⟨(R u32 Z1206 32),Z5537,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7148 u71 71),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2872,Z4214⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4538,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u32 Z1432 32),(R Z6361 u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2184 u110 110),Z7436,(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R (R (R Z3205 u110 110) u118 118) u128 128)⟩,⟨⟨Z659,Z4811,Z659,Z659⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6906,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨Z2319,(R Z7537 u82 82),Z2319,Z2319⟩,Z3656⟩,⟨⟨(R Z1014 u4 4),Z5184,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1845,(R Z7078 u71 71),Z1845,Z1845⟩,⟨Z2647,Z7704,Z2647,Z2647⟩,Z4056⟩,⟨⟨(R u96 Z1244 96),Z5895,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2006,Z7193,Z2006,Z2006⟩,Z2984,Z4262⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4610,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u21 Z1480 21),Z6413,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u75 Z2225 75),Z7457,(R u75 Z2225 75),(R u75 Z2225 75)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z697,Z4924,Z697,Z697⟩,⟨(R u96 Z1643 96),(R Z6952 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),(R Z7563 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3759⟩,⟨⟨(R u21 Z1098 21),Z5242,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1865,(R Z7098 u71 71),Z1865,Z1865⟩,⟨(R Z2679 u115 115),Z7737,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z4102⟩,⟨⟨Z1309,(R Z6118 u71 71),Z1309,Z1309⟩,⟨(R u48 Z2039 48),(R Z7214 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),Z4334⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28078 ok28078)
