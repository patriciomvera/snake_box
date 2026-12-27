import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s38905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 7748515298953851863062) (lf 57349)) (node (lf 19998916652) (lf 981891933365026870) (lf 19998916652) (lf 19998916652)) (node (lf 113813212455051) (lf 8043618180232095678508) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642281) (lf 639585920856735752) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112710479126669) (lf 3441023) (lf 135247849914406) (lf 112710479126669)) (node (lf 134152768102548) (lf 1144034163059310682) (lf 134152768102548) (lf 134152768102548)) (node (lf 14027432081) (lf 9372026973210245202010) (lf 14027432081) (lf 14027432081)) (node (lf 8523817079) (lf 9224479997138087886856) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558702772373) (lf 774708756574732316) (lf 9224281872839343685702) (lf 116558702772373)) (node (lf 8389107771) (lf 7896017195049270280216) (lf 8389107771) (lf 8389107771)) (node (lf 135804116164759) (lf 1157559254183215118) (lf 135804116164759) (lf 135804116164759)) (node (lf 14093889002893577470014) (lf 7305577264003856629774) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 846764701413179532) (lf 783720904101576748) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1630403) (lf 6715371534432717832222) (lf 1630403) (lf 1630403)) (node (lf 8523604059) (lf 134151224066098) (lf 8523604059) (lf 8523604059)) (node (lf 3195163) (lf 9002686729286012026900) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 945838392099880982) (lf 1543577607)) (node (lf 1433647) (lf 1080971125435793466) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 9371864822732938641460) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114685615) (lf 675614713446580232) (lf 17114685615) (lf 17114685615))) (node (node (lf 9961593105864873598982) (lf 878304191582781456) (lf 909835981346619442) (lf 9961593105864873598982)) (node (lf 135802102669463) (lf 6346382602065745772560) (lf 135802102669463) (lf 135802102669463)) (node (lf 1089990970954113218) (lf 74769341095944) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1144050111280234678) (lf 9002677717688710758412) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10256777044238889312262) (lf 1134996726765027356) (lf 1107996566927245386) (lf 10256777044238889312262)) (node (lf 16980091037) (lf 7379409283991684235292) (lf 16980091037) (lf 16980091037)) (node (lf 5973385289) (lf 1107974028952256532) (lf 5973385289) (lf 5973385289)) (node (lf 2105599) (lf 891790796242862094) (lf 2105599) (lf 2105599))) (node (node (lf 999903581619609750) (lf 1080958479508570156) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1026932878649893058) (lf 8043564129339985739806) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14966972575) (lf 945864784204152902) (lf 14966972575) (lf 14966972575)) (node (lf 3260709) (lf 945837291111596052) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 7248166950) (lf 40134926082057)) (node (lf 3288670225) (lf 1144024269602144328) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 9371864826031473524794) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 1107960283042988040) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398537) (lf 734172511369134104) (lf 1126015363751493682) (lf 44533509398537)) (node (lf 3825541145) (lf 7822194185559232315408) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319253) (lf 88520081686540) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827377979483) (lf 882782497342373900) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107210772) (lf 954852741804097566) (lf 1108019656671527016) (lf 84628054252200188107210772)) (node (lf 17114325179) (lf 7822194192156302082076) (lf 17114325179) (lf 17114325179)) (node (lf 9150562459341049888920) (lf 1098966829831716886) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3482023) (lf 7748515294555805351950) (lf 3482023) (lf 3482023))) (node (node (lf 1315079681447624708) (lf 981891932828155950) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 117661167575234) (lf 8043618172535514284062) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827025) (lf 141301337882706) (lf 1827025) (lf 1827025)) (node (lf 3506479) (lf 9076689878363098628116) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1155085) (lf 3539321) (lf 1098987168514752550) (lf 1155085)) (node (lf 168229171806259) (lf 1144027565989544014) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465229) (lf 9372062992111659581512) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028069) (lf 9224254817156718952456) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7674638256168252850316) (lf 900809545872900120) (lf 9002920942854914785348) (lf 7674638256168252850316)) (node (lf 4228341811) (lf 8043483061248158040088) (lf 4228341811) (lf 4228341811)) (node (lf 65426780905495) (lf 88520215805966) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298289549712696230074) (lf 891789699281633292) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107160605) (lf 878304193193394216) (lf 6107160605) (lf 6107160605)) (node (lf 1564857) (lf 8855274910680699322396) (lf 1564857) (lf 1564857)) (node (lf 137453853434066) (lf 8657895462) (lf 137453853434066) (lf 137453853434066)) (node (lf 3440913) (lf 9002956941965119864846) (lf 3440913) (lf 3440913))) (node (node (lf 3825541159) (lf 963877534721294388) (lf 3825541159) (lf 3825541159)) (node (lf 119310502125705) (lf 9372080983420424912926) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990851) (lf 1126035157578367094) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 909809593067290646) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 13020446858) (lf 3457359) (lf 9224254824853300346902) (lf 13020446858)) (node (lf 7315267629) (lf 1144014371850010678) (lf 7315267629) (lf 7315267629)) (node (lf 8634058123378647646346) (lf 9298113870836938735660) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925323) (lf 9224011622776840503304) (lf 1925323) (lf 1925323))) (node (node (lf 918820095555379338) (lf 734170311808974864) (lf 137447141638182) (lf 918820095555379338)) (node (lf 31339772796967) (lf 1144046259834699888) (lf 31339772796967) (lf 31339772796967)) (node (lf 8855378520966094717072) (lf 9372081028500401651824) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523800663) (lf 7231763265011608305676) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 837759151358033948) (lf 108858899759174) (lf 1237015)) (node (lf 4094009373) (lf 7822257240352062128152) (lf 4094009373) (lf 4094009373)) (node (lf 135804116066455) (lf 725162013311025172) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114816759) (lf 9076464695083194810382) (lf 17114816759) (lf 17114816759))) (node (node (lf 6375596055) (lf 878301994438541356) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 6420241643651337650206) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 141304022384690) (lf 6376054815) (lf 6376054815)) (node (lf 3326235) (lf 882786895388786708) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 82470620692502) (lf 2617368583)) (node (lf 11142112670088899641358) (lf 918844286085726280) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114362968260804) (lf 9150422830154240180278) (lf 114362968260804) (lf 114362968260804)) (node (lf 131957100495022) (lf 675614717875765256) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 96217938927759) (lf 918841536031588368) (lf 1098987168514752562) (lf 96217938927759)) (node (lf 1107989974287310998) (lf 8043483056850111528976) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327135158341) (lf 1157532865501102088) (lf 64327135158341) (lf 64327135158341)) (node (lf 113643749955258445145505848) (lf 7305586270103599759372) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118208171548823) (lf 774708756708950046) (lf 9076897073632771997770) (lf 118208171548823)) (node (lf 4228341807) (lf 7895918118056491204636) (lf 4228341807) (lf 4228341807)) (node (lf 5973286937) (lf 88520752775190) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 78072573640718) (lf 3162371) (lf 3162371))) (node (node (lf 270367) (lf 1144021519279570988) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 7822230222052832739358) (lf 47834058006599) (lf 47834058006599)) (node (lf 778329) (lf 108862456561734) (lf 778329) (lf 778329)) (node (lf 3309863) (lf 1107966880112853012) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110511187435657) (lf 3539313) (lf 891820483057057830) (lf 110511187435657)) (node (lf 11879702697) (lf 963882481382768716) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 8855419042361449857082) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 909801896485994504) (lf 2007157) (lf 2007157))) (node (node (lf 82209907429036952849072136) (lf 756694357796782104) (lf 137447141605426) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 8043618164838932889616) (lf 12416639145) (lf 12416639145)) (node (lf 134704470204565) (lf 891801246301208588) (lf 134704470204565) (lf 134704470204565)) (node (lf 1702428837122097210) (lf 76972793675788) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 101715094462613) (lf 981891931754414110) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226783) (lf 6862972507520915324956) (lf 12819226783) (lf 12819226783)) (node (lf 6376087627) (lf 10804936742) (lf 6376087627) (lf 6376087627)) (node (lf 3326217) (lf 9224254820455253835790) (lf 3326217) (lf 3326217))) (node (node (lf 160532187676676) (lf 1144009973803499566) (lf 160532187676676) (lf 160532187676676)) (node (lf 57729259987013) (lf 9371783745845017919518) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 17247862888) (lf 2105561) (lf 2105561)) (node (lf 3277107) (lf 945837292588253204) (lf 3277107) (lf 3277107)))) (node (node (node (lf 42334217707533) (lf 3277179) (lf 111057654333478) (lf 42334217707533)) (node (lf 33538661834773) (lf 1135023665269669972) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448841) (lf 9371927886321861476428) (lf 5436448841) (lf 5436448841)) (node (lf 136905641074869) (lf 9224263824355973709832) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29139004497941) (lf 954870333587488792) (lf 945863681135755332) (lf 29139004497941)) (node (lf 8254873651) (lf 6641539518842936737816) (lf 8254873651) (lf 8254873651)) (node (lf 103367511432038939215052822) (lf 882783596853862414) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084797) (lf 909804097791148044) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 155037179559964) (lf 918841537642201128) (lf 155037179559964) (lf 155037179559964)) (node (lf 1548473) (lf 8043699236229295472668) (lf 1548473) (lf 1548473)) (node (lf 6241869901) (lf 135250735710246) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 1098956382189453326) (lf 3178773) (lf 3178773))) (node (node (lf 7046766601) (lf 1116991674574110772) (lf 7046766601) (lf 7046766601)) (node (lf 7969930299079227113608) (lf 9150404808059149271080) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 630578717978099720) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 1107967979624382486) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 4630585349) (lf 3277139) (lf 9002902903167637831702) (lf 4630585349)) (node (lf 7315234829) (lf 918836589504331834) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162635) (lf 9372062976718496792620) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722466349) (lf 7231790284410349322248) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 878288798419763216) (lf 891820483057057842) (lf 1171471)) (node (lf 34638307680279) (lf 1144052856904466556) (lf 34638307680279) (lf 34638307680279)) (node (lf 185823237144659) (lf 141301337702433) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775538391) (lf 9002650696090946486284) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47832447000599) (lf 927831143905607708) (lf 1126008766681940038) (lf 47832447000599)) (node (lf 12685107373) (lf 8043744270026546003992) (lf 12685107373) (lf 12685107373)) (node (lf 9076770979996205891734) (lf 141297176690708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783967) (lf 7305586271203111387150) (lf 17114783967) (lf 17114783967))) (node (node (lf 34636696838159) (lf 918828892922937388) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857270853) (lf 7527046288075924013086) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 141300398358596) (lf 14967070935) (lf 14967070935)) (node (lf 3490077) (lf 81370840088596) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 1107967979624955926) (lf 4765048839)) (node (lf 1450033) (lf 954873085252239432) (lf 1450033) (lf 1450033)) (node (lf 114362968211596) (lf 9371900852629469298742) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129722695761) (lf 74770146443272) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113811198828687) (lf 963859940119330832) (lf 111057654333490) (lf 113811198828687)) (node (lf 1515577) (lf 6420178585559972954128) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 141296371826696) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775325369) (lf 882782497342275596) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117658348617879) (lf 810737553727979550) (lf 1098993765584797778) (lf 117658348617879)) (node (lf 4228309023) (lf 9297870667660967264284) (lf 4228309023) (lf 4228309023)) (node (lf 16711885015) (lf 891801246972297238) (lf 16711885015) (lf 16711885015)) (node (lf 3260675) (lf 882783596854001678) (lf 3260675) (lf 3260675))) (node (node (lf 1319071) (lf 900815593925050414) (lf 1319071) (lf 1319071)) (node (lf 4899528711) (lf 7379517371482252951582) (lf 4899528711) (lf 4899528711)) (node (lf 761945) (lf 111061479784522) (lf 761945) (lf 761945)) (node (lf 3162411) (lf 882786897804951572) (lf 3162411) (lf 3162411)))) (node (node (node (lf 109961364504713) (lf 3342709) (lf 107759387836454) (lf 109961364504713)) (node (lf 11879686289) (lf 1117004868713644108) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 9372026955618059157562) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727329169461) (lf 1107960283043086344) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059469) (lf 783715955561054232) (lf 1126035154961088562) (lf 114908697059469)) (node (lf 12416622745) (lf 5829873772398985314328) (lf 12416622745) (lf 12416622745)) (node (lf 1098995421161226388) (lf 76973061971980) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204713140411) (lf 1125976880844259340) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 119309428007063) (lf 1144003926154002462) (lf 119309428007063) (lf 119309428007063)) (node (lf 516145) (lf 6863008536317934354460) (lf 516145) (lf 516145)) (node (lf 8255135827) (lf 141300532297766) (lf 8255135827) (lf 8255135827)) (node (lf 3260685) (lf 9076689875064563744782) (lf 3260685) (lf 3260685))) (node (node (lf 3691323431) (lf 900818892459933748) (lf 3691323431) (lf 3691323431)) (node (lf 57729259970569) (lf 8043699237328807100446) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153043564894748832) (lf 137449758998632) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3424565) (lf 1098959680724336660) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9887797121271134789636) (lf 3416479) (lf 1126010965704917030) (lf 9887797121271134789636)) (node (lf 64324987412501) (lf 1080981571400237142) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 9372062994310682837068) (lf 5436416017) (lf 5436416017)) (node (lf 134705544077493) (lf 9076707886164538376200) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46732801187861) (lf 1080953530968047640) (lf 107759388131396) (lf 46732801187861)) (node (lf 137451705696443) (lf 6715371531134182948888) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804250415303) (lf 909805195020738574) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672121417788) (lf 1098955282677825548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946329101) (lf 963862690173468712) (lf 1946329101) (lf 1946329101)) (node (lf 1515697) (lf 9150566931048665137180) (lf 1515697) (lf 1515697)) (node (lf 8389369941) (lf 108856349179937) (lf 8389369941) (lf 8389369941)) (node (lf 3227927) (lf 1107963581578444814) (lf 3227927) (lf 3227927))) (node (node (lf 12349472937) (lf 837769597188259894) (lf 12349472937) (lf 12349472937)) (node (lf 972891882211803272) (lf 9371864816135868874792) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 860199) (lf 630578721870413832) (lf 860199) (lf 860199)) (node (lf 3424585) (lf 909809593067388950) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 172037) (lf 3424597) (lf 909809595080851478) (lf 172037)) (node (lf 11812577420) (lf 963877535123947578) (lf 11812577420) (lf 11812577420)) (node (lf 59928551710733) (lf 7896026217641687826484) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114734799) (lf 666607518889443336) (lf 17114734799) (lf 17114734799))) (node (node (lf 43433863553039) (lf 783715955024183312) (lf 107759387836466) (lf 43433863553039)) (node (lf 65424633258007) (lf 6420151563962208682000) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929206034056162730178) (lf 630578723279699976) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204310192311) (lf 7453151215494289850380) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832446984199) (lf 981874339434151964) (lf 945866979402203210) (lf 47832446984199)) (node (lf 12685058205) (lf 6346391615862070296604) (lf 12685058205) (lf 12685058205)) (node (lf 5973401685) (lf 141297177133076) (lf 5973401685) (lf 5973401685)) (node (lf 1056895) (lf 9076473702282449567758) (lf 1056895) (lf 1056895))) (node (node (lf 122606218043535) (lf 954870334929666092) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747322053) (lf 8043555122140730982430) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 909835981346619425) (lf 14967038159) (lf 14967038159)) (node (lf 3490079) (lf 1125981278890672148) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3244397) (lf 108856349179942) (lf 13745036271621)) (node (lf 7583703087) (lf 1080973872671359048) (lf 7583703087) (lf 7583703087)) (node (lf 12322848423588720623630) (lf 9372080996614564446262) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16174948529) (lf 945830694041731080) (lf 16174948529) (lf 16174948529))) (node (node (lf 927837191354318991) (lf 1080953530431176720) (lf 1126010965704917042) (lf 927837191354318991)) (node (lf 8120639543) (lf 7895918111459421437968) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771155) (lf 666609719321985036) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445854497302812229816) (lf 76973062012940) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1253401) (lf 878304192522305566) (lf 9224480037820018114642) (lf 1253401)) (node (lf 8523341855) (lf 8043537106642709839900) (lf 8523341855) (lf 8523341855)) (node (lf 14564368537) (lf 141297311350806) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 1107963581577969678) (lf 3326211) (lf 3326211))) (node (node (lf 3557138473) (lf 954858789453594670) (lf 3557138473) (lf 3557138473)) (node (lf 5839052807) (lf 7527109338470707314718) (lf 5839052807) (lf 5839052807)) (node (lf 729121) (lf 1107996569813041226) (lf 729121) (lf 729121)) (node (lf 3309867) (lf 7748524305053594992660) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597722763) (lf 3424633) (lf 909835981346619430) (lf 9597722763)) (node (lf 16174686353) (lf 963883583041880142) (lf 16174686353) (lf 16174686353)) (node (lf 13893165199) (lf 9371864833728054919240) (lf 13893165199) (lf 13893165199)) (node (lf 1675407238955171892) (lf 7748515291257270468616) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 97316510998665) (lf 819744752580083736) (lf 9076689904751377694788) (lf 97316510998665)) (node (lf 16711622809) (lf 7379400274593406222360) (lf 16711622809) (lf 16711622809)) (node (lf 52232641470487) (lf 1125988426924900364) (lf 52232641470487) (lf 52232641470487)) (node (lf 138004481663163) (lf 882782500026875916) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 7969822190145161576596) (lf 878300894658461736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 466977) (lf 7600896313666168111132) (lf 466977) (lf 466977)) (node (lf 138003676356811) (lf 115454224154657) (lf 138003676356811) (lf 138003676356811)) (node (lf 3244303) (lf 9076707889463073259534) (lf 3244303) (lf 3244303))) (node (node (lf 3691307015) (lf 927840490224205876) (lf 3691307015) (lf 3691307015)) (node (lf 114912455614661) (lf 9150566932148176764958) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876131) (lf 137449758998636) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 9076897043945958047764) (lf 3375425) (lf 3375425)))) (node (node (node (lf 95118293049483) (lf 3539325) (lf 1108000964973576230) (lf 95118293049483)) (node (lf 134702591025301) (lf 1144031966183538774) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948559) (lf 9372081013107238862932) (lf 16174948559) (lf 16174948559)) (node (lf 9150688575524852891828) (lf 74774039298056) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 117108525703317) (lf 734173611149213724) (lf 9224480030123436720196) (lf 117108525703317)) (node (lf 1548349) (lf 7527046284777389129752) (lf 1548349) (lf 1548349)) (node (lf 135804653068499) (lf 88520216346638) (lf 135804653068499) (lf 135804653068499)) (node (lf 140754468946108) (lf 9076897039547911536652) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 103914386137229) (lf 1116985077504344104) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105521) (lf 9372080982320913285148) (lf 2105521) (lf 2105521)) (node (lf 8389369885) (lf 141300800766002) (lf 8389369885) (lf 8389369885)) (node (lf 3424537) (lf 7305586274501646270484) (lf 3424537) (lf 3424537))) (node (node (lf 101166882300040) (lf 954863187500105782) (lf 101166882300040) (lf 101166882300040)) (node (lf 181424653697099) (lf 7822230229749414133804) (lf 181424653697099) (lf 181424653697099)) (node (lf 8121098345) (lf 639585916427550728) (lf 8121098345) (lf 8121098345)) (node (lf 3162443) (lf 1098960780235522070) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 17314136068) (lf 3342667) (lf 882787997316579350) (lf 17314136068)) (node (lf 19998916654) (lf 1080963977066709046) (lf 19998916654) (lf 19998916654)) (node (lf 129206375243915) (lf 9371783753541599313964) (lf 129206375243915) (lf 129206375243915)) (node (lf 62129453998121) (lf 639585921125171208) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552868493) (lf 3473791) (lf 137447141605414) (lf 112711552868493)) (node (lf 134153036538004) (lf 1117024659922944112) (lf 134153036538004) (lf 134153036538004)) (node (lf 16174948553) (lf 9298276025712291807322) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511255) (lf 5460875833932270125068) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 116560313385109) (lf 783715955829489692) (lf 945864780378947654) (lf 116560313385109)) (node (lf 4094074925) (lf 7896026202248525037592) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068487) (lf 1107974028549603342) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186634616894) (lf 666610817155891214) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1302559) (lf 878297596391964716) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 7379454321087469649950) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 135247849472033) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 9076473705580984451092) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 9002956946363166375958) (lf 2617319431)) (node (lf 3288719399) (lf 1116994973108994106) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 9298113875234985246772) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114456239) (lf 675614714251886600) (lf 17114456239) (lf 17114456239))) (node (node (lf 87420906365067) (lf 900809545336029200) (lf 945864778902454322) (lf 87420906365067)) (node (lf 135802505322647) (lf 6862891436130552741904) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 88519813152776) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 9076464693983683182604) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279848181766) (lf 1144003926019784732) (lf 1126010965705162826) (lf 84023517546408279848181766)) (node (lf 9298010295745849426076) (lf 7526983236581629083676) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901717) (lf 1107966880851607572) (lf 8120901717) (lf 8120901717)) (node (lf 2105597) (lf 909805195020779534) (lf 2105597) (lf 2105597))) (node (node (lf 999903581619609742) (lf 1116987276527599660) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1026937276696404162) (lf 6715425577628246376478) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17114587295) (lf 1157540566243360838) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 81370840186900) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3457393) (lf 134148203626534) (lf 79791760605864921497911300)) (node (lf 7583703081) (lf 927853684363739212) (lf 7583703081) (lf 7583703081)) (node (lf 14027448519) (lf 8043735281518988918842) (lf 14027448519) (lf 14027448519)) (node (lf 16846348531) (lf 1125974681820905480) (lf 16846348531) (lf 16846348531))) (node (node (lf 82208726765350394861289480) (lf 878287699444989976) (lf 7248609330) (lf 82208726765350394861289480)) (node (lf 8120639529) (lf 9371720687753653223440) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771141) (lf 882782497342234636) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827377979451) (lf 891789696731332620) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84628054252200188107210760) (lf 963859941058854942) (lf 1126035154961088616) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 8855211860285916020764) (lf 12819292335) (lf 12819292335)) (node (lf 1794139) (lf 1107967979624341526) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 882783599270068238) (lf 3514795) (lf 3514795))) (node (node (lf 160532187676712) (lf 1080959579020197934) (lf 160532187676712) (lf 160532187676712)) (node (lf 117661570228418) (lf 8855274911780210950174) (lf 117661570228418) (lf 117661570228418)) (node (lf 2105567) (lf 141301337915474) (lf 2105567) (lf 2105567)) (node (lf 3522863) (lf 9224263830953043476500) (lf 3522863) (lf 3522863)))) (node (node (node (lf 15944059559941) (lf 3187075) (lf 1107994367903711270) (lf 15944059559941)) (node (lf 1482805) (lf 963886879429279828) (lf 1482805) (lf 1482805)) (node (lf 5436465225) (lf 9372081006510169096264) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028053) (lf 7453376393276635529224) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252850312) (lf 918823944382414872) (lf 9076707919149887209540) (lf 7674638256168252850312)) (node (lf 8254906427) (lf 6198817661073102192664) (lf 8254906427) (lf 8254906427)) (node (lf 103367511432038939215151174) (lf 141296773939214) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372076526007534436538) (lf 9002902897670079692812) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 6107389981) (lf 900812295390167080) (lf 6107389981) (lf 6107389981)) (node (lf 1564849) (lf 9150422815860589019164) (lf 1564849) (lf 1564849)) (node (lf 137453853434058) (lf 17247830054) (lf 137453853434058) (lf 137453853434058)) (node (lf 3457297) (lf 9076743918260092289038) (lf 3457297) (lf 3457297))) (node (node (lf 2751782921) (lf 981883685752750132) (lf 2751782921) (lf 2751782921)) (node (lf 114912455598217) (lf 6715425583125804515368) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 5239505895649074839560) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 945838390623125526) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 872488965) (lf 3539279) (lf 7453376400973216923670) (lf 872488965)) (node (lf 499757) (lf 1144021519950659638) (lf 499757) (lf 499757)) (node (lf 8634058124478159274122) (lf 9371900847131911159852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 5534689829625983565832) (lf 16846250187) (lf 16846250187))) (node (node (lf 918828891648401546) (lf 878285499884830736) (lf 1108019656671526950) (lf 918828891648401546)) (node (lf 65424767508531) (lf 1135043456478969976) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728595) (lf 9372081032898448162936) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 7305550241306580729868) (lf 8523800631) (lf 8523800631))) (node (node (lf 17044108140551) (lf 878304192388087836) (lf 1098987168515031110) (lf 17044108140551)) (node (lf 8389107757) (lf 7896044216647034552344) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571270) (lf 88520618459156) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578889951) (lf 675618011981463566) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 4228112399) (lf 837764099630121004) (lf 4228112399) (lf 4228112399)) (node (lf 42336097181701) (lf 6641602572536254922782) (lf 42336097181701) (lf 42336097181701)) (node (lf 8523604047) (lf 891820483057057825) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 891794094777745428) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 1098960780235964438) (lf 4764852231)) (node (lf 11879702671) (lf 918844288233209928) (lf 11879702671) (lf 11879702671)) (node (lf 936861435992506508) (lf 7896107283534492270646) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139654084542638) (lf 9002686722688942260232) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 113810124972175) (lf 927831143100301328) (lf 1107994367903711282) (lf 113810124972175)) (node (lf 135252279746710) (lf 9371648630159615164432) (lf 135252279746710) (lf 135252279746710)) (node (lf 46734814781461) (lf 1157533965012746248) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955257345633878072) (lf 675616916899020812) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118209782161559) (lf 878296495940796446) (lf 9224471026222716846154) (lf 118209782161559)) (node (lf 4228341791) (lf 8043492070646436053020) (lf 4228341791) (lf 4228341791)) (node (lf 8120901657) (lf 882787994900373526) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 1098956382188912654) (lf 3195139) (lf 3195139))) (node (node (lf 270365) (lf 810743601377476654) (lf 270365) (lf 270365)) (node (lf 5302198343) (lf 7896017198347805163550) (lf 5302198343) (lf 5302198343)) (node (lf 778321) (lf 141300532609094) (lf 778321) (lf 778321)) (node (lf 3424553) (lf 7305793440084505690132) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261177481) (lf 3178869) (lf 909834881834975270) (lf 110512261177481)) (node (lf 11879702673) (lf 981896879892283468) (lf 11879702673) (lf 11879702673)) (node (lf 13893198023) (lf 9150566947541339553850) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867093) (lf 74773770420232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849055752) (lf 878294296514854936) (lf 134148204101682) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 9371864802941729341456) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070630109380) (lf 909815644810723340) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1702429936633724986) (lf 76973062111244) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 119307280507029) (lf 1080953531370700830) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325167) (lf 6862999529118679597084) (lf 17114325167) (lf 17114325167)) (node (lf 8255168603) (lf 108856349081633) (lf 8255168603) (lf 8255168603)) (node (lf 3178765) (lf 7453376396575170412558) (lf 3178765) (lf 3178765))) (node (node (lf 30239724216359) (lf 819754099167117364) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 7896107270340352737310) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 141303619682408) (lf 1777825) (lf 1777825)) (node (lf 3309875) (lf 945837292856688660) (lf 3309875) (lf 3309875)))) (node (node (node (lf 42334217805837) (lf 3309947) (lf 111057922768934) (lf 42334217805837)) (node (lf 64325524299827) (lf 1144030864524427348) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965261) (lf 9150666036628746534988) (lf 7583965261) (lf 7583965261)) (node (lf 139104664461525) (lf 909801898499457032) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46731190542357) (lf 963859940656201752) (lf 9002956971651933814852) (lf 46731190542357)) (node (lf 1007675) (lf 6862900447727854010392) (lf 1007675) (lf 1007675)) (node (lf 119311441748167) (lf 1157532865903755278) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732019261) (lf 945832894541742092) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 155037179789340) (lf 927833893154439208) (lf 155037179789340) (lf 155037179789340)) (node (lf 1548465) (lf 9371864809538799108124) (lf 1548465) (lf 1548465)) (node (lf 8389369947) (lf 137449758998566) (lf 8389369947) (lf 8389369947)) (node (lf 3277077) (lf 1107963581578412046) (lf 3277077) (lf 3277077))) (node (node (lf 57727649128457) (lf 1135006073083625524) (lf 57727649128457) (lf 57727649128457)) (node (lf 936859236700815496) (lf 9371765736944066543656) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16376438980) (lf 7231754255613330292744) (lf 16376438980) (lf 16376438980)) (node (lf 3260741) (lf 1125982378402299926) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1409392645) (lf 3293523) (lf 9076689879462610255894) (lf 1409392645)) (node (lf 7315234829) (lf 927843788759089210) (lf 7315234829) (lf 7315234829)) (node (lf 51132458688581) (lf 9372080991117006307372) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792233005) (lf 7305577260705321746440) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 17043571204103) (lf 756694357259911184) (lf 909834881834975282) (lf 17043571204103)) (node (lf 65425170161715) (lf 5756068777307456864272) (lf 65425170161715) (lf 65425170161715)) (node (lf 185823505580115) (lf 17247830049) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672215) (lf 9076437672385918910476) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238650327047) (lf 954852741669879836) (lf 9076897071433748742214) (lf 30238650327047)) (node (lf 12685107357) (lf 9150566928849641881624) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061472918) (lf 891801246838079508) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783935) (lf 7453160223793056235534) (lf 17114783935) (lf 17114783935))) (node (node (lf 52228882882575) (lf 918841537910636588) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459208065542299652) (lf 7600833264370896437278) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070927) (lf 107762944933956) (lf 14967070927) (lf 14967070927)) (node (lf 3359007) (lf 81371108524052) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3514795) (lf 9076897045045469675542) (lf 1122313)) (node (lf 3288719405) (lf 963880282359513160) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 9371927874227233570870) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188794928) (lf 882780298319020040) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 783713206245908618) (lf 963877532305375248) (lf 111057922768946) (lf 783713206245908618)) (node (lf 3825655861) (lf 6641539514444890226704) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632852) (lf 639588115115261964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641107641) (lf 891789696731234316) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117659959230615) (lf 878300893987373086) (lf 1108000964973756498) (lf 117659959230615)) (node (lf 8523341879) (lf 9371657643955939688476) (lf 8523341879) (lf 8523341879)) (node (lf 14564384921) (lf 909809593067249686) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 891790796242960398) (lf 3285391) (lf 3285391))) (node (node (lf 1319069) (lf 900827139535339566) (lf 1319069) (lf 1319069)) (node (lf 5839118407) (lf 8043600158137004769310) (lf 5839118407) (lf 5839118407)) (node (lf 761937) (lf 141300801011786) (lf 761937) (lf 761937)) (node (lf 3195179) (lf 882786898073387028) (lf 3195179) (lf 3195179)))) (node (node (node (lf 109962438246537) (lf 3252619) (lf 1098986069003108390) (lf 109962438246537)) (node (lf 16174686381) (lf 1135019267223158860) (lf 16174686381) (lf 16174686381)) (node (lf 13893197967) (lf 9372080998813587701818) (lf 13893197967) (lf 13893197967)) (node (lf 1675407239156768852) (lf 1125974681821003784) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 97316511015049) (lf 878297595049787416) (lf 7748524331441874059332) (lf 97316511015049)) (node (lf 16711622837) (lf 6346382606463792283672) (lf 16711622837) (lf 16711622837)) (node (lf 1098997070629994644) (lf 141296640294924) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 139105067032763) (lf 7453367388276404027404) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 101715094446217) (lf 774711505823563816) (lf 101715094446217) (lf 101715094446217)) (node (lf 516129) (lf 8043600157037493141532) (lf 516129) (lf 516129)) (node (lf 8255135819) (lf 111055640772641) (lf 8255135819) (lf 8255135819)) (node (lf 3293453) (lf 9224263827654508593166) (lf 3293453) (lf 3293453))) (node (node (lf 2751782919) (lf 900827139937992756) (lf 2751782919) (lf 2751782919)) (node (lf 57729796874249) (lf 8043735266125826129950) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925349) (lf 141304022384744) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 1107966880113295380) (lf 3359031) (lf 3359031)))) (node (node (node (lf 86321394720907) (lf 3441021) (lf 115455700910118) (lf 86321394720907)) (node (lf 7852236853) (lf 1117010366271782998) (lf 7852236853) (lf 7852236853)) (node (lf 7583965201) (lf 9372081008709192351820) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040563618513108) (lf 9224281838754483224584) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981059645284720644) (lf 1116982327987077144) (lf 1107993268392362052) (lf 10182981059645284720644)) (node (lf 137451705696443) (lf 7822176175558769311768) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441649815) (lf 1157536164438687758) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792886373586534460) (lf 1107962482066784268) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6241361941) (lf 963877533915988008) (lf 6241361941) (lf 6241361941)) (node (lf 1515681) (lf 9298140883638609985564) (lf 1515681) (lf 1515681)) (node (lf 6241820701) (lf 108862456250418) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 675621310516346900) (lf 3277079) (lf 3277079))) (node (node (lf 11812544648) (lf 900819991971561526) (lf 11812544648) (lf 11812544648)) (node (lf 1663051) (lf 9372062974519473537064) (lf 1663051) (lf 1663051)) (node (lf 974919) (lf 9076428662987640897544) (lf 974919) (lf 974919)) (node (lf 3457353) (lf 945838390623223830) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 4630683653) (lf 3473749) (lf 9002920917566147346454) (lf 4630683653)) (node (lf 103365905588364) (lf 981886984287633466) (lf 103365905588364) (lf 103365905588364)) (node (lf 44535388872717) (lf 9371765743541136310324) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114734767) (lf 9002677715489687502856) (lf 17114734767) (lf 17114734767))) (node (node (lf 25840603750407) (lf 810737552788455440) (lf 1098986069003108402) (lf 25840603750407)) (node (lf 65424633159703) (lf 6862873421732043227152) (lf 65424633159703) (lf 65424633159703)) (node (lf 981902380739748034) (lf 725160912994074632) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1144050661371822294) (lf 7748299120674179547148) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10256632915856673923078) (lf 981891931620196380) (lf 9076743951245441122378) (lf 10256632915856673923078)) (node (lf 16980091061) (lf 6420178592157042720796) (lf 16980091061) (lf 16980091061)) (node (lf 5973401673) (lf 1098966829697499156) (lf 5973401673) (lf 5973401673)) (node (lf 1056893) (lf 9224047654872394416142) (lf 1056893) (lf 1056893))) (node (node (lf 122608365592727) (lf 963864889196724268) (lf 122608365592727) (lf 122608365592727)) (node (lf 125907840344261) (lf 6641611579735509680158) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587351) (lf 909835987185123398) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 882786895388885012) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 111055640870950) (lf 22541666230281)) (node (lf 3288703017) (lf 1117002669690388552) (lf 3288703017) (lf 3288703017)) (node (lf 12322848423588720590862) (lf 8043681238323460374586) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140753663295664) (lf 74773770321928) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 927837191354310794) (lf 1116982327450206224) (lf 115455700910130) (lf 927837191354310794)) (node (lf 3825639465) (lf 8043492064049366286352) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530389) (lf 675616912134291468) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153058410315055288) (lf 1098955282677284876) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 13745439023113) (lf 900809546275553310) (lf 134148204101736) (lf 13745439023113)) (node (lf 12819325111) (lf 9371702679952213475356) (lf 12819325111) (lf 12819325111)) (node (lf 16711885001) (lf 82470620110870) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 1125977980355887118) (lf 3350935) (lf 3350935))) (node (node (lf 3020234757) (lf 963865988708352046) (lf 3020234757) (lf 3020234757)) (node (lf 118211393167559) (lf 7600896314765679738910) (lf 118211393167559) (lf 118211393167559)) (node (lf 663585) (lf 1157560357721391178) (lf 663585) (lf 663585)) (node (lf 3326251) (lf 891794097059708948) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13624254603) (lf 3449251) (lf 945864778902454310) (lf 13624254603)) (node (lf 32439284441139) (lf 1080977171206242382) (lf 32439284441139) (lf 32439284441139)) (node (lf 14966972559) (lf 9298140907827865796680) (lf 14966972559) (lf 14966972559)) (node (lf 139104933028083) (lf 882780300735184904) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114908697043081) (lf 878301993096364056) (lf 9224263857341322543172) (lf 114908697043081)) (node (lf 9150418326558640242840) (lf 7526974227183351070744) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65426781003847) (lf 725160913396727822) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372081034555501134042) (lf 9224254819355742208012) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7969822190145161576584) (lf 819747502097350696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 401441) (lf 7822257242551085383708) (lf 401441) (lf 401441)) (node (lf 138003407855819) (lf 115459526115366) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293455) (lf 9224281842053018107918) (lf 3293455) (lf 3293455))) (node (node (lf 10846928735012546469894) (lf 954862087988478004) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 119310502125765) (lf 9298140884738121613342) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990891) (lf 141304022384748) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 82466727837718) (lf 3408193) (lf 3408193)))) (node (node (node (lf 112710479093899) (lf 3359103) (lf 1126015363751493670) (lf 112710479093899)) (node (lf 103366442524820) (lf 1080983768276009050) (lf 103366442524820) (lf 103366442524820)) (node (lf 14027448465) (lf 9298276023513268551766) (lf 14027448465) (lf 14027448465)) (node (lf 9298262528114529304756) (lf 1098953083654569992) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136316053) (lf 878288799225069596) (lf 7748542346939895201862) (lf 117110136316053)) (node (lf 4094124085) (lf 8855211858086892765208) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631447) (lf 141296774479886) (lf 122609976631447) (lf 122609976631447)) (node (lf 140754468896956) (lf 666610812726706190) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 87971467526284) (lf 1134999476013858856) (lf 87971467526284) (lf 87971467526284)) (node (lf 2105505) (lf 6346436652957855711262) (lf 2105505) (lf 2105505)) (node (lf 1826911) (lf 10805379122) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 7453160227091591118868) (lf 3473689) (lf 3473689))) (node (node (lf 3959808045) (lf 963870386754863158) (lf 3959808045) (lf 3959808045)) (node (lf 181425459003467) (lf 8855256905078282829868) (lf 181425459003467) (lf 181425459003467)) (node (lf 7584161865) (lf 639585917232857096) (lf 7584161865) (lf 7584161865)) (node (lf 3195211) (lf 1107967979624480790) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 1335435) (lf 3457357) (lf 9002893895968383074326) (lf 1335435)) (node (lf 1417261) (lf 1116992774085738550) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456770) (lf 7527172396562072010796) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66527500509225) (lf 9002650693891923230728) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552966797) (lf 3506559) (lf 134148204101670) (lf 112711552966797)) (node (lf 1098981675520925844) (lf 1135039058432458864) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027399313) (lf 9372063002007264231514) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511223) (lf 639588115450806284) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 116560313417877) (lf 810737553593761820) (lf 9076743949046417866822) (lf 116560313417877)) (node (lf 4094074909) (lf 9371765728147973521432) (lf 4094074909) (lf 4094074909)) (node (lf 122609976533143) (lf 1157560353694859278) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093889002893577273406) (lf 666610817424326670) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 2080563215) (lf 810742501865848876) (lf 2080563215) (lf 2080563215)) (node (lf 1728707) (lf 7895963155152276619294) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 135250735710258) (lf 6376054863) (lf 6376054863)) (node (lf 3277083) (lf 9224047658170929299476) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 9076743922658138800150) (lf 4764803079)) (node (lf 4228243495) (lf 1135009371618508858) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 9372080995515052818484) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654084772046) (lf 7305586267904576503816) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 96216999387275) (lf 900827137522073616) (lf 108858631045170) (lf 96216999387275)) (node (lf 104465954168982) (lf 7822122127965194256400) (lf 104465954168982) (lf 104465954168982)) (node (lf 48933972369477) (lf 74775448043528) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440393833) (lf 675616912469835788) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10256777044239291965446) (lf 756694358199435294) (lf 1098989367538319434) (lf 10256777044239291965446)) (node (lf 1564735) (lf 7600770212876601507868) (lf 1564735) (lf 1564735)) (node (lf 5973385241) (lf 1157562553120800788) (lf 5973385241) (lf 5973385241)) (node (lf 2105593) (lf 945833992576614414) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843072142) (lf 1135001675037114412) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1026937276964839618) (lf 6862999530218191224862) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9371950412022486253726) (lf 108862456528966) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326245) (lf 81371108622356) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869319544422404) (lf 3482023) (lf 135247849472038) (lf 79791760605869319544422404)) (node (lf 7583703057) (lf 954875282128011340) (lf 7583703057) (lf 7583703057)) (node (lf 114912858267791) (lf 8043744288718243676218) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 882780298319118344) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907356971112272592904) (lf 734173610880778264) (lf 134148204068914) (lf 82209907356971112272592904)) (node (lf 8120639513) (lf 7822230214356251344912) (lf 8120639513) (lf 8120639513)) (node (lf 119311307415701) (lf 882794047046451212) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727731871803) (lf 909804095509250060) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107194376) (lf 963877533244899358) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292319) (lf 9297933718055750565916) (lf 12819292319) (lf 12819292319)) (node (lf 6241869899) (lf 1107967980363235350) (lf 6241869899) (lf 6241869899)) (node (lf 3547567) (lf 882783599538503694) (lf 3547567) (lf 3547567))) (node (node (lf 160531650772996) (lf 1116988376039227438) (lf 160531650772996) (lf 160531650772996)) (node (lf 1646665) (lf 9150422816960100646942) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 1108000967859552338) (lf 1826977) (lf 1826977)) (node (lf 3162419) (lf 909808495569223700) (lf 3162419) (lf 3162419)))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 1126008766681628710) (lf 24740957921293)) (node (lf 3825639475) (lf 1080980469741125716) (lf 3825639475) (lf 3825639475)) (node (lf 7583965263) (lf 9371900864724097204300) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028021) (lf 891787499989942280) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252833928) (lf 927831143637172248) (lf 9224281871739832057924) (lf 7674638256168252833928)) (node (lf 483379) (lf 6346391613663047041048) (lf 483379) (lf 483379)) (node (lf 103366625961301253300994070) (lf 78068681285646) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072701) (lf 9076689873965052117004) (lf 2072701) (lf 2072701))) (node (node (lf 6107389983) (lf 900827139132686376) (lf 6107389983) (lf 6107389983)) (node (lf 1564833) (lf 9297996768450533867548) (lf 1564833) (lf 1564833)) (node (lf 137453652033738) (lf 17247862822) (lf 137453652033738) (lf 137453652033738)) (node (lf 3490065) (lf 9224317870850037137422) (lf 3490065) (lf 3490065))) (node (node (lf 7046766631) (lf 981891933230809140) (lf 7046766631) (lf 7046766631)) (node (lf 119310502109321) (lf 7822230227550390878248) (lf 119310502109321) (lf 119310502109321)) (node (lf 1597603) (lf 5460866824533992112136) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 82470351716374) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1409359877) (lf 3162451) (lf 891795196571336726) (lf 1409359877)) (node (lf 368653) (lf 900822190994817082) (lf 368653) (lf 368653)) (node (lf 1679437) (lf 8855401020266358947884) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 666607514191822856) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828892453707914) (lf 734172510832263184) (lf 1126034055449444390) (lf 918828892453707914)) (node (lf 31339772698647) (lf 1144050655733727352) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033618231379) (lf 88520619204628) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 639588119879991308) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650343447) (lf 900809546141335580) (lf 1107994367903989830) (lf 30238650343447)) (node (lf 8389107741) (lf 8043618169236979400728) (lf 8389107741) (lf 8389107741)) (node (lf 8191327264458147414166) (lf 81372517810196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114816735) (lf 675618012786769934) (lf 17114816735) (lf 17114816735))) (node (node (lf 6375596047) (lf 900814494413422636) (lf 6375596047) (lf 6375596047)) (node (lf 46734143692805) (lf 6862963501421172195358) (lf 46734143692805) (lf 46734143692805)) (node (lf 6375989279) (lf 891820487016497220) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 909808493555662868) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617434119) (lf 3440993) (lf 1107967979624923158) (lf 2617434119)) (node (lf 12819226767) (lf 927851485340483656) (lf 12819226767) (lf 12819226767)) (node (lf 114362968260748) (lf 9371846809433940754486) (lf 114362968260748) (lf 114362968260748)) (node (lf 139653681889454) (lf 9076473698983914684424) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 113811198713999) (lf 954852740864573456) (lf 1126008766681628722) (lf 113811198713999)) (node (lf 1107989974287310998) (lf 6198817656675055681552) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327135158293) (lf 74773770280968) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 9076473701182937939980) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118209782210711) (lf 783715955963707422) (lf 9224480033421971603530) (lf 118209782210711)) (node (lf 8523341883) (lf 8855148809891132719132) (lf 8523341883) (lf 8523341883)) (node (lf 14564384981) (lf 882794047717539862) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 1107963581577871374) (lf 3227907) (lf 3227907))) (node (node (lf 270361) (lf 819750800632234030) (lf 270361) (lf 270361)) (node (lf 43435608825863) (lf 8043591150937750011934) (lf 43435608825863) (lf 43435608825863)) (node (lf 1056863) (lf 1107994370789785670) (lf 1056863) (lf 1056863)) (node (lf 3506473) (lf 7453367392674450538516) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110512261243017) (lf 3277173) (lf 945863679390810150) (lf 110512261243017)) (node (lf 16174686383) (lf 981896882039767116) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 9298140900131284402234) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 74774038855688) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79724190736521) (lf 774708756306296856) (lf 137447141638194) (lf 79724190736521)) (node (lf 16711622839) (lf 9372026932528314974224) (lf 16711622839) (lf 16711622839)) (node (lf 972894631594852500) (lf 88520082128908) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140204713140459) (lf 1098955282677383180) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 101715094462601) (lf 1116982328389730334) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325151) (lf 7822230220953321111580) (lf 17114325151) (lf 17114325151)) (node (lf 67626072694859) (lf 108862456250406) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195149) (lf 891790798524825614) (lf 3195149) (lf 3195149))) (node (node (lf 25841275035655) (lf 878301994975412276) (lf 25841275035655) (lf 25841275035655)) (node (lf 57729259986953) (lf 8043681222930297585694) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105553) (lf 135247849914401) (lf 2105553) (lf 2105553)) (node (lf 3326259) (lf 9076743921558627172372) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9887652997286160605188) (lf 3342715) (lf 1098989367538040870) (lf 9887652997286160605188)) (node (lf 3557187605) (lf 981902377450422358) (lf 3557187605) (lf 3557187605)) (node (lf 5436448785) (lf 9372026965513663807564) (lf 5436448785) (lf 5436448785)) (node (lf 139104664461493) (lf 909801898767892488) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801155093) (lf 981874339165716504) (lf 9076743947946906239044) (lf 46732801155093)) (node (lf 12752224443) (lf 8043492068447412797464) (lf 12752224443) (lf 12752224443)) (node (lf 135804250415315) (lf 891790796242821134) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852675792889672658419772) (lf 945832894810177548) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 155037179789342) (lf 954855490918711336) (lf 155037179789342) (lf 155037179789342)) (node (lf 1548449) (lf 8043735265026314502172) (lf 1548449) (lf 1548449)) (node (lf 6241869853) (lf 141304022384678) (lf 6241869853) (lf 6241869853)) (node (lf 3293461) (lf 1125977980356329486) (lf 3293461) (lf 3293461))) (node (node (lf 89464347826477860678582280) (lf 1144013272338382900) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 972888033719779464) (lf 8043618178033072422952) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974953) (lf 7453115184498247565320) (lf 974953) (lf 974953)) (node (lf 3293509) (lf 882787994900512790) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 106501) (lf 3342675) (lf 9224263832052555104278) (lf 106501)) (node (lf 103365905588364) (lf 954865386523361338) (lf 103365905588364) (lf 103365905588364)) (node (lf 59928551710789) (lf 8043618181331607306286) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639371844329504812) (lf 7748299118475156291592) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 25840603766799) (lf 878294295977984016) (lf 945863679390810162) (lf 25840603766799)) (node (lf 30239992635415) (lf 5829855753602429288464) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823505596499) (lf 17247862817) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672183) (lf 666609714020384780) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47830836371463) (lf 954870333855924252) (lf 9224471024023693590598) (lf 47830836371463)) (node (lf 16980091067) (lf 9372080980121890029592) (lf 16980091067) (lf 16980091067)) (node (lf 9076798001593970114710) (lf 909815645347594260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 7748308128972945932302) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52231030431767) (lf 927836092177694764) (lf 52231030431767) (lf 52231030431767)) (node (lf 1459212463588810756) (lf 7822194193255813709854) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587355) (lf 141300398391364) (lf 17114587355) (lf 17114587355)) (node (lf 3440927) (lf 1098959680723795988) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 9224480004834669281302) (lf 13745036271623)) (node (lf 3288719401) (lf 963880284506996808) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 9372026953419035902006) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161131920359472) (lf 891787497707978760) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 927828394321764490) (lf 981874338628845584) (lf 1098989367538040882) (lf 927828394321764490)) (node (lf 3825655849) (lf 6862900443329807499280) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726248130400518164) (lf 725157614727577612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315284696) (lf 945832893064986636) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 963870386419859607) (lf 819744752982736926) (lf 9076897078030818508882) (lf 963870386419859607)) (node (lf 4228243487) (lf 6641584557038233780252) (lf 4228243487) (lf 4228243487)) (node (lf 14564368585) (lf 909815645481811990) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 78072305303566) (lf 3293443) (lf 3293443))) (node (node (lf 1319065) (lf 918829992434565166) (lf 1319065) (lf 1319065)) (node (lf 47834057990151) (lf 9371765731446508404766) (lf 47834057990151) (lf 47834057990151)) (node (lf 729169) (lf 111061479817290) (lf 729169) (lf 729169)) (node (lf 3244331) (lf 9002893894868871446548) (lf 3244331) (lf 3244331)))) (node (node (node (lf 109962438312073) (lf 3375481) (lf 1107993268392067110) (lf 109962438312073)) (node (lf 11879653521) (lf 954876381639639118) (lf 11879653521) (lf 11879653521)) (node (lf 14966972615) (lf 8855355999663247949896) (lf 14966972615) (lf 14966972615)) (node (lf 1675407239156768820) (lf 7305793433487435923464) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 114908697059465) (lf 810737553325326360) (lf 891820485338775620) (lf 114908697059465)) (node (lf 12416524441) (lf 6420169582758764707864) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 1157559254048997388) (lf 1761367) (lf 1761367)) (node (lf 140204578857179) (lf 7748515293456293724172) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 119307280490633) (lf 783718705078321192) (lf 119307280490633) (lf 119307280490633)) (node (lf 1056831) (lf 9371765730346996776988) (lf 1056831) (lf 1056831)) (node (lf 122610245066955) (lf 111061479538726) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 7748542316153569624078) (lf 3326221) (lf 3326221))) (node (node (lf 3691372583) (lf 918833290969448500) (lf 3691372583) (lf 3691372583)) (node (lf 99135754527527676485877768) (lf 8043744273325080887326) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990885) (lf 141303619682412) (lf 1990885) (lf 1990885)) (node (lf 3522871) (lf 1125981278891212820) (lf 3522871) (lf 3522871)))) (node (node (node (lf 95117487743115) (lf 3473789) (lf 115455969345574) (lf 95117487743115)) (node (lf 7852171285) (lf 1135024764781297750) (lf 7852171285) (lf 7852171285)) (node (lf 14027448525) (lf 9298276019115222040654) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040563618513076) (lf 945830695518486536) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182981059645553156100) (lf 1134996726496591896) (lf 1126007667170279492) (lf 10182981059645553156100)) (node (lf 16778756283) (lf 7895963151853741735960) (lf 16778756283) (lf 16778756283)) (node (lf 135804250415255) (lf 945844441963970574) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067245757) (lf 1098955282677858316) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6241361933) (lf 981877088682983464) (lf 6241361933) (lf 6241361933)) (node (lf 2105529) (lf 9371927859933582409756) (lf 2105529) (lf 2105529)) (node (lf 8389369933) (lf 141300532297778) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 675621311321653268) (lf 3375385) (lf 3375385))) (node (node (lf 12349415560) (lf 918834390481076278) (lf 12349415560) (lf 12349415560)) (node (lf 50033081294923) (lf 9372080988917983051816) (lf 50033081294923) (lf 50033081294923)) (node (lf 974887) (lf 5460875831733246869512) (lf 974887) (lf 974887)) (node (lf 3490121) (lf 82470351814678) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 565253) (lf 3539285) (lf 9076707893861119770646) (lf 565253)) (node (lf 12617883788) (lf 981891933633462330) (lf 12617883788) (lf 12617883788)) (node (lf 59928551661581) (lf 7822257255745224917044) (lf 59928551661581) (lf 59928551661581)) (node (lf 16174932143) (lf 9076464691784659927048) (lf 16174932143) (lf 16174932143))) (node (node (lf 43432789794823) (lf 819744752043212816) (lf 1107993268392067122) (lf 43432789794823)) (node (lf 93696104730989123407855638) (lf 7822104113566684741648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089988771796639938) (lf 666607520298729480) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1144050661371822262) (lf 666609717644263436) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10256777031044749778950) (lf 1080953531236483100) (lf 111057923014730) (lf 10256777031044749778950)) (node (lf 12684992669) (lf 6641539521041959993372) (lf 12684992669) (lf 12684992669)) (node (lf 8120901719) (lf 1157559254585868308) (lf 8120901719) (lf 8120901719)) (node (lf 1056889) (lf 78068681326606) (lf 1056889) (lf 1056889))) (node (node (lf 855771900802154638) (lf 963877534184423468) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8412670172896167502018) (lf 7527055295275178770462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967038111) (lf 909835985037639750) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 891794094777843732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 115454224252966) (lf 40133852274697)) (node (lf 3288702993) (lf 1135017068199903304) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 8043699252721969889338) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 74774038757384) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 1134996725959720976) (lf 1098993765584617522) (lf 1187857)) (node (lf 3825639449) (lf 6862963493724590800912) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319301) (lf 725162012774154252) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410180837560) (lf 1107962482066243596) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 84626873552489231146975240) (lf 918823944785068062) (lf 135247849947240) (lf 84626873552489231146975240)) (node (lf 12819325103) (lf 6862963500321660567580) (lf 12819325103) (lf 12819325103)) (node (lf 14564270233) (lf 88520753250326) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 7305793436785970806798) (lf 3416479) (lf 3416479))) (node (node (lf 3557105669) (lf 963877534318641198) (lf 3557105669) (lf 3557105669)) (node (lf 963883583378350274) (lf 7822257243650597011486) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 106390194915959185433296928) (lf 1157562556744679498) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359023) (lf 891794097328144404) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13624270987) (lf 3473785) (lf 108858631045158) (lf 13624270987)) (node (lf 168228903354419) (lf 1117005968225271886) (lf 168228903354419) (lf 168228903354419)) (node (lf 8191291231262545068174) (lf 9371927884122838220872) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104664576213) (lf 882780301003620360) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114910844559497) (lf 837759151089598488) (lf 7748542345840383574084) (lf 114910844559497)) (node (lf 1531963) (lf 7600761203478323494936) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 675618011645919246) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372081034555501134010) (lf 7453376395475658784780) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7969822190145161560200) (lf 878301994170105896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 96718788214909369626001440) (lf 7896044218846057807900) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1126021967331868874) (lf 6979633185) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375377) (lf 945833994053369870) (lf 3375377) (lf 3375377))) (node (node (lf 1384489) (lf 954870335466537012) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 9371927861033094037534) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925315) (lf 1108019659557224564) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 882787994900414486) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112711552835723) (lf 3383707) (lf 7248609318) (lf 112711552835723)) (node (lf 134153036562613) (lf 1080983770423492698) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027432137) (lf 9372081014206750490710) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040562678857908) (lf 1107960283043528712) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 117110136348821) (lf 756694358065217564) (lf 909835983359918150) (lf 117110136348821)) (node (lf 4094124077) (lf 6715425574329711493144) (lf 4094124077) (lf 4094124077)) (node (lf 135804116164807) (lf 88520216379406) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089087) (lf 666610813532012558) (lf 2089087) (lf 2089087))) (node (node (lf 103364831715476) (lf 1144006675268616232) (lf 103364831715476) (lf 103364831715476)) (node (lf 9445588753034933305504) (lf 6420223629252828135454) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 17247830066) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 7748308132271480815636) (lf 3490073) (lf 3490073))) (node (node (lf 163831125229612) (lf 963877534855512118) (lf 163831125229612) (lf 163831125229612)) (node (lf 181425459019851) (lf 9371765739143089799212) (lf 181425459019851) (lf 181425459019851)) (node (lf 8121032745) (lf 7231763262812585050120) (lf 8121032745) (lf 8121032745)) (node (lf 3244363) (lf 7305793441184017317910) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 1597579) (lf 3359055) (lf 9076680872263355498518) (lf 1597579)) (node (lf 401453) (lf 1135007172595253302) (lf 401453) (lf 401453)) (node (lf 8634004080183119200394) (lf 9371864818334892130348) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056427) (lf 9076437670186895654920) (lf 2056427) (lf 2056427))) (node (node (lf 774704907479523466) (lf 3539327) (lf 135247849947174) (lf 774704907479523466)) (node (lf 1499191) (lf 1144046257687216240) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 9372081016405773746266) (lf 16174948497) (lf 16174948497)) (node (lf 66528440148023) (lf 639588116256112652) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 954862087519273109) (lf 819744752848519196) (lf 9224317901636362715206) (lf 954862087519273109)) (node (lf 8389107765) (lf 7527109335172172431384) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068439) (lf 1157562552718147598) (lf 135804653068439) (lf 135804653068439)) (node (lf 14093889002893308837950) (lf 9002677718788222386190) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 4228112407) (lf 819749701120606252) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8043537107742221467678) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 137449758998578) (lf 8523604055) (lf 8523604055)) (node (lf 3293467) (lf 81367216209940) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 9224317875248083648534) (lf 1543626759)) (node (lf 3154436111) (lf 1144016570873266234) (lf 3154436111) (lf 3154436111)) (node (lf 114912724033677) (lf 8043618185729653817398) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654084772014) (lf 7453160220494521352200) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 113809185431691) (lf 918823943845543952) (lf 108858899480626) (lf 113809185431691)) (node (lf 135252682408119) (lf 7895909104260166680592) (lf 135252682408119) (lf 135252682408119)) (node (lf 51132995625029) (lf 88519813251080) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950812216) (lf 675616913275142156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 100615985504407) (lf 878294296917508126) (lf 1107996566927278154) (lf 100615985504407)) (node (lf 4228341815) (lf 7822131141761518780444) (lf 4228341815) (lf 4228341815)) (node (lf 8120901705) (lf 88520752676886) (lf 8120901705) (lf 8120901705)) (node (lf 2105585) (lf 78072305205262) (lf 2105585) (lf 2105585))) (node (node (lf 1318945) (lf 1144008874291871788) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 7379508364282998194206) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 141300532576326) (lf 778333) (lf 778333)) (node (lf 3211559) (lf 1098959680723894292) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001391241) (lf 3506545) (lf 137447141163046) (lf 92919001391241)) (node (lf 11879702701) (lf 954875284275494988) (lf 11879702701) (lf 11879702701)) (node (lf 14027448463) (lf 9150548933142830039098) (lf 14027448463) (lf 14027448463)) (node (lf 16846315731) (lf 891787497708077064) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 878288798956634136) (lf 135247849914418) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 9371765723749927010320) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771093) (lf 891789696731193356) (lf 134704738771093) (lf 134704738771093)) (node (lf 69827243499579) (lf 945832893065084940) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84122774184073) (lf 981874339568369694) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325175) (lf 9371720694350722990108) (lf 17114325175) (lf 17114325175)) (node (lf 8255152219) (lf 1125988427595989014) (lf 8255152219) (lf 8255152219)) (node (lf 3211529) (lf 9076680867865308987406) (lf 3211529) (lf 3211529))) (node (node (lf 160532187643908) (lf 1135002774548742190) (lf 160532187643908) (lf 160532187643908)) (node (lf 48933166964805) (lf 9297996769550045495326) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777873) (lf 1157562557281550418) (lf 1777873) (lf 1777873)) (node (lf 3227955) (lf 9076707892761608142868) (lf 3227955) (lf 3227955)))) (node (node (node (lf 42333143965709) (lf 3244411) (lf 945866977925742630) (lf 42333143965709)) (node (lf 4094074931) (lf 1117009266760155220) (lf 4094074931) (lf 4094074931)) (node (lf 5436465169) (lf 9298140910026889052236) (lf 5436465169) (lf 5436465169)) (node (lf 136905641205973) (lf 891787500258377736) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220629) (lf 954852741401444376) (lf 945863680867319876) (lf 1220629)) (node (lf 8254873651) (lf 6420178589958019465240) (lf 8254873651) (lf 8254873651)) (node (lf 103367511432038939215151126) (lf 88520215904270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727732084845) (lf 9224263826554996965388) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 155035032076316) (lf 918826693899681832) (lf 155035032076316) (lf 155035032076316)) (node (lf 2105535) (lf 9371783744745506291740) (lf 2105535) (lf 2105535)) (node (lf 6241869909) (lf 135247849373729) (lf 6241869909) (lf 6241869909)) (node (lf 3522833) (lf 78072574181390) (lf 3522833) (lf 3522833))) (node (node (lf 3288670217) (lf 1080962877555081268) (lf 3288670217) (lf 3288670217)) (node (lf 972891882211819716) (lf 7896026211044618059816) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1089999767986520226) (lf 630578717172793352) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3178821) (lf 82470620151830) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 73733) (lf 3227987) (lf 891795196839772182) (lf 73733)) (node (lf 892973) (lf 900827140340645946) (lf 892973) (lf 892973)) (node (lf 44535388921925) (lf 9372026947921477763116) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930605) (lf 666607514997129224) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828892453732493) (lf 734173610343907344) (lf 1126035154961088550) (lf 918828892453732493)) (node (lf 34638307680295) (lf 1144052854756982908) (lf 34638307680295) (lf 34638307680295)) (node (lf 1522266157846528083) (lf 17247289377) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 7986667575) (lf 639588120148426764) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836387863) (lf 918823944650850332) (lf 1126008766681907270) (lf 47830836387863)) (node (lf 12685107381) (lf 9371864807339775852568) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571222) (lf 88520618557460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114816703) (lf 7231799294908138962958) (lf 17114816703) (lf 17114816703))) (node (node (lf 6375858207) (lf 900827139401121836) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128261) (lf 7379472335485979164702) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523603999) (lf 1157533969039278148) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 945837291111497748) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 1125982378402840598) (lf 4764917767)) (node (lf 104465417232526) (lf 954873083104755784) (lf 104465417232526) (lf 104465417232526)) (node (lf 112713499443340) (lf 9371864823832450269238) (lf 112713499443340) (lf 112713499443340)) (node (lf 1974385) (lf 9224047651573859532808) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955787) (lf 954870333050617872) (lf 945866977925742642) (lf 113810124955787)) (node (lf 135252682399894) (lf 6346391609265000529936) (lf 135252682399894) (lf 135252682399894)) (node (lf 64327135043605) (lf 88519813693448) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554745) (lf 76969169698828) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100066162573463) (lf 878297595452440606) (lf 115455969525842) (lf 100066162573463)) (node (lf 4228309039) (lf 9150296715071022415900) (lf 4228309039) (lf 4228309039)) (node (lf 14564384969) (lf 882787998994300950) (lf 14564384969) (lf 14564384969)) (node (lf 3252619) (lf 1125977980355788814) (lf 3252619) (lf 3252619))) (node (node (lf 270353) (lf 837765199141748782) (lf 270353) (lf 270353)) (node (lf 5839069255) (lf 6863008537417445982238) (lf 5839069255) (lf 5839069255)) (node (lf 778273) (lf 1157540566511796298) (lf 778273) (lf 778273)) (node (lf 3522857) (lf 7748515297854340235284) (lf 3522857) (lf 3522857)))) (node (node (node (lf 92369178460297) (lf 3309941) (lf 107759119400998) (lf 92369178460297)) (node (lf 11879686313) (lf 1080976071694614604) (lf 11879686313) (lf 11879686313)) (node (lf 14966972619) (lf 9371927876426256826426) (lf 14966972619) (lf 14966972619)) (node (lf 66528305913909) (lf 1098953083654127624) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 97316511015053) (lf 878296495538143256) (lf 1108019656671526962) (lf 97316511015053)) (node (lf 12416622761) (lf 9372080975723843518480) (lf 12416622761) (lf 12416622761)) (node (lf 1098997070630109332) (lf 141296640262156) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140204713140443) (lf 1107962482066341900) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 119307280507017) (lf 1134996726899245086) (lf 119307280507017) (lf 119307280507017)) (node (lf 516153) (lf 8043591149838238384156) (lf 516153) (lf 516153)) (node (lf 6107586635) (lf 108860308766758) (lf 6107586635) (lf 6107586635)) (node (lf 3244301) (lf 891790798793261070) (lf 3244301) (lf 3244301))) (node (node (lf 3154452519) (lf 837768497676632116) (lf 3154452519) (lf 3154452519)) (node (lf 44535120437257) (lf 7896125284738862252062) (lf 44535120437257) (lf 44535120437257)) (node (lf 1712289) (lf 141303753916520) (lf 1712289) (lf 1712289)) (node (lf 3391797) (lf 81371109064724) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9887797121270329483268) (lf 3391869) (lf 1107996566926999590) (lf 9887797121270329483268)) (node (lf 7852171315) (lf 1080981569252753494) (lf 7852171315) (lf 7852171315)) (node (lf 7583965257) (lf 9298276018015710412876) (lf 7583965257) (lf 7583965257)) (node (lf 139104664330421) (lf 9002920909869565952008) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46731190509573) (lf 981891931351760920) (lf 9224317900536851087428) (lf 46731190509573)) (node (lf 137451705696443) (lf 6641584554839210524696) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748119) (lf 891801246435426318) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672658288700) (lf 76973062553612) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 954870334661230632) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 8855419025868775440412) (lf 2105533) (lf 2105533)) (node (lf 6241820749) (lf 107762944606258) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 1098956382189486094) (lf 3211543) (lf 3211543))) (node (node (lf 101166882300040) (lf 1144021519816441908) (lf 101166882300040) (lf 101166882300040)) (node (lf 972891882211819656) (lf 9371846801737359360040) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 860231) (lf 630578721601978376) (lf 860231) (lf 860231)) (node (lf 3342661) (lf 891795194289471510) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 4630618117) (lf 3391829) (lf 7748542320551616135190) (lf 4630618117)) (node (lf 12617908397) (lf 963872585778118714) (lf 12617908397) (lf 12617908397)) (node (lf 42336231399437) (lf 9372026949020989390894) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441399271468) (lf 666607518621007880) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43432789811215) (lf 774708755769425936) (lf 107759119401010) (lf 43432789811215)) (node (lf 65424633258023) (lf 6346364587667236257808) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953392339) (lf 725156514947497992) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775308983) (lf 7231790286609372577804) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447049751) (lf 963859940924637212) (lf 9224480031222948347974) (lf 47832447049751)) (node (lf 12685058221) (lf 6198817663272125448220) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 88520618999828) (lf 1777753) (lf 1777753)) (node (lf 2105473) (lf 675618016410648590) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550765582) (lf 954857689941966892) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463857246212) (lf 7895981169550786134046) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967070879) (lf 1157562556342026308) (lf 14967070879) (lf 14967070879)) (node (lf 3473695) (lf 1107966880112754708) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133315338247) (lf 3178861) (lf 107756703334438) (lf 40133315338247)) (node (lf 3288719377) (lf 981894680869027912) (lf 3288719377) (lf 3288719377)) (node (lf 12322848423588720623686) (lf 9372062982216054931510) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 111225898279994892218925104) (lf 909801896485896200) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 927837190414786698) (lf 981891930814890000) (lf 1107996566926999602) (lf 927837190414786698)) (node (lf 3825655833) (lf 7526983229984559317008) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 666609712879534092) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410315284664) (lf 76972793577484) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117659959279767) (lf 837759151492251678) (lf 9224471030620763357266) (lf 117659959279767)) (node (lf 8523341871) (lf 6715371533333206204444) (lf 8523341871) (lf 8523341871)) (node (lf 16711885013) (lf 88520753217558) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 1098956382189010958) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 927837191689322542) (lf 1319057) (lf 1319057)) (node (lf 5302181895) (lf 7379535385880762466334) (lf 5302181895) (lf 5302181895)) (node (lf 1056857) (lf 141300801044554) (lf 1056857) (lf 1056857)) (node (lf 3260715) (lf 9076680871163843870740) (lf 3260715) (lf 3260715)))) (node (node (node (lf 900812294652559497) (lf 3408249) (lf 1126007667169984550) (lf 900812294652559497)) (node (lf 16174686377) (lf 963883580894396494) (lf 16174686377) (lf 16174686377)) (node (lf 122609439662223) (lf 9298077857433082495048) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675405039931916340) (lf 7453367386077380771848) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 114910844559503) (lf 878300893584719896) (lf 891820485607211076) (lf 114910844559503)) (node (lf 16711622825) (lf 6862891440528599253016) (lf 16711622825) (lf 16711622825)) (node (lf 48934106488855) (lf 1107974028415385612) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204578660539) (lf 882782499758440460) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7969714099905612644488) (lf 810740302842593320) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 466993) (lf 7379535384781250838556) (lf 466993) (lf 466993)) (node (lf 138003676356819) (lf 141300800765990) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211535) (lf 909805197034340366) (lf 3211535) (lf 3211535))) (node (node (lf 3154436103) (lf 918841538447507508) (lf 3154436103) (lf 3154436103)) (node (lf 99135754527527676485861384) (lf 8855419026968287068190) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876163) (lf 141303753916524) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1098959680724369428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112709673787531) (lf 3506557) (lf 1098993765584617510) (lf 112709673787531)) (node (lf 93091568025198314593337364) (lf 1144031964036055126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027448521) (lf 9372081009808703979598) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618382004) (lf 945830695786921992) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 99516339658901) (lf 1144003925751349272) (lf 1098986069003436100) (lf 99516339658901)) (node (lf 16778772667) (lf 6862963498122637312024) (lf 16778772667) (lf 16778772667)) (node (lf 122609976631495) (lf 1157540562485264398) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609606975676) (lf 1107962482066817036) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663781805736230924) (lf 1080956280485314600) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 9372062967922403770396) (lf 1450145) (lf 1450145)) (node (lf 6241755165) (lf 111055640870945) (lf 6241755165) (lf 6241755165)) (node (lf 3408153) (lf 7231799298206673846292) (lf 3408153) (lf 3408153))) (node (node (lf 101166882300040) (lf 927841589735833654) (lf 101166882300040) (lf 101166882300040)) (node (lf 1486237360290627659) (lf 6862999537914772619308) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 581671) (lf 5534662808028219293704) (lf 581671) (lf 581671)) (node (lf 3539273) (lf 82470620250134) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1006706695) (lf 3359063) (lf 9224281846451064619030) (lf 1006706695)) (node (lf 103365905588364) (lf 1080966176089964602) (lf 103365905588364) (lf 103365905588364)) (node (lf 100344827939109294114897932) (lf 8043618184630142189620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114685647) (lf 9224038644374604775432) (lf 17114685647) (lf 17114685647))) (node (node (lf 43433863667727) (lf 837759150552727568) (lf 1126007667169984562) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 5829873768000938803216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1089990970819895490) (lf 725162012505718792) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1117028513516011702) (lf 666609717912698892) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10256777044239291973655) (lf 1116982328255512604) (lf 1098989367538286666) (lf 10256777044239291973655)) (node (lf 16980091053) (lf 6862900449926877265948) (lf 16980091053) (lf 16980091053)) (node (lf 5973401625) (lf 1107966880112713748) (lf 5973401625) (lf 5973401625)) (node (lf 1056881) (lf 882783596853903374) (lf 1056881) (lf 1056881))) (node (node (lf 999887088878010510) (lf 981879287706239020) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 954875284611965122) (lf 7822203200455068467230) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114587343) (lf 1157536168196784198) (lf 17114587343) (lf 17114587343)) (node (lf 3227941) (lf 909808493555761172) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 6979731494) (lf 40134926016521)) (node (lf 7583703085) (lf 1144024267454660680) (lf 7583703085) (lf 7583703085)) (node (lf 14027448523) (lf 9298077849736501100602) (lf 14027448523) (lf 14027448523)) (node (lf 16846332147) (lf 1098953083654029320) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 1144003925214478352) (lf 1108000964973576242) (lf 9346855575561)) (node (lf 8120639541) (lf 7527046280379342618640) (lf 8120639541) (lf 8120639541)) (node (lf 117112149942421) (lf 88520081588236) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 1125976880844161036) (lf 2056315) (lf 2056315))) (node (node (lf 84628054144109948558278664) (lf 927831144039825438) (lf 137447141638248) (lf 84628054144109948558278664)) (node (lf 12819325087) (lf 7527046286976412385308) (lf 12819325087) (lf 12819325087)) (node (lf 16711884953) (lf 141297311383574) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 7453367389375915655182) (lf 3449251) (lf 3449251))) (node (node (lf 3557138437) (lf 981880387217866798) (lf 3557138437) (lf 3557138437)) (node (lf 113263121064130) (lf 7896044219945569435678) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827033) (lf 115459526295634) (lf 1827033) (lf 1827033)) (node (lf 3457327) (lf 9002902902068126203924) (lf 3457327) (lf 3457327)))) (node (node (node (lf 111060205011083) (lf 3506553) (lf 108858899480614) (lf 111060205011083)) (node (lf 168229171789875) (lf 1135020366734786638) (lf 168229171789875) (lf 168229171789875)) (node (lf 1712209) (lf 9372026963314640552008) (lf 1712209) (lf 1712209)) (node (lf 139104664576181) (lf 9076680864566774104072) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7674566190327676371080) (lf 878304192119652376) (lf 909834883848290372) (lf 7674566190327676371080)) (node (lf 8254890043) (lf 7895909108658213191704) (lf 8254890043) (lf 8254890043)) (node (lf 65426781003799) (lf 725162012908371982) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372081034554964132026) (lf 891789699013197836) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3959676957) (lf 837761900606865448) (lf 3959676957) (lf 3959676957)) (node (lf 1564861) (lf 8043618171436002656284) (lf 1564861) (lf 1564861)) (node (lf 122060489244874) (lf 10805379110) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408145) (lf 945833994321805326) (lf 3408145) (lf 3408145))) (node (node (lf 3288670247) (lf 963869287243235380) (lf 3288670247) (lf 3288670247)) (node (lf 114912455614601) (lf 9372026940224896368670) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925283) (lf 1157562559563251828) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 891795194289373206) (lf 3473729) (lf 3473729)))) (node (node (node (lf 95118293082253) (lf 3408255) (lf 134148204068902) (lf 95118293082253)) (node (lf 1098981675520925844) (lf 1117012567442522202) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16174948557) (lf 9298239996915272777818) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 1125974681821446152) (lf 2023543) (lf 2023543))) (node (node (lf 98966516727957) (lf 878294296783290396) (lf 9076707920249398837318) (lf 98966516727957)) (node (lf 4094124061) (lf 6862999526919656341528) (lf 4094124061) (lf 4094124061)) (node (lf 118211661586583) (lf 141296774512654) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093889002893577470046) (lf 7231790287708884205582) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 103364831715468) (lf 1144021519011135528) (lf 103364831715468) (lf 103364831715468)) (node (lf 1614019) (lf 6641584558137745408030) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 17247862834) (lf 6376087631) (lf 6376087631)) (node (lf 3522841) (lf 675621314945531924) (lf 3522841) (lf 3522841))) (node (node (lf 19998818348) (lf 981884785264377910) (lf 19998818348) (lf 19998818348)) (node (lf 120410416455883) (lf 7527109346167288709164) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 7748272096877392019464) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260747) (lf 7453367393773962166294) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p38905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1094619863f04f619d25f5c7210e4e30d43928c370f4a30b42ff8d1906f60dbc667818102e22d521d1c7210e4e30d43928c370f4a30b42ff87231872282c618864b07462faa921cbfd0c1e37221d1c3a30bd2372a5f5c72118621734390872318721c9c61a87a5185a2fac61784310852016c5048a0b00112fae30683891b29205e2f483a48f4b1c843938c350e4630e43d28c2f0c1a490c0198725186e0de41ba8dc90c0207dc5f547a5a48600cc2e685c9238a1c843938c350e4a30dc92b8beb0c020b0c92180330e4630e45048a0b0e2e17342e4837b06ea30c432585230ae21aac42b873d102e49643078bfd0f4a2b1c01d8b0502ba039c25a838724bd49663908725186e1c9c61a925717d618046e44bb580220e4a42cc7230e4230e42bc8727186a11cc12281af0e4a30dc38b837b0d56216439f8761105a031c2de818d012248ac5da5257a48600cc1bc837503f1490e3908725186e1c9c61a837906ea496c3008beb03f21c843938c350e4a30dc92d860117d6012c563804d160a496492b837b06de4984931926517fa0194921526586f20dbc10f52638e461c8461c8727186a0de41b78cd30c1e087c5fe52618e421c9c61a84730e4a30dc29581ad06f60dbc03080cb0ec21d8c39f87410ef21f7c41781450286039c0ca817d16a9065608487230e4230e438b85c306f60d9c2bc830d0b7a0d740ca81a11769496e92d8dc8a4bf10a4218925d80b6002292dc7210e4e30d43918c390c1a30bc3078bfd23972824505837906de472c10f525985860b145f5804d1609495e121824517d6012c5635255985e18346e452538d7e0bca928c24508e618da927c30d0af21aac379924d90ae492e438886e8f4b17341bd8379010603920e0cd911a3200643d281c0a31f1e8c3f6c8270fd91e963d2918f072d1f463e8885b10e549263a2877e986736cc6e987210b8615746e0854d1865491e1068cd299ab1c841b7837b03022d5466a81711a3949161bd836f02fd490e0bf8b548dbf181c36f524185ce45da91fc4951023000c408883b0e612afe20b820d017e2afa91ec5ed1b9148ee27f9196a29709d48a552398a9a124a91bc2e704bd48d6390859f0ba148ce19f81a2a4630cbc159835ca45f0d74354922da3de1f728f6d1ed02ed48ae1b385c3034548462979210a3cf16f48f384b4a44f16f49138702a45316f48d3922790f620a2912c3850a19488e12481f6a4430c4c90fc1b302f948760d9831306760df28f0c30323c1484623b9210a4370d0c1525219a406157a90bc37106c208ba90ac36906c20bb2909c247043548461dd83eea41f0c3c176520d8a6a133a8e9c72723a5482e2e185c506f918ee393863aa413190c8d752078e4a14ec35e52058fb60d728fdc47723f61742901c49b093a191c2b1520187fe10b28ffc37f0745477e8ef835ca3fb18f434e419f8362067a8fdc3db08b947e67c485f51f6d47de14a8f96a3eb190c34d51f385ce09828f8c74510692fce38c871d17e5478e19991e2a3df1cfc42c51ed8b7a1e2c438882aa3d3159c2be91e8a3d70da417651e98a3212342de84b123cf20ac418c871102d1d0e3a188310b7947962df845ca3c70acc34691e186ba469c8efc7d910f721f443d51dd87fe157a3c0c7810edf21943b751db90e21f3a8ecc53b0d75475e0b6880f0f07214c3c151d58a4612d28e9c4830c7547461728cc0a39f216c3e851cd8c86179a8e5c07d0011472618b827ca38f0d7c1b18216833b06c40ce51c587320fc28e1c70f0c5947060d881b515c546fe19d82eca37b0e04004519d86fe46728ddc83b0f6d1cce0b687850e661edc1015161a2c208020adc1b502b5434e21a90d2a37306c419f819ca36f124c8dac3fb23671ff440751b1904e21aa383c7190b0e1c1a8d7c6070bcd46b638486a0877b0e041de51ab8e12181c31251a98e32162c38351a78e321c1a8d2c71b0af20d740bb87db234721c43c551a18e3e18d48cfc35d108621143ef519d897e127a8cdc16d0f0a1ccc3ff83fca333203c433c85310cd0f0e00383c2903f21f440f480790fa201a8cbc3810785465624988130cb21cdc427483790c620da3b9c83b0ee5459e8b383fca3274634101472d8e5a000a8c8c22704051eee8b287828e771cec3dd518f8e761fba8c6c7b90e6b000c39b8734a2e70ff46d1d161040535d630387270e4a1c8c39085c3231a190c36d86dd22e6189434d869d0a860b742af84d5050e112c6ba91770bee368a6bac5f71ae946362fa918c8eaf21943ab518d8be2373a8c5c4ff026d1ff642987fc8f6b00740e4472f8f6a0714397879ea3131cec3d25187870610941d251858f3a1ec28c1c7e7101946060b8801300e14546001915103911da64318768a2ff05c40b5517d84be45d4249517b904e204a8bcc83b102145de24a826122eb204c41387caa2e71c94390837506ce1a6c34e8501054903d60b8801301e945c614b8260a2df1f143cec8630f3945b6137825e8e97218c3a5516b90761f228b4c3fb22cf000c3fe916590a61cb28b1c01d0389456e8ad8392a2c31ee48afc8271001457620a83faa2b71fe43f3c8630fcd4566392872109fa1a6a8abc059019a02da8aac1c722a7000c8a8c79d10c61ca28a7c17100e1453602c8008a29700640e4514990a61ed28a3c4ff09411e9e43287a6a28b11bc12186030c69) (ReplayFast.packedGroup 6 0x39c3248a870e4a1c8438b85cd035615e4186817716d61e34307873f0852304440c8387099247546054bdd97fa46f25b5c57916d62f743794bfd950e1c8c3908a8f134e30e43078bfc992b32543d24cab87020f741d04c4f8b9a10c260bc5e9182d300e0d682c50a56050462086aa97bb21dc3c8c8330f212f2631e85e696eb0f7402a47dba4961f6a438c5cd10e2179a200c40106de0d9c176479b8bd2179a201c79b17ba100a438c5e908611006200887116e9100620083810e461c8431f86dd0bbe00225bac36f06f2085454387230e42314c601860f248d2d9e1cc843095870e04320914690e30bac1728d8888030de41b7821b08011e6e5998b7502ca2d9a3a2c7450f35100e627816117911006200836f06f605fc02e83810b9a0dec1bc842d0f4a2b0c43880e5014e36dc66983bf082e0f746ca440186de0dec0bf85cd06f20384932805f158610042018caa95871e944388ac299c71c8c3908b790e2e170c37986ed0ad61afc2b18b7498a31804161919f0c6d2f760b1815f17b92ff66288bfc99ab0bac1004cab8e4e1c843124ac38e420de41b78cd3043632ac555806b158532ae0338069168d32a61ee8050992b21c46694c89812e33fa607c30d0af21bbc92686a6950f2a1c393872106f20dbc10f8c0f041e1c843938a8706de0de410f9247181d320615f81ab0a5603a40a0478b835a1e2a638c24118c131b601981f898d30dd41b7827a98a31c9439091fc982f1c9439184bd0c8219ca5efc35d02861f743bcc85b0ef12b363ee835c95130dec02c922a950f1c9c3908a8715120024393872106f60de41b3805918a208bc9158c1717be0254566807700ea1e944388c691ac9314639187210e4e32242e1836f06ce016402d8ce31aea0bcc2b18d0718a21b146404c698e4e1c841bc83670122089c1178c1698cb48b41ae4c61835a05140658c5f8ef2216c3b047d590c20a7c3a287d498b308bc31347d390fa1f4a620c85f0efb20cc3be4c3780ba00225f7c12b02b52dae18681768cfb2dac33e8d8f079a3642409c5bd018e1d0441747938e6e20a23a0c7410ec51cde43e8792832b31646e481950bde36aa0cacc59188217545f78c370e6e12748ac84ff03291e2e0a2878b02ed1cde62085d50ba62fbc39187250382098c3908dc31afe372462f869b0d3a1354143825d0f961cdc40984950a861b6c2a88dda98832fbc39187250ce618f46208c59985e1e9261bc7250e46175c2f0867297df1e945f78c2f0982128c6e18d7f186e372462f87250e461c8431e869b0d3a19d426a828704c612448ba825c986f130425185d30baa37246e18c59186e317e2f68dd6986f1c943908c3698b335fc39287230e42065434d869d09aa0a1c24888130e6e1f2c13082dd0dba0b9c6ed41959a7e35fc1ba83670552375c14c8194988348f46eb47d18fa209da61cc7250e420dd41b382a5054e18f461bc5090d352fbe40b85cd0b920f9c5f74c35828e04ca5f7c7a5102e1c9c392872106f20dd442c88711b2a36ac6e483c918be318430081f117dd205e1bf881696d719f41e88b6a97e336ac6e184db1bad21c639387230e4221c45f88c88986715349204bfd9afe375c1ba836717f930be3918721185e18343088c3190b2304a617c7270e461c84644885910e1301e07e867297e3184460948718e4e1c844384b6b8796369a438c60d0c26303a40bc4c9102d1f3e326830704ee1aac3e7887110ad2c168c781c695971d143b34a0b830a33ea3d2c8590e421c94638872318e61c9c636837b06f20dd41b78c070c1e37242ff860118b22fc40fc803300962b2c3d28b6b02fe1c9c3908c6d159611cc3918c73180e183c64a830b047e1c5c030808b160a032c02d875f14161cf443786ec985b1c9439185c90cea070432084cc984317341bd8379011e023402c80e297fb2ff46b24c1b851e46825fec2a7052e06525f5c39316ab463c0e24b0f86ea0dbc13e4b058e4a1c84638872318e60dd41b786490c9a192c6108c65050a039c07e80fb16d62c3c0d58579061a05dc29582c5028a1e2e3c588710eed2b1e3a0884294171afc390872318e6170c1b7836705e6158c62086c518d121661bc836f042d1e960b782050c1e01940478cd28cfb32ac65483c9196119de35583d710ba0e8e42287f2838319f42ea8676832b1c843938c350f4a30b42378725186e17fc3918c3914162ff43078717047e18dc4218741105e1f7c420873f0ef207046ea864d1836216458282c5035a0e8c293837506de0a1407380fd028206545aa4a0b8e421c9c61a8725186e1e9461685ff0e4630e492a872123951ebe3a287ae90b30e8c3908725186e0de41b78ac717d6282c07d80f918362d5415f8859043d282e3908727186a1c8c61c81c117d637543068c2f158e2824505800900fa33525f5c1c107461c843928c370e4630e41ba836f0c9a306c07d827e958f1c843938c350e4a30dc3d28c2d0bfe1c8c9218c3890b301843908727186a1c9461b87a5185a17fc293872318721c5c92788590c1a2b1c0418c2e838319241d184a30e421c9c61a8725186e1e9461685ff0a4e1c8c61c85cd1b92183c3068bfd185e2fac2188061010602145638b5510b20b0c16282bf160a306c07d81c097d71c843938c350e4630e43928c370f4a30b42ff8dc90c1a30bc1d1837506de132425e85e917d6)) (q (ReplayFast.packedGroup 6 0x1c843928c8b150e0de41ba81f917ea18040c9407d8e461c843928c8b150e0de41ba817d032201f467d85ff0c02318c5fa83dd03f101f60c8817d00fa1c8c3908725191609cc1eb86d8850b2d541ca4273832233ac03e8d010e461c842e4867d19ed06460c8817d00fa1c8c390872519162a1c2e4837906ea0dbc139828510e230943008bf503f20f74026884309a62c540768c7884e7064439187210e4a322c54381930c022fd41bc837503f205f41ee87210e46012c56780e7103216cc01987251916013458a852b058a0fa4630419380fa372c391872106ea0dbc13e8d7d04de30920c8c17d074e1c8c390872519162a1c631846f0bfe149c20083d50fe621143bd8c9310e2039c0c88b15058a05120c8c7210e4606446128a870e4a322c63185ff080221c46498cb108de149c0be83a707aa1fc442d882d0e2e0dec2e18367028e03ec07b81a51a7231e45bc8be1032615cc2de419188022a1c39187210e4a322c63185ff196221c40738c9300fa372c237852702fa0e9c1ea87f3108a1dec3fa88330fc22a3c548871706f617342e1837906ce0afc1398145162a051c00481a51a7218c45f0819101c20d741228ace90e301f46e587230e420dd41b7887088031c8c3908c6306f617341bc83750066038c567803f08011b666808cfb0d4a341233ec4cb095231e21f4c0610e461c842e6924508622de40338c7287af19148ac417d8b9a05f42e483ef07ae1c8439185cd06f20dec0be80e3159e1c946458a8718c617fc67d8cb1017e333a1ebc7230e420dec2e1836715120f5c2e6837906f605f407187230e42172436c886f07d219f463146d98e461c841eb8b790b9a1c9c2e1845d02c2057c6438c530ac61b64312486f884a1fde02d80888ecf1d9c338c7e50fed0f5e3918721151e2a443388be107ae0022338c37b24550f5e39087230b9a0de41bd817d01c62b3c54385c300b601e403d845d182631cc63b8611191105f639187210e4a322c543837b06de00cc1eb85ff0c02318c5fa8819009a012c58a8acf058a14ac239886f18c2039c0be80e700fa1c8c390837506de19c2437c061150e1c84391872519160f5c2ff8c630c022fd40258acf009a2c542e685c907ce01f43c5884310de2c3c922810690df0184391872106f60dbc1cc8c7300ce21660bf8b78908701f4391872106ea0dbc68e8285184a09bc688478b80fa1c8c390837b06ea0dbc07381810ce30a145bc80e9184916d607585730f1516ce019807d0e461c843928c8b150e0dec2e685c906f216d42d9847308d62b3c63980e100960124041808100c22fd458a8c1316f20b0c184878b01d621621ebc3d710322a1c39187210e2e0dec2e685c90b860de41f386710c6a11cc232846b159e31dc63980e1084a1172338c07d1b9600cc391872106ea0dbc42188450ce22c54437814710e334641428275184919c63bd885d1926369c39187210e4a322c38b85c90b860b1429586a9028619fc27081090ce1206654387230e42090c1228bf500962b3a1ebc03300fa1c8c390872519162a1c38b8c6308de149c4378871162a051c6e58d1910320f5c3fa8833108e18d48a2824517ea011c567481980fa1c8c39085c9070e12bc40c48718e461c843928c8b0e2e0b146318527006621bc08481ad02862a1c237877f0fca20d41bd85c306ce21c42de8a0b1513068c5f04a0b831a33ea438ca870e461c84631846f00661c946458527021206b416281430efe1f943fb83d702722a3c548837b0b9a0de4028800901c201dc02d8c73082636ca437c7230e42170c1b3837b034a2f8467d81851a712166073881989a631e23c6c8470ecb20cc3b24677848a11cc06346718a2631f20cac6070ac501f603e837b06de05f43908723032a309403e8c688c631c8c3908a8900b2282c5f0440183f22fd20cac7230e422de40ca807d0c921c946458a870e2e0dec2e4837504c60afc616838708022c540ae80330ce218c4631467188de17fc29386768c63065403e8c2d06f60dd42e4815d0e461c940e0872116f20e640248c73159e019c42c808f19291006392872300fa1c846458a8701d217e468c41958e461c8461887210e4606543388c2500fa0dec1b7863102fa1002318c7230e420de41ba81f903722fd2200c401040a17a42e686310852016c04387230e422de40ca8671184a01f43928c8b150e1e3463185ff1a3206e40748bf5008e2c523c6c7230e42012c0ca8bf50ce206e46124631840a1c8c390872519162a1c6398c21011e18446e485ff0c02318c0258bf4880317a403e87230e420dec1b79265189e06046098c73192a01ac5bc419586de01f41ba87230e4a09ec0e0407d8e461c845478a910b9a065403e85d30baa17a4438925d085101f6391872100fa18c42008c130e4a322c54385cd0b920f9c63185ff0e7f083c6e4463180fa100407387230e422a1c39287170b92170c1c38c17099231e4339863f0c7a15842858c8718fa12345f88c911b8218c48f4407da4ca065403e873d8e461c845478a91001110060ca840100c21c8c3908bdd00b601ec03b873d1826083c6e487230e421c946458195150e17341bc83750c0217fc5fa8c6303f20f74214473d8c922a1c39287210e2e0de41ba873f16ee2d1c555823f0616183c0d7847319c621bc39e875f107e032c92880330c0207e459d473f832a) (q (ReplayFast.packedGroup 6 0x46961fe91b30925467e303879aa3330c84370518f8a9e315a8b2d1b307f91d6e3ad87b8a2b32044248441188221ee23aac39300de1d543f75147865200743ce87e7106e07240e283930c2a0bec15d823508de46828a2d1970782375e21983c51bab456c1fc4dc38e7607fa6dbc3dd23fd36ae1ec83be98e7078c6394da7802a07226cac00f18a1363e8bc84949b1320244154d7f8a621ae26bec543092935d68c281fe9a7f105469f4d65828e015269fc393168e1fa268ec01d001e38ca688c26f04b9341e3f380029a0b085c4d34d01854e0b2c09842098bea082267fc20f039133ee11381fe99ef03340294b558402185c16e8b5499d71a9432b412182760034010812119c71dcc3984cd3803e1cd2667c7350f96097264ac73910060fe2649c00d0e7132465638634991718fc30386e30dc21c3c37a837c991314fc0814c8786421e2a42bc85724961bba63fc82d0f892ed620a8bb498fb083c63b4c7984ae18ea63bc1e918e7003c0e24c6990c60ff426a8433232d318e2a783bf078210cc26a8c5787fa46cc4314c558a9e314e8da886298a3008439a4c4fa2f61e8a61fc459077d2d1e8a487fd105e07fc1fc861504422d1a61cc31f0df530c61368019182530b61e28433077d0a2e255828a984b007c05f800b0e5a1d3c0374c2184de304e12e8c11a2de0722607c01503891e6e1bf863f0f3530160a3810090171d0c4424411a2f61242104c5ed041240fa145c01b0922460c1cb42098bda17cc83e8c051ac23574172854f10c645dc407829305161e0c8a487fd02da05ac100820307fa0fec18482090b1a027c2088b3d101610ea605c65104bd30162f685f320ba13543479197086640fc601c54f05ca0ff413087cd10052dae316854310cb10cc1fe48638a9e125242dc5ed20f9214e563882a8cd714a4335484d84863142425c1ab23d906461bf8190908b1c6c607483b83562daa3e7c71b0f9d20e638d924e90670b2490d4827870a480a3fac1ab234916d629285b48ce3149433847e58e3a300a318c1ad0c611d8e38d87628d571c7435546a98e3a1aa20bbc1ab02ed1c0e38c87028e0b1c6438246ff8e321bfa380c7190e01030e0d780c2818b06bc06246a78e3a1a9a376c71b0dd9032e0d780ca818f06bc06346378e3e18da0a2c1ad028904fe0d6813e828306b40a0413d835a04f20a1c1ad02851bbe38d86ee8de71c6c37946f18e361bc2319c71f0c651f0e3f287c28faf20cc3fa479990661e6239cc7d70e711f363eb87cc8f131f5c3c447558fae1d523a4c7d70e911e1e41387868edb209c3b64753904e1d4a404c8451011201642288048f7f21143df482190b6208241ac83b10991e1641d87848ed720ec3b5482f90a620e23a7c8530e9d1d1e4328746905b218c42545bd906a16f2415c82f0b7920a641685bc8fc320ac2de47df905216f21aec7e106b91ca63ef835c80071ca400147398e72000a395c72b00052ff61bf914c819306bc06441978352065a5fac72523b11f6e39187da8fe706dc3f94793836e1e4a0bec1b502f919de0d7867697e31c7c9284be1836248ca5eec2cf239103960db80e481bf06dc06f40e3836e038a1d0c37f074103860db80e082f706cc0bd417f836605fa203c383080d06960d881a4834306c40d0439f86fe0e7a1d2c37f074912761c2849c89370e1424d4499870a12625bcc71f22890e761bf839c87830e041e043bf87020efa24fc385093d12861c284a0880b0e0c202440b8706102a0aec1b502b9055e0da815682b306d40ac44098706102237dc7230df51af639286bc8d771c9435d46b98e4a1ae235bc7250d6d1ad639286b4834706c40d147158e421c5237cc7230df11bde39186f687db06dc1f64717836a1c5a3eec1ed06ba1f743d5c85b0f552dde13087c904012d5637286e0968f18bc21986288fc70d742de91f10fc51f663ec835c967b0d743f287e29677098410187c9a3761f2258ac459232d2c3e02c80cd011521f606680b28f7b21f43de421f884a087a400c6cb23622002398c73100052b3e24b86728eb7209c3ad4abd8bee369a411c809108a208a434c83b10d12aae2e1856295231c9c3918a8718fe1b0c6244a899b66282e2a983fc90e31b2c8cc849490b31b1c362807c90871c8c3d28c3f0d8230f240ccb3d00ce2af23bfcc57180a183c62a4759830a009c050800322ca1d62338c1ab01d60b040a2466b828a0f54338877e8cbb197433585e68303172c18c81808fe7094407047f18b36142a0a9c15302050fb6243825901c50fae1f585c707d91f6e19086f88f7711f42e846358e3e18d23c9c48501c11e2e0d981808ec70c34378473d8e6e1dd238bc12b059605f236cc52f0b3211dc2e8467d8b7a1e4c0cb43e9860e1c6c119861324621f6c1f446318a3e043c0a045b3835e019c2bb8176880306ac184806502ed0fa638d85710ca21bca1bdc26f04ea3e72139c0030f76059a0c9c641070a130424f417d8a66056203ec17d00fa016439e417d8b9a05f421887230e420dec1bc836f18e6086c6098c9500d621620bec73d02fa01f404887230e421c946458a8706f617342e4836f00b205fc5bc81ab032617fc3008c6317ea0fbc0258033103201345678b1508e60b1429580c90ec621143bd878b02890646216839e82fb05f454387230e421c946458c630bfe064a0bec3dd0e46) (ReplayFast.packedGroup 6 0x80430986c880fb1afc55e839b1b9201f4219919709aa15742e68723081a30bc1d284a3254e04846e082eb091e203c8a488670ca5048655e83bf07ba32c48cb84d50e4a17241bc837506de0d9c24583d7247612fc68c8dcf1a6e056c090813b0d0a2c4a391c55d18760fec401873b0ffe21a42ae86bf0b86158c39145cd8aba372461d86bf0b9a170c1b783670852364420a82f30ac60bac61e455d8aa630ea03eca8918761afc2e187ff100621a439d807d0aba37042a6872385d6194e6e486bf06de0d9c36482010c1e0bbc548407d90061cec3fc882d1b922af4392872307ae373c3d28c170ca6372c373807d0d0231d23d2cdc918761c9c39287230b9a10a46c884150f4a1a046378c6b0d86183c1004653957a0f5c6e78dc907361c943918c171b961b9c03e86810d1231ec32983bb094647fa55ecd51157a2f9a641c2eb0405319e31a878d01912f9e6a88d6297032e045f3810f15e1316e14a825c90b314241534843989a057c5b9439b87364aec39087230ba6175442c86dd1b7a210c6dd87270e4a1a741438627044235e4555c2e7167521661cd85d30e4e1c8431292bb15564aec1cd8c5b0e42174c39386250b9a170c048845d1b5e2162421d2bb0736210a61dcd571b652aae67984591b3d21666dd88438bda36ca39fc4ff09410e6e2e987270e42189c11086250866175469c8843081a0e6c64183f915564abc401873f0e76080c16e8859152217ec61d48438ba61c8439386250866175431382211a72319c64183f9255e200c39d82031556210a633c5d30e421c9c31284330baa189c1108d392576376c9578c6703fe17a43dc87b11bbe2aac8af879d07fa452c2a78d25233a371a6edc5d30e4e1c8431382210c4a10cc6cbc55305d645ca633cd971bb5210e16e885910852aae95d8aaa90871c8c3d28c670d86210a961c16117211d9e3b383d4a553006495452c18a9e124a68ccd19097e37021cdd2bb0b9a0e6c2144daf8e421c8c2e985d50dba0b7436d854325761c9434d869d07ae13541438daf22ee35e295fc01d07254af68b5825ca2c345841fd52a5a54a189a95dc5d30e4e1c8431385d3254949062a892408f030614013816d0f02049295cc01d23191d6e3ad80a0a547009c95152b7977e2ebc0888aeaa56b00f463052b3842e021a958c217011535462f785f11aa1316639387210c0e1894393872106f20d9c22c860718b14abe1078dda9b2f36f420a8d96a55b00741cb4d398e461c8469c4da39b460fe269cc6db0dba150c16e9172824332c469c81211a314aae0f88052a55309d40e34beb803a2faa6abc5f11aad367e6cf85f71aad4a9e2e184970ab9370e00e915a9907370c1fc4c5d952217e4392872319061b0c6254c5b86de0d9c1794c3b8e461c8461d8c5d0d86316a952c7270e420de41b3822f08a61892951c18501414a860ee9162a53f21a43db4d8f9b1e1faa94ec7cb04c14a6e24b84ca8f9f0afc3e75299a4961f8294bcbf10f1a19da94ac54d09294a4e106879d181d220e4048882a5230b9c5bb528f859a1aea946c17b02fe0c64081528b8b7e14e42999218a5130c4c0bf52878692068a942c5350a5a0ef2941c34325030b2c1534d379a7234dc1be527fa496481293ec415072e0fec2518543093d49ee8c68200a4f30cfc1765251804e494293bc63b06d61bea93ac433247549ce398878502d149c631f866f0dc149be23f863aa4db12a47ca480d88321054758439187221fa43fe83f9086620348cb526b8a720562934c479077d324e0118c92a4cf0b948bb5265a3be1c125dac3d11769498e3fe83faa4c318a412c80b6a40717d4901439187220f141e0880d89aa203292fc21100dd496e2489259878a13541e04dc39b86200a92bc2e51675495600880210e59494639691b30ffa30b2927c261249b45ac39852478c8e127c24e84eb243549162218daaa487454c0e2523d8dc61b6c18a86faa4670b94130523186361bea8e5c2cd0d71323e6478088a3770a6413051478f3e45241004d59841e353e1378d3f85ca1f2610087c904bd0abe1ee83c085570abc1b082aa991f0c7410b4b55897a47fa5a3cd07072d214e2f491ca879f191c25f849d093e0e7c27583d924350826104820f2376105400e85f30bea17b45aa8d4f1a96181c5a38d3f0f3e1fa40e481c5072e14841e787b90f62457c41b83f907f61854231857f0ace214c5bc43cf8a420aec20a820f040207fc17d8329228e08d43fc87dd07f20fec1e7857f0ace1f8a5aac01d082a48c46ac8647041e07fc100801d082a181c69f83c5077e0f04219844309d60fe43fc8837228e2d540d38c8f2435356610781ff0402007420a8d590c0e451c69f87f9185948c63dc87ed22be0e4c616cc2d07f148b614b8e22a37717d48dd522b842e24a28ddd1bb2405486e2ab85d0a40717cc2f6905ca3db00647c451bba37608248f683bf24061ee42fa85ed23b247f427f83dd1fca365471d5203841e08042fa85ed23e30b9481f51ed888616648f684eb23e147f62fa91fb8bda413a8f8c5f50bda357c6b185d0a3db08248ec51e98bd20e828ecc5f50bda41ca8ead04d044e3d028ddc3f32375472e25e83a4a393191c25051bb8bea17b48cb83c11ac6357c827845508b247ea8dac2790cf12036248880f101a1ff43f383f9185a0e428d9cd07072546c6010800d0e61)))) (q (q (ReplayFast.packedGroup 6 0x1ba69a1852b058a0db435f86f90e421c6c2a58547036e069c0d985cf06ee1d0c42f863b0d4e1ba43f1934902c22a8c1228b60a69306dc0d88ab5048a2f0a1aac36d0d7e1be439093430b8a0d9438a867f26920d525b1c1b103662f140b08b628e4306c40d98720a69306dc0d9934502c20cd45518b4908e6186c5b05345836e06c455a847308ce2f0c30c8bbaa68706c40d981b515ae0584575435586a20d3c1aa854b0a8e06c40d381b30b9e0ddc295874310be211c31d86a70dce18cc5e1816116c10b7e35f85c506ca1b1c38a867f06da1be40db81b1034e173c1bb81b50c764d2416f8bc1159231345868c4b18921c6c18682c50a56091423993431596492459e818b030e0b8e33b817102810b7e0db81b1034e0b7c1718aed02be2f645ed8abb268a2f5a9a4c1b7034e06cc0da8b5f16e62dc45548ae116de0b7c17193458e360b14295824508e62cf49a1c86110921a9c3738632a67f057c2bc8bda95db06c40d981b515da057c57046c786da1afc37c81b7036206cc2e7837708061b1c99f8ac9268609149a3534383662d7c1b686bf0df231342bc830d03622f042c783390e32069c2e7837726862cf444391a70cfe4d149a3c63b18914d160d381b5161a06dc56485cb06e611cc3f1852b0d76312a9a1c1b11782163c19c81b5161a06dc56487190b960dcc0d382b7058a0af46138c4b183e4d0462484730d764cc433f86971886469c622851910154d062e783770c751c9e3a087288d8f06c40d986c70d861c9a99fc1b103661b04390c721178d4cf61b68377042d4cee384869d1b8246b2959c37706da06cc0db92b2a67308340e252cfa6564b3a590c1ab035e06a454f804916414cde2c8850c80db06ac0d7806c995b14e40ae4ca1a66e32b40f28ca0a66f078c0f48d5ca66b148c32586a6a6670154071533185a619a435e532f84a20392261c4c305ed4cb61078200a6570f0423b9196a65346140e45213863e484a3adc75b0405475e10e855123ad4c9e204847508154c96108841922c14c8e40183fca6431f1c407825f0926098c98fc4a302094c7610c8990a637168c38a531987b647fa69bc4750c8e472469b849ea62f12ac249531589fa465a989c609081521661b981b106ca06d4097885902614c469888da59b4a17c46a653118bde17dc6af530f836e06c405a530d88a602e2985c1b703624c2622680b499f31274333869a9823304412f4ce199c217c467c53078c7618a2982c14126071de4566530186da0d9417952ff861a1bba97ec6d305e54bee2518263020d4be628082a6a58f11ec96345c98b22172210ec5510929086610c836b04393256015843519291d5620b8754a5ef0154027852f090a0bda97ac24508e618d228ac2c50a56050c62f80c88a2314542df8510a5e70e141c083830b3211742e3850aa5e30e141c092ef8a5e142a976c095066a065a975c37f070217042df83e68827103c2098828a4470b2491152e9858a1a9a973c5a303494b96014801f1c6946e68dc833f034613ec2cb84a0a5c7154424952e18a6a14b41e052df8aca158c2c984f7232d4b76350869d09e21af296dc4912307460c1ca52d980ba113420352d7a3a649a431d51cd8c16473296ac60908a6101a969c4dd09214b4624280e2a59f0fc41e052cd869a168c0d152cb88fa10c2964c64d1ff14b1e12580ad01c14b161e48392a587165436b8714a5771b7c371863f0df54abe1a38714a54f1894952c62d248f093431d5227877e465c6d7c5911b5d487620b8392a4370b2c15251cb8b3a4a1a8d2c54d2349377e94c86ee9bb70f441c94dd38f12200a6e7c0bf0085372e85283cb212d3726023815c9b8f1a743508dc18a621af23a4c7490fdd011609d80449b7b153462b4dbb8b2616642504db38ab647226d7c52f0db1367e1ed82f6825b0d14096859d034936462d085a30c5935e6127831105e935b62a986ca9ac712bc1ca4d5787761172685c1711a1535463f392be9a9317dc6a44d398b3a067a69bc52d1a4b166417b4d198e121a6a679c55b081132c619f859703410a1600e8284991701640668b0f01120c7490f4c858c4a02b43134c7b859a1af263ac697239530ee3078c3a98df14c435d4c6b8a5a125c2874c5d8a02191424e4c5985ae1af2627c12702b130f615f864d0d4d30ee11f8632982f166c60b4c2f8b3a04b41a281a0982f0d1c34c871497cf14fc16c815c97cb09640724bd18a5e14f40994b998a7e05625b4c509232d2cd629f86bc95df2bbc5f280eb1669197e32f831b0bce2d0e30386f8879f156c323849e80fb01f41e74b1380fa322a582c07d248d1eee03e921a8db301f43dd45d180fa1b621bec07d24390bde03e85d085eb01f41be428385ea0d7c17b428185060da4140472790862f6a390c16116c901f603e87270e4218249524abd989e124a548c7cd04bd0de600e8b05072901f61bc807d1ba617c46b64a8992f625dc3078952950f163c19c9226905b0ce438247a58b1e0ce43f1472596d22f440af8c3c8e472ffc59f815f1721194e9618b3e8b9b2c645cc81631719172624b855e8b87177c2f182ed0db91576066805087af18345a1439b84422cea1bccc5915790dd6162852b0d520dbe31a8367958e217203ecc3b0aa61afc2e1856306ea01f435f836f06ce0bcc62e437580fa1c943908a870bf23212090c8672292) (ReplayFast.packedGroup 6 0x221416f86f90e4215ac3a1852b16c6063c35e42df86da181c95d418f8c9221fc9258885034e06cc2b586ef0e860c1c2928b4b0cd22d6a01cc1b302e605842e78377007218ec5b04039806a06cc0b98161268603042e58373036206d401c818f16c61e4448c8b51026a04346a387090d75063e0db81b302c22a8c5a4809508e6091438f85832686069c295818f0e861f0442382290be218d20c7c1b306da15ac5b2818f0df100e601a803902e5063e366818e807306dc0d98161154611cc38f85832686069c310862316b2025c0c7803916c61e4448c8b5116ba043428f867c807314ac01c418f8366242c484836d0ad6159c5b28b5b0317197437d4039836e06cc5518473048a1c7c2e581a70b9e1d0c3ef85bd108e201c5658635087603242ff83a700660fbc5ab4035836e06cc0b9816115464d0c06081b106a20ce40c58187066a0cc42018b4916a2186c3c88b6116c611cc28a8035007600e439a87a903b635ac384881c82e70b7c2e7837702e64d1a0c4c58f105905d642b86aa82e706d416f8b0d069e312c29582c506aa06cc5af81b7159206c45e081a706da0ddc122847302ea05cc1848217180105d60da8b0d036e2b240d88bc10316061c19a83310a2a305461380330076488c5f64173831211cc12287e306ba05cc0ba87650efa19dc0c28140831309140c7818d03120d743b2877d05c50d3e1aa82df036a2c340d981b7159206c45e080c10b9616c41a782c1056e0af45f68c27183e4d043c88c49080611cc2c78c59036a2c340d98b5f03622f040d386490cd2199462188430ae614946ef435585be173c1bb871f268d0d3e16f85b70b620d3c0da8b0d03662d7c0db8ac903622f0406085cb06e6069c1ae92050efa492c2008bed007619c462183550d79100616f85b70b620d3c0db8ac901824d042008473189116de0d88bc103660ce419884030f22309a2d8c1b305be2d7c0d88bc106da0c141868c1f1552210a200c1b5161a06cc5af81b11782172c0d3835d240a1df49258c5906aa310c2b9852501d61f8c0c4814086ab192433188430af21bba1a7c1b7159209149a08c4885bf03040db81b1034e06cc57682df02be0bfc55d834f0b5216dc2d885250a3e14ac5e98bd517b20d5448c84030e4a2cac2008b3c9657172c0d882c1057a2e1c5d6866918b11c962e583730362221c43c87030cfe1ae432486630e4924662e5837309631a4c35d4355836206cc193832d17661e44201434f83620b7c0af81b715762bb406081a703660db42588355069e0adc16282bd17662f645d6934117ae11cc3c88403123219fc34b8bd50b0e1c0c4428743267e2aa633286fa9233172c1b986ba8f23172c1b986950d750d5616f815f036203040d9835506520c9c1968ba11766100c30d8bd70f2220761b98365054d1e460d887090d2a2f642fc8dd086ab0b7c0af81b703622aec1aa8401848a1002392c6ef17b50d5616f815f03620d545d68aed036e2aec0d384b105fe2b343bc835d0eca1ba49a08bd70f222cf440e887906da1c9437d86490cde2f4c2b985b286ab069c16f815f09620bfc566877915da03a41aa81448b6703ac0a285b3096a00d401c91b28e4b0b7c0af80c1036206cc1b68377267e2f6c3b186eb8c1e085c2e646e9807a11c40a28171019512c60d8871f08034d045eb435583620b7c0af85cf06ee0d5438f863b17ad0d5616f81b102be2bb40db8abb006a00e439c8815007a2f3401980e904c60bfc2e581a70366173c59e8acd06ba20743bc8791028216cc3928355238a2f4a1aac5b3036e06c40d985cf036a128c2b98107080205dc0308c25086210b466d838700ba4c242588d1309ba125216fcaed06e606dc0d881a703660db41bb81b516562aa419582df16e61bec1aa86650cc62d3c0838b6d05f60af40768525191a1b1c59c934116de0914566877918da0512363c03b0482151e981814486ab0db40d982df16e61be437d863f03622cac195891b12322bb42e7837716e218ec5b783550d9a151c17d8b4f0cda179a2a5c0610195151e0d981b71552091429582c50e3a19240d38b3d10c217e4355435583660b7c5b9836d0df21bec31f86070dc50b7e0d881b316560cac576830105be2dc416281b3036e2aa40d385cf06ee18ec5b7824508e646840d983770b9e18ec2fc8b6e85bf0c0438d81b103662cac19581b715522bb406085cb06e6069c2e7837705be100c31d86bb0d7a2dbc33f8649048a1c0443f888724962cf437782bd0ae22d3c3348b6c85bf1b942e585c506e60d9416f87150d72181c31f86e085bf06c40d98b2b15da03040da86950d262d4c09a810d0e12351a14ec7d90fa60a72060c5c506ca1afc363871505be1a5434980c105d606c40da836d0d7e1be40db81a70366173c1bb8bc1159231345af8b0d188a309c38d8579061a147c2c482b7066218ec624824508e61f8a060c6bf0b8a0d9438a867f06da1be40d881a7036a151c2a8854b06aa4d0c390871b018205849a292b7177e147c362c8291042139a060c71b036206d409a81b7034e06cc58f8aa316a22d7408682b70662147c2738d3d104a207c37592490fb21f7c060814286ab06c40d986c485bf1b1c1b686bf0df206c40d982df06aa1b160b281630d8a2cc21aac6bf0b8a0d9438a867f036e06cc5b183550dd24d140b08aa308e6119c5b0861916b1)) (q (ReplayFast.packedGroup 6 0x402924c5330a5e04040398050a45f083c8a8522385a214cc0ad437987a207a41bc5205836606dc04351e38a5a134a8e2c02f0e6946b6187827c8f4b06a43d2482f8dce1b223cfc1c90c2e20bc3cf51698baa312259acb2b166a3c828acd24d04bd3c1e17291609bbf0b945c34dd186961a7260fc31505d92eb619d82f4974b108c17b4b1d8baa3742201cba508062c740b18bac880705942014ba59696307c0b08ba49bb30f841e04dd189d64b8424e4db185ca097a6cfc40b264e349268cc5c709a533ce38486da98330d243164ba387523c4257ecc191746043c57e4c8d8b2e067a5d5c5750e852c066468bab021a2c0266dc2e51e19323608b811115d131fe044831d011531d6269849c98db06d40d980fe98d7092c0714c4d989a3c1c1368f3698b7071c62cd2bd0f41313e68185f319dd313613782751df9312e63f865896db153c5b64c498e121a72622c54f07f52d8e2848b6316d1310e00d88150fde12441d78394987b0f7c1df4c278e7220544314c018a6e1ad25f2c54f07f92f7e5ef85f50bda3c9a5efcf2d17bb17c47b54bdb89de12725ecc5d90bae00225ebc55b123234dc2054bd3805a1ce25e6cf23178f17c47ab47c58f3a1f148b64bc389fa12725e0c54f22d12efe1378c5a977717c479a4bb785ce2e1a5d0c2e5173349348b64b87841e4ca49964b73850e1a825b8c2e522d92dbe143890a96db0b948be4b2b8bee2caa5b3c2610d960a1c37e86a096cb0f2c0f1837896c7188c3504b618ac200d25afc26f16bb0ba42a8917c96b714cc1de4b59849a08ba5abc44b26292d262a18b4896a7112c2038b51a44e102a5a7c02f09ba45625a4c40d08112ce62fb8b358be23d32598cb2b1e412cbe4088492965717bc79347a58e321e92593c71923c5173629285cc8b6706b42d94039835a00e2060c1af01812a1e0d48a868cd706b4335484d8e3a2132338c3270ce118ce15a86328bf306bc2fc4b1f87b2367a589c035162520ee186883a8e4311d4390418f848a063a586c01526711886295862095db15e497f41f58bd213248ff41f383ea0dc40f94acb80564b92564c52b25d12aee1658c4e9547164463549198c1633ca485c643235921de3218d188ec715e43b148578a6e4cc2421c05d261520b61a6931a903b0d3497347f585b22cd23e9c53118e91f062438be48f530b645cc479186824b0a3b4c01107a20e52392c47b01c11c862e3847707420e7c2f484ce8def0d8c1b882a4831f11cc063878d031d1bae29385ff0d511ba618d86f68d9b091c11746c7835a0af4902467185f60acc394466d849219961a1822e8cbf0dc41b5827a8c670cdc28f81110d1a072c14fc143053e1f4c3ba4621858a1aa22fcc2fd047a2cf22e6c0eb0b7b051425a88310eed16de28483c08b6714ac1628bde8b6311cc0c7454981ea1da4001440382be2d3a200c29713e10eee38486e286ab191427e84a0869f114c98942e388a6102a16fc1b70362001405a418f848a18ca0c5c05d08a64c3a0b9d18d03fd030616086c680730b14295922e806b172c1b981b70362069c0d9836d036a03040b9803502ca058c5688a9f26822cb438f84730072062c20182df065a1be43828b3110fe21ec2b5830124961f7c377852b0c921af4597418b807206cc0b9803502ca06dc0d88163153e4d0459684730e3e23ec47c81a706da062c0c792f5108e1d0c2b5856716622c9c37c86fb0d9a19720c7c173006a05940b1818b007206cc0db81b1153e4d0459684730e3e03042e58373034e0db40c7867f0e121be46ec8b310ad60c0430787e11052173492591ef0dde192435e8b2f0c0230f458b8bdd1639063e0d981b10b960dcc35d85f9165d062e0d981b1036a2b4428f852b165224645974039836605cc01a816302ca06c447d88f906da00e418082fb16622c7437d866d0cbd00e601a817302ca058c0d881b30b02100c2bf8b250c462c6c19481b515a215f45948919165e0b140db8a9f26822cb42398245034e17e48d04035836e06c42e78377006a2ad4171934102e64d0c01c8b630a56069c0d881b3006a2c7c2b6818f0316100c2c08743108e06dc55a8bc325ea06c401a817300722d8c2fc8bc28317173c1bb863b036200d40c78173268600e45b1852b03662c7c2b681a703161d0c4238bc3269217e431a418b82e600e45b181b1036600d449b893901820db41bb857d0a9215fc5df8bbb0c322f0c30f834f03161be46ec86eb0e41062e384818a869f06c41dd844b176e17fc6d8418b8b9617141b6850b0c8e1b840c5849e8073063c0d8803502e606cc1a78355007215f42c08bbf1232100a0c7c1b1006a173c1bb871f031d0d560d8803503662c7c0b993430b960dcc292851f0a522ef45df8bb71232100c9a0934906aa1aec35e93310d2e198c5d28baf0e420c1c07482bd06661fd21aac1b1036e2ad40d98b1f0b9e01840338b6717710d3e0d881b7156a173c1bb82e388e6063a01cc173036206cc01a8b1f0ada069c2e783770e861f842de8877234620c456592490072063e31d8bc2807305cc0d881b3006a2c7c2b681b7156a4d0c06085cb06e6091401c86490d7900e60d881b7156a06cc58f836d25fe2f1c37d86630cca2ef45d282bd060a1ba42d94035836e06cc0b9816115464d045b08473036200e42018719006a160c9a180c10b960dcc0d3836d0e0a) (q (ReplayFast.packedGroup 6 0x1134961941ca8cb0e0c61b546380ba2d42a30c3c9218d517e0148f10a5b7007496d5459841e5162a2ec5f72089516e296869e823706a40d6811aa8b310548b054578bde420a887c5f1221d51569f59064a83f18245e4541b802e1ce23c7c5ed2149061e2a8917b0926129c10e878702da05aca0f8185030e045ca0d8b3b16ee08cc18482290f1e05da436c68f0d1221b41305011a0224fac8304c438956310aa29c55122013d5e2f68f56a8a312141f8486d90da1b2a8bfc54322fd011600d8044a89f17b483c544d85920a9aa25c01d27d5512602a805104aa07c2a23c4df05321cc491f877322d604940b291baa88b044c8eb54438892465aa20d06f287f17b4834485b90b6421a8bac2e925c645d48b8543d8bda41ba9e3c01f278d31460088c50a7c34f84833543b8be23baaa1cc18502d950de89785f120e946de2a791b6a7d300b49f453eb805a4faa9dac78322d64ed2a1ac54d262d50ce20b820d22c1493e173924ea863207c2744b5f89522d7aa17c26d09562d72548ca9127e550b62f89020a8570754130542980520b9c8c654278e764f12960c01f1c85460e254918325812d861b2836d05e22d82a12c54f20e1508e128831698cb319435341cd838a07340ff5421852a0a6483c4c5998b24d92a0fc55105d6087408a816ca83b11348cb5419804e0614a0c8730a7f3083c9ab82e50f724fe45bb53b38aa20ba46c7c027030a4ecc39843f7882a00746c7843307ee1fe43ff87e722f20e4c92c84949b1f0efc8cb83c509aa363c95f541b802e1cd2a0cc7730249505e350861f232d1da60088768a82b0bc401a54138c0e41c2a08d1a70e8b065c3a28886a703005c9c0540f8aa60feaa06c5f52265502e2668678a81317d481d54078c8e46baa02c16d02260982a01c69b068e0a92022c021008950061698c6ea5cf182c9734b538c122d4a8a2c41522894ffe2a7841510214ff62848b14850b2c3c1028284a7f717b485f4cfb805233ea9afc5d50a121a7a92dc26f26be496a8c6d18d23214fe60ec8734a7ef1cec9ab53f580521ce29f9c01b0956496a9f8c295199d4fbe2f88fbaa7db17c47d153eb85ca4fa614a924ea4671cd43e59232a7c700449f153e7a07e4f962f69044a7c70f4401091b2a7c317c488c4f5d8be23d729efc20f03fd4f762f890baa7b713f458a53d9a18617c4820404587a201129ebcd0d06b94f5626a93d38896465a9e8c457088a0bda9e7c50308ae465a8b1d357041e458c3d853cd8be2440a9e5c0270e69374e1fd8dd302d921964018864902320441cb53c98be23d9a98bc739102a200c63451658a9e459498b53c78e724f1640a88030a9e31a29e1c503023b11548cb410784c605bc2468107027204729e0c5f121494efe81d93bd8be242c29ddc5f121f933ee39a8cfa872310541c851638fce4afc41b879d22c54ee62f89038a5cf4af42ac92e6a48700b492153b789aa2c523c7c7bf0f1d4ed60b6811704c14ece3c2816c9aa3311463187f9078a354295ec40b257a10229d8c22f0c514ebe2f88eb296932d241cb4b5190862d4292dc8150fde496a5a4cb49092510de6c48436a75b009c39c53ab89e20f026ecc4f11bb12d4696c844d16a1322e2e3842919154ea62c8855ea2bb153c8ae53a78abe1b8a9acc25904ae014a991c43526b24c8a9d2c33f0341490e0f29242a74717bc85853a1a356341c31c91d2a73f17bc7f2539d90c60ecc1fe539b8bee44ee2f7907ca1e343c42f4913a96e31f345b85399886a1d62621c01b18851ef63de8228988318846208142a72f083c9cac2e524f54b0625492c0a72717bc834539185ca4e3e1088200a71b00541069150a71714f41f353898b4206829c3ced70bd23bc29c2d1310bd2439a3eec2350fb94e0e0f28b0ca19709d4865537f841a452a621d37f1885152613a8548a70310745a351c5a38a4d861729360a6ff0ee41d892daa6fb4df400b80131f654df676c801b1d3d4dee027879300a94de625584a91fad4dde25584a91fa14dd6129863a982309bc172820d182145be8b7825e9d4309b475052d3895a4b4a962c41d25894dce17291589b6309c46d853718bde42ea9b7c7cb16e14db600c8f9aa6d717bc7c853698bee17bc83f53678272046a9b2c01904da071a9b1c5d50d5a1a6a996c00f26593f267e4912f04da377a9b0c7b9040133ee3dc8cfaa6bf0b94548535d80561cd28bec2e504e245f284fc2e5213d4d6e2fb85ef209d2ede00c8bb699ff00641368cfea3af0ba48eb535980561ce29abc20f26ab0b9410053538bde40fa621c73918854d4627a8876a69f174c953534d859e07c25f5c3d103d22faa9a5c051009e0f140ee8beaa2c718543019162a2ef044c8bb5349805e48fa5dbc26d176d4d1e1078f6681e709c4079486d8f9a21b29a2d18925514d0e01784dd184d4d062a78b2ea67f153c8b3533989ba463a998c1e503d238e2996c02118fb454c63e52a584960bd2683c5d30e124a948d547698ed20084683532986920682408d2630fd1123e2a78811091d4c6e33086dca62b14b4266530fa43e021a905c2f52416172c286530b8b26158a984c7a3185b1fb48af8c2d257d496e92d839497bb17d45ee52ff89fe0f02974c1e503c63802973c05b174a0bdc21e8406a5cb094c12c808aa587102c2c88560a57b11245d24317862e085a95bc27d0632) (ReplayFast.packedGroup 6 0x1641438b9105ca01b408f812b172e0ef41d48d7080db06a45bd8b93023601b208fccbb1a66106469d411b835206b457281bd002a00645c580f7196d01b608d802f023e01b41df8cc6823f06b40d581a90e9a1d443b78785023e05a426a83f5077a366203cc1a9050e2b8c03c94b1008e0124497814701ee03e4493807316fa2e3c5ca8b7f073e2e441c48cc319d234ac00a94a896ff1204a56836b01c12df60d4820d196632ec5be8b7f037652a25bec1bf2951249e03c8ae32962011c49780f7035224ac5be8927037224ca5bec1a900f22b8ca58892f1256011c07b8009126206e4492492f95c652c403c82cb035205ec03980d906fa24bc49c81fb125524e649b8939001124ae494892b001124bea58817b01b201cc5718079035224bc1af831916fa08bc5c44b7da96205ec571807301b22df4497c2cb034e06a417a8343125e24b40044b7d95c652c4023817b01b206a41af822f16fa06e45cd54b583722ab2a58c1af035252c4a4f8ab4a96301e40d781a9155e2b8c0fd8ab10cda2ab4a5a80f7296152d60d481af155e07ec558866d155a487c18c94b183722aca03cc31d296205fc03c94b3835e06a4448888f00112b8e0d681af03522a5457194b1863a01fc0bf4ae3835e06a40d68a95034e2b94a4f8aeb03f62b9c336834304962b8ca5982f5063252c2a59c1a9035a2b9416394b183722ba2a57c31305d91fce03f87f2a95b02040bf54ab809e0b2467154a9804e046aa53c54f02d12e9e1c4949297072e9c5c781b91705521e2439486a94b0c64a4554a3868a5132671c31d05ea093c67154a1a59a18b2a4fc313237d338e128804e8237338c08d549d86321e2a580c2cb16012fbe1658bee975b0b1c5d6549b82fe03fa580c53317dd2bf65808afca933165417b549781f60562a4acf550aa63d92a49d4930a9e15448725493a1de154c86e5425a84a41ec2a99066a84b1544a12549187fe158a936c0f10f4d414e936904d20a612b47c4526da92249b47c75491895e12ac83b548f8a22143c29783bea71302cc9c480b69073193441c548d85f60aec3ec548b81ee487aa44c5a10156067a3e1c7c3110d521e12c80e0a90b190424f54838686093417a54818a761ad2a3fc4f302ba04baa3ec87718f6242aa3dc641097a12726cfc52d1b3d33ce3038cf2a8f314b4a3bc59105ed51d6339831b04f54f569ea91fea8e7101c2af54718642487aa35cc890cf1515620b83faa88b1acc29f8133026250f61a282a6a85f4c9c91a840aa82714fc16c86baa7e7166c37153d5874a36bc24f53b78b260bda9dac9d113b20ea44ef53b3863609f29d7d1ff26cf14b417b531b84262632962c7110d394af621283a0a493270c4c0860f138d02860c180a083b70a5401681da964f161c5934bd780b64af25adc01725892d3e29692488b9b15cc2e64755802e1d52543c719150d20ee3058bd68f4f1c6c41d44d98a7a2d6a0edc72b27e21e9c11381db037233ea171c2d104f9046608c85ef023217dc0839069003a4d0a083c1190bde0b9408c802f09ba17dc00e8b4f09b248fc25590830a863e4430581071e4e017417151cd870245328bbc0cd00b22c5422c80b522ae167499451639bce44862f88deea11b4ebc76f4dcf844e2cea08cc01d023121ae71a81878be2399208cc1871b9e0464435908d27d650f2808c5f1224121ae8bb8027275a4ecc398881522d640448b182e504c2097c143890b09aa124443593f31f1945de8bb9163239a3c8a96ec31105d9473635f94130e12116431283bf0c5a09348e95177a022458c79193b709b1458e2f8908da7d641a26e7c1871b9e046617281189b9f4fac82c41198a9e0464613872d276a1cc208cc54f1b9e05b43c187c7101e098408c88629b9f04548bb486b804e1cac3b784a3030a041c131825b10d52d461e881e91b9d0f0e39d9354830f061c9f58b5116be0f0c26f829928322f7a61bc0050bcd0f0e5af8f2d275a0b9440a83c30956041c7cb4b5f908642325a8d3eb030e41742f6906290d74d9c08147738be2450a226c5f12219061e0c3844d10d6174ca3185d516a1041e013873122d61dcc2518185020d2d462258709235618b4126822f06c20d0c19e92dd263645a2435c1870bb20e0c9f5905d20be458c20e925d1d6511360c385d309162d4422693eb10d63cbc013872d22924d5c8444b518bb20e0ca2a93b327d630dc79041878706061c3058b5f239a00145a893398c16112c3848b530c5a0d941bb822ea4b705bca354b5f830e4fac5af8f21004e1cd43dc8d6ba6ae417a5afc70907064734002860b08a6101c31691ab045649ba0c3cb5f030e4fac43582e51ad63cbc6c785430706112c3048bc9000a4c4a6b5cd6b211b01745a9486ba7aa13662a89241288a48fa0c3cb5f0706122c14194550aa20ba49d9942f27d6352c790805d0c12114c0c38bc925861ee43e5886b142e4d54130825f0d961364103820b164d2d7e5af925b27d6122c846805d089a177c8de508da11a4ecc7954273886a4ce2083cd8f04e6041c12f546f8a9e44b2a36c185126931ce8a98c72a897016c5a9525b8952496a808d3eb20e12d7e084944b16be40429f8c02d27e12d2640a87ef169151ae131810496a300145a854698b321a82a25d44b20c90f0e22584930922150c26a83c32625519e0c28948a83b5014a0d444d80ba))))) (q (q (q (ReplayFast.packedGroup 6 0xb946944b4d958a23ec0d88ba903662d340af8c1c958b21646368d09154b09c46944a9d836e06cc0da8ac5154a03a454e4b8b95b2349a5c4c1b7036621bc5584b8384ea2ea256dc2991ad1010e56d804296ff342c65f4b7d89564b6a5bdc01519912d860db81b301112d16689817119912d060f181e91abd2b065a0806715812cce00e81c6956b016c959485990b22ad46a48d7296370db41b2855b0fa92ad655a837303620d940da8b1b02612cb699e808e965300148d74b2584da3162590c1b3036a12fc0804b1ba5f204ba58bc00f03c64552577d16d001e4932575c5f31b892ad655a81b1036a04bc09884d5050e23ec01a854324cd2b8e5718ae095cf007c91f4ae58a861f52571c79b0c162ac2570c5c516c12ad655a8d5a87af0f5c5a24adf95be30ac0878bb095bf04440868bca95bb13742708dc495b71d1c3954ad98bee34c256bc2950536361256ac5f11c012b466498802956b17c46df4ab3803e454c63b4ab18b8a157c3eb48c38b8a158c4614aa784ea07a45774a9b86e606dc1bb81b503e2013a10fc36d06ee087a02bc01d036e06d48d98003078a1e749508056952b008c6394a938c8633ca497ccc1197a0b946c7492786ee0db410a48fb86da0d9417648c3a60200d2420c54305ba00d23ebc36d06ca1f5617680348f5f06dc0da934a8f5b45ec8af8c688f57131417b476f8faa1aa20bec2d502f91d9e29b8c888ea31aec63785bb8a6e12722dcc5330a7212721eac539292d04f60d4810d056e4c0c09e435b86c20d7c13d4359868a04cc0cf435382660682156c69f0e2907b616880f702b1069e368871483231b4441641238566096c13b40d3899a47a426740a58a4e00fc3028767019101d603a945321f501d62a78553220d01b603a82cb00da0d143a8406d824601b40d581af03522a7c47d88f901a60294004416987520f52096c3a90875034e0d481ab00da00cc03a8123164206bc54f80d5008e2c5c0968b2d01a618ea096c1ab03522c6c1ad83590c06069c0e781ec824701d403681ab035e06a4019812303222a7c5908047290e2c5c5968603025a2c9439292c704a22c6c58c8169034f1eac4208b7882d30d6c1ac81ed044e0834659412d8c0606a40d585bb0b7204b45998b79068e0b2c42387d707aa0ea4594812b0d320ab2096c6030b760d6c1ac83530b5e18d441e884910f61ebc8d385f503d9048e03a8123025a0d1409385a1034904b603a806d035606bc0d48a9f1642011c06d80d9162e04b4301863b165904b60d5806d035201d40d78a9f008e2c5c06c8b21025a00cc3b781ab03522c5c2dd85b906b60d640f687ad0fae0ebc1ea412d824601d403681ab034e06bc0d4812d01b605a459485331a491dbe33281cf1635048e03a806d035606bc0d488c3025a05a40248b21077e230c3b781ab035201b403a81af025a05a45928b290a6604ac06c80db075a06a40d58b29035a0a1c3328b1b124e337409187710f06059c1728ce4924f069c21a82271aa6016ca3b9312825b2a7c0968aa6918713548cb807500da06ac0d4819116422c941d4876f99da1dbc14392571ae11dbe1138d4a832301d40b4c345024e067203ac06d032206ac0d681a915a20d1446081af1526230c004816915a6094403a8ab282d306b40d5806d03522b440c881af15261dbc2428927290e03841258ad503f62b5c5f085a302d1249e0d581ad035e01b454988c1118606a4568819100120d14143807700b6068c56d85970b422b8456e83f519e2249c92b8d76924f089c6a9476f835a06ac03688c1118606a45688191025a2b7c00481af15262b6402a82550cda2b540fd8ad717c217042cb85a101c22b8456e83bd00ee016c1d48adb07ea36620c8c1ab035a01b40d78a9303222b4c06688c6832306ac0d6806d035e2a4c066821880db0644036831902fd01b63b78191152a24bc493876f03220c4c54d89270ede01b40d680a901461d32497c9270ede06440368345035a06bc558836b062619944978ab381c217040d14ab18ede064454a4a9b835a06bc4638a96953309240274a95a9361e2a497ca99152e07ec54d49278ede06440368345034e0c7467183710429234e0f687af10c11dbe3b7806c918f083c1068cd08edf049c165834505490646036834503220b2c3a8c127054906460d681af0322033402c888b111200220c8c191293e01cc03f80d9035a19943a6c37d0e9a002446681fb11a11d3646781fb11a50df646e88df001106460368345035a069c0d794ab009e2a5c164866d153207ec54d837d259a068c12b81698b4218aa08fc3432549046e240842a814f094410a407980fe0852036c06d00f2029c06694b2814f029c165817b02fe051c1af82a4814f01b40d481ad118e2314004406d80f206b40d781a900b201b40538a95014a2b9c0fd928915d5029e03c805902f606a40368079014e029416580d306fa016402e80d50092046c08f8047040a03dc07c839f02d206441c48b82832308346614169977a07ec5cf411f973a07ec5dc40a780f201b402c817f06260c640bd81a9035e2ad40fd8ab11566051c41994b480db01e402c81af035201b4557831d02fd01b603c805901a601b418e821480db01e405380d501a6017402c81ad03522b94165804700920df4036811b82f610ac07c819080db06a45c68b8f172606b4572807900ba) (ReplayFast.packedGroup 6 0x2fa45788be301d20e3a2e7c05715ae2b6a24ac4950b9d194e04785c50fee157c590836510b20b7c1b982a9036a06dc654805706ee001432981ef267a48143d78b7f15ae256a3fbc7f70b8a21642e582df0ab6143c9e947f7908606541b282df0b8a0ddc38a844b0faf08bc31641958c1217140ca4495892a015a3d7cb41195e079465145cf80ae06c40da8b80892b125408b81112381125602b81b1036a2bd40868b8485e30dcc1bb81f906da09f40d981b5194e35ec6c08aa71a1d0b7e42c837306ca0a9404782df0b9617a435e836d22d2505416f808f0b960dcc2f486bd0baa21641b282a50d3e17148b4856109fa4c4216fc08f06fe21641b981b703660d94152849510de173c59086450c12179c32982df16ae2d1216fc36505be21641b982a50ca60db417680350a86023c0d981b710de059c17885f71a150b7e22982de8ca7015c0d881b3036a241c460810d11f1173e24a885906e60d941528ae1011e0dfc42c837306da0ddc1b29209121600149058843267112565588365011e0dfc2e2836d05da00d424a83a5081a173c27e92188b9f0db41b282ed006a150c0b387f70e72200c2e785f707f635522e7c3fb1b3512561b6836505da00d4461885906e60a942e4890a82cf023c54d84951642059c5c4808e892b003c00c8c9a871f345c68d86a51a41059e04781b7036a00540078ccd192e32a42f78b7a811f059c047933d0b9e10c402d920482cf173c214808fa67a023a083c057004e1cc43c28166811f023c0498cc51ade06dc0d881b306da0d9410682ed05ca206439140b984de4e32047c01d011d024e0db81b31659023e02b836d06ee0e3c030808f030a085405c408f8126023c02b849500ba2c6c67a810719cd1256049808f1232125454b8cf4892b023c049860b080e112c0478057092a137454b8cee892b023c049860b0812150c1c78057036e06c49a48cef092a203c8a480b304422ba21c7c08f071e2b1442c87d70a8624ba1c7cab5011d02e605c8aa482cf06140b388410f5d02e60db81b1036602e45918065156d02e60db81b1036601ac0348a9e811f0e3c047933d0172506c40181b1036623ec20b9455041a194a47dc1b3036a36d49c092fb271902e699e81b3017234546da8171083a084459f40b9a836200c1b6836515ca5152047c38f036e06cc47d933d011e332c0db81b3011e0db41b28ad3196a2b9405c4ad380ae0db41b28ae51b1d23ee0db81b305ca4cf40478cc0871f06dc0d9933d011e23ec1c791d105ba06c40d98417041a1c8a47dc1b703664cf40478057036a332c1068aa5021623ea1c7c1b703664cf40478057005a32fc20b820d071d2b1654b8cb4955f154c6c74a9780ba4b5247dc8fb152d02e60db81b10e72464c401822107fa10cc05c4aa5836e06c40d98b911632019c5574a9d813e464a1c7c057036206d41008af917220e3c3dc4927841a451c58648fb836606d4569806715f11fde02b802d005e35323d7c027030a49ca1c7c10b0e690bc642c892f1969086e1068d4e81272b841b6836505de230c049821b05ca06dc0d982f10fee3312178c1b703660bc43fb8cd885e3015c1c28035036e06cc1788205011e0e3c10182210f5e1f2c8f98295197d1ebe2a18057036e06c43c39439261a32d21c7c057006a150c0da87b90f6e1e1c8b5943902da47cc65a810d00ba237400442f180ae00d42a181b519aa2ddc3dc87b70f0e45ac0b69405021a045c39a8b0716160e3c24b8b088437230c55a8cc08127230c1b6836505de00d42a18057012635bc6c3801705d6363c67388431ae600bc39a87b9041a3352049c2e50436024c03089268437230c17280350a86005c030836d06ee086c178820d00ae363c67e8843238a36a2178c41d04222ffa049c057036206d46c9821116ee2e340868af680af024c42c8d3500ae10340db81b3267a023c65e84191a79024e47d88590f5e32f40498d4106e60db41b28d29153a2c8425e83cf1a120bc413d817104da2d2a54ec8591a52024c6a088fb0f5e32f402b81b703660db41b28ae305da0b9444f8067121123ee42c87af197a015c5c78d2c8f5f2b1402bc859154a32f447d8cdf153a34b456c8c25193e1ebc02b4ad990b22a9456c4a9d90b22a9465e820d10b2349c47d8cdf10b22a9465e81b7036a309454e8c9e8f5f216400f8b4d193e1ebc6964ae9841a07fa47dc85911f634d44218b8a954b216447d8ab51a6923ee42c80931a8206dc0d983f3267a2a9447d808f16c2181c5744b61800a4812574c5cf0f3610a247dcae910b234a447d80350a863c1a574c85915b3083465e4aa587e6230a049c0930c920dcc1b6827c953b32a456c4093954a024c42c8d2d153a2e3c65e4a9d954a024c54e8ac5881a016c5b04a9d881a216469681b7036634d420b8b2d1979024e6368ae910b22a946968d0900360e5c3f788591a122ba432485cb154a134c54e8d2d00362b1466f81b10e72024c5c14ac590b22b125c7c41d1a792a9642c8aa519be2b165628cbd15ff01649594ac590b22b146368d0915fe128c07a876b0f424dfa5a5c859036600d45a5855b1a520ba46a34aa590b231b46848aa510b231b4684801910b22d349178d3c969b21640db81b5003e00ac64f8ca91a612bfe5a68ae990b231b468481b1036a34a413888fb171e03ac574815f15fd2e3e0d98b4b10b2)) (q (ReplayFast.packedGroup 6 0x177c8cb8f51044e066c316870d0b2a445c25089bf0a9a44120cdc5f7232e3d4411390ab03360aac8098295192e165ca364c97a156178c2ef84a113fe44142a68b3b222e0b7438686e28337177c63685a30336324e5ac8624983b178c60e4c898bc612ec24e4c6d8bbe04c45f181370c5a31a61658c59868e0a9a627c4ef034130ae4fd83a913e53096124822e983b14d4297849c97ff0f041df859917d3110c10f4be382624a0c09b4bd78bee404a5eac5f71fd12f3e2f1849d0b22127a5e5c5e309ee465c2c984a0977b3fa45dcc5f1205905ce106801502e52ea6019803b17511d7e2368575018e1bc4925875e976311d40454bad8066078c5d4c1f312ad10de23189df0a36278c2b483f51b3a10da5d2c0f101da23025c5cb8b13092e7e5458a690c9e27aa5cec5e30bb20a0416894748a9311f41f3854908512e6e51d860114712e5e4bb89790bfe258a2a4c47d043e177c224854906ca465a5cac0510bc6176418b821701fe0da418f81ef117a28f433a89eb12f600fc4974b9394ba0ea451d435986b2068a5c8c82d069a14040d04b8f86c60bb25c6c21308324c725c5c99701e224025c4c7b90f0e05aa5c2c5d9000a0e940468ed91dea12bc74f4b83808e07ba5c0c2d503e12cde59b826d04ea431259bcb371fa12dfe076814496f70dac5bbc36903e12d8618f8b5784a6085a31bc46b0c6d2d4e7d993791f952d365a6826d21952d367d2826f1fad2d2e2a98b4585d6286a5a0c46107ea10e259fc27505d6273a59bc26f1f452cb61068eb8965309bc4e74aff95fe286a591c2e505d64332590d099082e42ca58fc2e521252c6e17582e51da12c6612c863a96230b947654b0996122c141068ef49617057c4a34b09944a184c5084b078bee01d2582ca251446192c50a4aff82c224da57cc9130712243a57bc16314212bd6032806713212bc600e879e95d700cc0a14ae585da0df2571c2ed0dc12b8600280892846023256ec9210c26243a56cc33f241d2b5e7c08f95052a3e9a569c5e30bb216fc970899715ae14c4297853309e613c44d183bf131a23341558459130e2b4c1b6805104aa07c41b082cf034a054c4c286791252193c076810d1f012b5e97083c10a760f8429e89a303e6254c56c8add0bfa2b5a56ec3c10a7a233429d89a3058a465c97089970a2e16fc1638adb021204c41a282a70cfe2b7444b803b02861df442f93351592269432493b295bb02ac0d14adb8bc6500c1554ad983e6254c46689a3132e178c2ec89850cf2040c32780ed125e07a47e84ad78a7a233429d89a31336178c5e8869f130e1a1c088902c95a707cc4a9860500822b1671d8e7d052e392a55cc06d19412ade16186010d512ad612280c8956312fc01a4aa7982e18b2552d1972656164c10f4a9f800e2ca2085c131026e14e40854a9d828e04c254dc26f224928ae7368e6f1ab23922497c92f1c9e09d4707492f84de09b470d49199cf609bc72543bb8c86181c1dd48fb8b320e8423a87ba91874c2c250486f8c8212f401a472f8e5e080242cc52d0a15210e2d080ab08f652240d1836106c60d140718c3508f6038c0a3884183e20db241dc6d90812020408048198c16518a01ac03509391fde23b848323551f565148a2b0bcd00d601a93d4823f00d408f47bb806a4eba3d5c0350f551ebe01a93668f0700d4a4146d9806a367a333c035285d194e01a94988ba300d4a3c45cf806a2eb22e5c03527a1171601a92e68a9300d45eb44c3806a20ea24ac0351749123e01a944a871f00d45a94377806a130a1b9c035244d0db601a92f686cb00d46d7434f806a34da17bc0351af10bd601a8b1e80fb00d403e42f3806a2c12178c0350f750b7e01a86d8855300d42e8427f806a48d210fc03505ed07e601a82f4836f00d48cb859326562c7417b41b58cce14dc3fa86bd054204ca0d9c54d18a506c602e834e832b020c997418b806a133427e932b276e465a0b3c13102170b2c0ae41078bda423a049c3dd25fd023e2f7906480af1ce44018a9d07f900d62e2836d06ca024c01a8563282900d6049819505be059c0478057036e06cc1b6836510de0dcc6f08dad19ae00bc3968783020e2c8469082f3006a0bac8bf410795c2024e049818b032a024c04781b3036e21bc67081070be6015c013816704fe2c846d094471ae5041e02b8ce1030a023c0d981b7012621bc16f85cb10b217140ca851302ce06c46d68cd7020e06d45908add1572019c0328bcf043e2e5a049c2df032a042c049840d15fe313c02b819505be059c9d6880303f236e46d6843507f107e60b38057004e065439a87cb020e4eb440185f31b360fec0b191bb1ae506d60b38cd71a0634840b881068217023c0858b2100ae0bc401782df03f212f425185f319ae37740b385491a41042e0fc84a3032a0b7c2e588590b8a144c0b38057036206d42af82a91b5a36846cd84df091e153c588810b17a90aa616f805715ba00bc0b3873122f2124457541f980ae0b7c2e588590b8a065428981f90552059c17883731b724d0c6e243738be60bc60ca8da48553191c24c427f832a059c5a2810719dd07e616f85cb10b217140ca8513011e0dfc90c419586da0d943ea836510b20b7c1b982a9036a023c0db8ca90b9617140d9836d06ee06543fb85630abe2c8435d86530f3609fc0fc87af092a2a8c17885cf166e) (q (ReplayFast.packedGroup 6 0x2bf456f87e108d52b7e087811112692a067fe900d07a23892488c51115be258c519869103c63892481c3bf0a224ed437986c70eaa2b7c4b18a330d2220a60f18e0a886f04bc1768461086e4ed436386f30eaa27cc5068adf100b096c7ba47558fc20ea44b58a430eaa29523f0c97114c629243aac04107121732379c90d122e0ea448846c781da03a44894437835a0efc2ec83a10bbe001420386c70de627644ea843713a11bce074846a8d8f3eac7dc8f7902323e72235c5d90742243457c8913174a3eaa230c005118a0df40af88c0885704f435985df090a087c1f78cc5232d107e4f1893102ca273a09ec6af0d66192416b82d3059a0b64158836906e200cc0278055090a087c2bd842b0cc61b1c09e83e7070e0e6425e84c9197a04cc3aa87e1083e29d447a897b0222147c348814303961dd44e38737242e02a4048894f0662065a20fc055009e0da41b88307105211ac47188e50aea11844818a810de6107c40288749503183430991d3042e2bea481c061042a1e2c466806b118120a61b4837114ae29242ba846110521bcc43a8805083e018410a878b133601ac48b482986d20dc4306861323a6085c606446b835a00cc158836906e2044428f869102861de423585750af2259c48781cb0f1626d4066921688d71c6c41491d308d6290c2328a4e88d711842358a5a8fc323644fa8a0713f627dc0d6857508c21c6c183851f0fc2492c379860d0c26474c10b8bfa8eab178c00285df06d20d842c985a10b3e1b6c20482ef243e1e4c3aa890713fe058449a475595021d523c9c0ad242d1d5648189bf02c224b209ec055009e121410f803306d20dc41b08bcb16ea333426680e701fe05bc3c98955135a23444e3871b060e335c8cb85a108ae1c944968755066208ec09e479382de2f2c2f180050bbe33642cc85910b3a166c36d840b01760bbc07087f30f2633740e58cc299bb50944cf81fb143533660b78bcb0bc6177c8cb85930b42167c22b872508921b6c1778a810f27256c0dc87929503177c2f186db198618ce0e59425150223b43198a6c8d8f01540278485043e00cc15889cb11aa255c4f586c707ce33344d58cd7232e277c2cf863313d9335e2ef8cd18b32166c3164ccd890a177c90b80ad162a33162cd92a68d8f1c6c46a81ad139615ec019839907ba12f44ea8cbd0aea04cc4ef81110a3e050c3bc86911052072c230846b1356276430e89e68d233f7c7f484db1fc5152610f83e717961332215c6b305b20b5c02786af0bc6176416982cd05620da41b883610cf6040c2158549019a485c3488cc50d8d332e8fd9054998f3e241369036998b00140b7821701191b1e02a804f0c92177c36389ab120a01fc4c281fb139e0bbc36891d30c4d1b1e02780330d8e256c464895511fa06b429280ed065e01fc0a289530eee1df4181823323b60d7413b8d0d052e348a363c6c7118201fc66046c7835a149407681450efa1b1c18187550f26072c1338f868d8f06e43aa82350d8e1e4e4c3807f120d1d564c0807f12051b1e0e5832f27ad1a460308103009e27e44ed896d11ce29144dc823503960cbc348891300fe3312348c30501d215dc0bb8d0d23461b1a2a4c2d905ae015402784850d66176416682d30d5e10ac1d283e70206087c5e785e30cf600cc32485df05620da41b883610f2608543c592d908ae1a448cb80a90b22166c28282ed0dc61524495875513b6265c0dc896c9257240448281b911f91d562018055078a013c05e8033000a2e946618cc703721d544c3892b119a04347bd4cc392be249465fc16512e915262ec83a5197e524c4cf81b913c510ae0818055009e1214019864905620da41b885490f2608543c5842b070e32fc6618cc993b633160dc89969987330c2e6890103722412215c5df07ce518c215454980aa013c242821f0c920ac40418081019a485c6628548998f2fdc2da8cc297ef0bfc184830517ed33160818bcf00aa00cc1c383dd197e32f40998cc5137227e44ed88e714c6244c0e580e9198d33160998cc51206241c48289171182072c5d28cc782223dca662c5cd19872354660c1b9119932fe4b688c90b9a23f265ec59d197704bc2884c3786d21bea348c381232e16743488c3701751a4632d8691290131661648c589703095c5c04ca38b12163c53b4bd78a2e14e429f89f9140a0afe32782bf0d4d0e6e07b827a8337066c22d85f70336164c2e085bf04fe16842cc839b19462f5c65d8137177932ee155813117c60b2c153833b05ca26ba651cca31ff632de09b8caf8262326e19d92808737066c2d08593073617dc5eb8caf08aa42aa5ebc22708aa3d421cdc45b033732dc65d85a303360a542ef82e5073618b20cdc19b1976066464d919717ad32ee64d91970336001405d8be317aa00140cd80bb0442327c65bcc9b196b465c6534c9b833600142c8859d0176088464d8caf196717c48634ca38bc6177c3718ca2995f0424155829513fe24d40b28b3a993700140cd859d0176166c2c885e30bbe326c37186db067a307a5eacbd52025329e2fb90aa993716441418c9b194640d427d82e52272153c50d4c9b8b222d2a0cdc5e30bbe17dc0cd85910b36326c1108625049a08bc19e86e3194e2d2c88b85052069329e2f185df0dc6327c651cb4b21a1327e14a92569937066c2cd8c978bbe18b20cdc5f70bc6) (ReplayFast.packedGroup 6 0xbec49586ef10f2079c59e412385b20da41b88123101a0652425c03f11c1203616c812305ae232416981b911a91e9e673892a8f4b0b6416b88c905a623541b483710372065610b88cc8247065409e86af0d660b5c16982cd05b20ac41b4837102461e9c4ad895712d6224c233880d042a254c181823d0f4a259c034884b0cc625ec3098eb91d960a5c77b484b92ae040c4b6878b0a4a03b42b788fd1972212a3d2c47d043e0fc41f78399232e25b41b2859d0b3614944ba892512fa159c3d2480d85ae1e9c0ca8123027a1acc4068cd912cd2036002836906e2103495847a78f4e048c0ca813d0d660014169836906e200ec40692b119b311f41f78755232d203644d82150372225a3d3c123032a04f4359800505a60b641b483710a92040c26483f108fa085c045949a8a9727fc4f1825b1435152609e86af0d660b5c16982cd05620da41b883610a92198c2a5895b12ae25b467380ed1c1d152e495854b19ce338c4fc80ed19dd152e49589cb1136276467689db08ce09047208e0d0a4a0a640758143120a1dec3c587410a95152632485e30bb200142ef867b19ba12f42a4847d0906101c10b808b0f16336449587a719da275471b880d1c791e9e67389f5113a281c4838a0315ea03a430687a699b3255c4bd896712ee254c47e860d041a336266eccdd12b6255c5628ce70be238c2671c26d1c1933762ef8005099a0e64203892b19ba0fbc67185c11c8238d47068e390a1609b426d89de99bb24ac2f185df232e36ac2e8821f0b3a166c28286db05de0b9433389f1021a24da091c195027a1abc2ec82d705a60b3409191ff099233c44f98963120633a466e4cf199e2010401e889299e30efc66e8ce31ca217cc7234ce399da338c136895b19df079470b4ced9396255c674c1e5158933761df8e410be638d2091c3bf032a04f435782d705a60b34091877719ba2fdc4ad8893007a2b146728ce784da338c7064ce59c8a0f247234ce384da0a5c70e4cdd9396255c4818c7199be303466e8e3a981b079471983c91c692fde4818cdf04da2d5670b81e51c191dde09e82d705a60b344f9896313a2240c90a8bf71419048e0ca813d0c920b5c16982cd05b20ac41b4836101ce040c331812312061ddc4f989d117ee2b7e1768a0c8eef240c07f80e7077e14a466f82ed02fe0184172889f1426119c638412392b6255c4b1897b112614a4183803d028a1ddc8ed812315030bb44af46538206130407383bf08be17042858133042e194a481c03b0082228a333ce2f1696389a329c3bf0ca6240c4e893b50ccd240e1df8adf0cce06e44144667808238d40f2866a8ca70efc4814195827a1abc35982d705a60b3416c836906e20d840ca810301fe1304264866328a20efc33386530b8212045aa490392ae258c57c890315012d561df8217181a178c2ef8ae30bbe0014a394653a8a2178c2ef80e500fe0bb460686e10ca61b72333c8d911aa232400283bf19c623820cac13d0d66001416b82d3059a0b641b48361032a2d541df89bf0cce238446c88d51192338e66f8ae584b62b92670c59b0db5337e666892a8ccf0da41b882170ccd336607487a68ccf0da41b082ed0ccd30361778c0d1396255c4e789d1008224ac66c81e519bb0a5c73e4cd985ce390a606cc0d12b6258c4af825b19af33347228e470792392a666cdcb079a0f448484c0d981a06e44c54c0d981a010456f4c0d8372261c5fbc25b125738c40f28e4a8ccf0b5c1698369243e24ac0d686b3027a06545aa82d705a60b341588bf70cce03a407589cb12ae27644e789d1130a276c11d83270a52118c33189eb0e3615e43f14b55890a0fbc5e5821e8ccf199c4ab89cf13a201041728e0e937f17645aa46678cce18cc90b80a9137e06e44af815f124926fe4c5815f1251199e33381b9130e262c4c681cb04b60104718466792a607ec4af463392aa10ae0dc8980832b04f435786b30bc600142ef82d705a60b3416c82b106d20dc41b0842b0902065410f80e501c6018404084370eaa465c09983ef0cce165c2d180a908160bb4371892b17ee18cc0748c0d137626dc4d889bf198f0ea403a4c0d99ba303466081cb198a2be47ba4cc5852a0a5c7c14cc192b601044f94c0d8b6a383c70e8e1522ea387a319c9cb12ae27444d580410c65199e09e86b3085612041b882d9059a03943aa919707de04cc16982d7032a020421b821f000a177c2358c0d0b2a1c34333892b1982278c9da8074998303a47b985f11efd30362408bfb8bbe4a9a3aac21f0bbe331221bc8d519822322215c13d0d5e1acc32485e30bb20b5c16982cd05b20ac41b4836108560e841df80d30cf610dc5ba81330eaa236446a88e111c6239c47588e507120ea46638ffd052a42425bac59d0a151d561df85d9074204cc3aa886b15f711844e8486b95022be4020886a8eab0efc9da84610eaa1bcc3c5807f12052be64ad811112e120a64ca83a9133511864f98963146628bc088869101da20a221bc3bf0bb20e840978511086e1e2c03f84610fc24ed4481896315bf06e44c6490392060ea44b5891183722652481c9710372266a3f0c51108d62a04488446b95be27ec086894288c304bc1df85d90742236447088e311ce23ac47288c507120ea408b8ffc886f0efc0978511086e11ac97e846088d70efc09785110bb20e8448189111502)))) (q (q (ReplayFast.packedGroup 6 0x79c12d88730082240c506848723560bba439c00511c20df401f82ef1112121c8d5486b91b2330401d848511392036501929711390a7614e8e308f4f048c0ca89190f4b24ac0f2829d84de38fa0cac123032a0a7435a43018b36189214ec29d05a60b5c4ab8123059a0b64298853b00aa0c02335c5c70d69065614e82d305ae255c16c88c902460b34158836906e21ac4335819508f611dc23c847508be013c449896312ee115c4978529048a0854073806118c119ae35882d705b20da41b0866b0f4a0154242821f0f4e1c2c2ca85a305de330a3d3c6b10cd60b6416b87a500aa121410f896b05a6255c46482cd12b6048c2f180050bbe25f435085030a0e16742c883e7124a102c4ba810d0f4e0fd44b38c37073225ec36d810312da1b040768f848f4f406c1378ff08f4b19ac358829d05a60b5c4ab81230bb20b3416c8371125e0c0408180ff0d261e9410f80e50a0613e404083ef0742132a3d2c5df0eef121c312466b85ae25ac358829d05a6255c09185d9000a177c16682d9009e24bc48c810306021a4c3bd866b0b3a087c23f8483080e259c1d083bf12c6132c672849704de25d41fa8e6e8cd7224c027896b1192256c002812f124a02d408680971bed0c06464813315f2388c1378e2a853b0b5c16c88c9035a0b4c4ab82cd12b60ac41b483610cd616bc180867f0eee1214241889312ee091438f877b0d262be4176895f04b60c9c17d829c8ef7177c3124777919216bc4ad85d9077e258c01e889309020e84666825b15010c0618081230d691bbe14b86af9fde136c7f9466b8602048c35a82d9059a0b5c09182d312ae0c040ca821f0af600cc464895b06e219fc33585030d2616741f7897d124a258c199810d007a224c0718091282119ae4b5821f0bc600142ef91970d4225c41f7870b0b2a258c20589750942331a0cac21f0bc609fca348194860300cc16b82d91192176416685310a7614dc0998af912c60f048ff886b07960f3480141959192256c10f827f0b4216644be812f08d625c4346813d9ff609bc81941238bc6177c16b82cd05b20da41b086b30d5e048c0ca86fd0602256c464813d0b5e087c2c985a10b3225d4250812f08d625c43468ffb204a0b94246895f12da0bbc33186da8b5f11ec23b88930a8f00f44b1413d85ae0b641808195024604f435786b3059a16bc10f847b0a8d16be464895b0b421664097846b12e21a34716454786020b5c091813d06d20dc423c8475042e115e4b3897711260014045895300d218446f84301832a048c09e86af0d660b5c16982cd05b20ac41b4837106c2151c22b845f0b8211ec23b84790f4a240c18085af0afe04bc32987a70206130428585cb0345194e481892b113a27cc1208529037209b44c38c6100c208522d7c92b021216b428989f314060e9c301826d0cd50c0623d8477120624ac2ec8475074211e42e0932b026615fc136826708d6069405885ad13f6147c18045ad85320a547204457843e16842cc812f08ae236446288eb022e16a222bc21f0b32168423585a90afe00ec660889d07de115c071457f8afe38a22d4c549158a15fe0f28e208a93078c0f48fe48a8f272c46a8547043e16842cc812f15fa277c3468fe9175a38b22a3c47b08ee11e448189d10a92279a0cac123027a1abc35982d705a60b3416c82b1032a15fc23d847708f21e942a3890313a2279c2a489ca8aff178c10f827f0b2616842cc88f7141204bc250846b14ee11541f78691147e010449582971c59151e359812308ee2ffc2a345498c062b122a3c13d05620b6416682d305ae1acc3578123032a11ec23b87a5120624ac2ec84750742099c2a38a3f18e228222a3c6af0246188c2ec847708ea0e8423c847b027a0b3415889030a8e0c0407387a717ee27ca2a3c12308ee11ec29487768603240c0a2877b158e0c044f98b7914050c064818ac5181a079445189b1194a0cbc06041958bb2256c464895712fa06b413f862308f611dc221847908ea2554449896312ee0e8419782370a5200f438f8ac519ca09b41338546824704f435786b30c92178c2ec82d705a60b3416c82b106c2048c2bd85a70b52087c0ca830112ae25ac2c585850afe25f44b889750e2a1e4436786bf12be19ec4bd82fb092e2a8c377850b021221cc6d58779099a039c0a043018d66048c2bd821f0b5e16b42d386af0c92178c2ec82d3059a0ac41b08549139627642c585850afe27b44ef89e30e2a1e4436786bf139e19ec4f583270602125c377850b10f20efc59e84850482226a2a4c36105620b6416682d305ae1924357813d02460654359857b043e0da440686530b161522329c92b13ee096c1768a128a9304f416682d70d5e048c359857b043e0d8415882d905a619240ca880d125616ac2d4836906e215fc3298485116a152412080e718c20514030877b042a1d0406480910132485c3194653824615fc2c282cd05ae1abc359857b043e0d8415882d905a6192409e8195101a0da41b883bf11da1e9c08184c90ca523b62f185d913fe28244fd87150a161b3c45fc4970cf52036020803b03ce20342c5857f116a12146608a3f146e096c3c88a0c916b227445f88b504b61e4444f480d945a121445541e783c607a481f41958b5e16b42d3857b000a236446a88c911ca162c2bf88f711da1c543c886cf0d7e0df447a825b064e) (q (ReplayFast.packedGroup 6 0x51c0974fa5a3fe3e162ea849c9e0f06ac0d494a69da309bc6674e6f80b610942044be988aa2fa26b4c2af1ad20efa635c47b18d539b630391ab0c5a09343324e4f8a124f4a724c4eb043d38ae2a7915f22f64e72713c5910ac537fe6ff8df7023237ea3e4c2e70f9138961c1925c9c3b191c1c291ae9c3717c470b4e159c2a006c00b80111bc9385670a8e1100163a5a70ac013001a37aa705c5c723c937862cb85609bbb091c10b4dcb8b2e4a1a6e2c18309aa04da6dfc4fd1b7312846dac49d232e4cac2c992e1043d36be13690bd0956426a6d6c23b06060d726d4c2b70222050217bc33d05ed34b60248d2c8b8b016c2e245cf861e173a6d2c59308ea087a6d0c5990f75367e02d84c29b3b14dca2d4d9b8c161e6a6ccce5f1cae082472e4d939d6617bc75b4d8f86be0dac1174617883a084430b4d87877650926b1c01b1ac51ace31f86b3098e46d26b4c5991ad12f6e322849d09da087a25dc4bb17b536161bf80090bb24b848ff4c6b815a31aa6c0c26f002a083460941f7849208bc1b081f69af70b1c153835f04f935e6384860723564a9c31c926e9aef0efc8cb83db0a0a087a6b9c821110135be09182a10d3d35a61d091ff08ea1eaa6afc6d5043e120c3124d5b828e355602a804f090a0f9a6a9c147093a040c08084fb063209f4167836c9a9b4adc0814d4b8c52344c3124d498a8620426a3c36b06e209f25e1c4bf178535066a0901d09fe43fa6a0c4fd0a02402a69ed28d020134ee91181008db31b6424f4d378a66040269ad0d31e8134ce06a80b4836f17540db84a09a63465c995827e9a5b092c9684ba9869a2ea2661c58719852bf62c38afc9a57049c0d24d2984ae0b240fc4d278e12181c313412d88c604b2469c60111a62ada692c59b034d348e2c7809f28211f0e8d387c30451348616a81ee9a370cc42c681969a2f00f415b8529028534561ee83be8ec333143b08f729a270d2c38a4d0f86c61c52686c297199d342e82f8d09a07235648304d0384da4fc267ec5d5074933d654f838e923728744a4815f123533ce03380e91bc92ad697a878d156933c62d08599026133be32084c1093933b6290838923cd33a612285ff2341339e09481a099c714dc66c4cdd85ce436a66cc6630d79331e229842c99871a0c3814cb98cc61ae2652c597034531c604a823701910afe29182be98cf06a4233809717ed30de246857d0d892fde2c6867c8383098c35184a30c9e07041c480f11f692eb60938ba98b460682587c059161e0c740444b7f8a7e0b6435c4afd8d1a1c0a096c58502592b963498d7e834f0d040d34ab588e62ad256fc20f041a3b8251bc2bd16fd22d623a920090f303b4329466b821e050a329c471057a4ad214ec40d0c260e241cf8ed885230c3c0cac33d03f1048e16685e302460a440ca85bf0b3e166435086b4832b0a4416b82cd05b20a7446c82d319820652169c53b08ee087a0cac2d3059a0a744e582d911b20a440ca812305ae0ac41b4837100aa24bc3b3821f08be11ec329429d8522065409185d905ae0b4c16682d9116a087c22f847b08ee11e423a866b10e60e84425829d1136279c43c860313a121e61208e3b10f2072c4d5429d92560a744978295020615fc2658501026523b646a88f111c2180c48c484b9206212c44448b5832a048c2f185d905ae0b4c16682d90d6214c429d85370ece04cc02a91ff093a16a417781e7116a04ec3b0c29923ed0bbe2d6892a8523065416682d905220bbc51b8adf12561d8410f86b10a6216b4099857e8ec30bbc0ca8adf125628dc148812305a60b3416c85bf11da1d842bf83bf052a0a7471a88d5276a04342ce893095bf0a4409182d705b22b7a51bc2ef0522048c16b82d3059a0b644e58a3715be0a7251bc2d90522048c16b8a3715bf015429d9481043e2a042ef87110c492a061b8863a946f0b3416989cb05de048c2f8891888c311849168e2c945b090c11d89a08e9b00143a648ed825e167409944618b5a0a6c72842ef8522065409182d90066118410f82ef11da222401f876111c123b61488461043e0bbc01981950246240c3b0c6b507de140c8cb44618ec200cc0ca81230bc6176416b82d3059a0b6435885310a7614dc3b39197026647fc24e88b50082118245ac8e70f4f078c82942ef86e20a4401980e30ec2065409182d7059a0b641b4836103ce0bbc3d380411982096c56f47a7800a0da41b08ae511b11d860198291032a048c16982d906e223545d4804111362744071853b043e0bbe29d86b5279e0fba148c19505a60b6414882ef11aa2ea4020889b090a2742148c2d905ae21cc2e381950246176400285df05a61e9c4ec88ed077e274414884870902279c20383a113aa180c72d8e651cd60e249da83f513b64a6c4f1429185b20b4c16b88730f4e235447689d10a52276416689cb0b8e117c0ca81230562226c45a8241242e024406486b512561d743b087650cfe21ec3bc884702862de414889e72352186c4f648ed85b20b4c16b88730f4e235416689cb0b8e065409185df0906189435a86930266277c088857e916b226c4ec8005135602dc0e580991bf121e690b809118cd21ce027848500a90bbe439848505b20b3416b819510d6171c091800506d20d8435a81e70fee096c177889f00760df2439c2d9059a0b5c0ca886b0b8e048c1b483610d6a) (ReplayFast.packedGroup 6 0x10a409c93750bba1afc38686d3248e18ec9538d9104620dc412c85990d7619fc32d88d70bc2175c2ee88db0a42263c3ea8965136622945208a3506060aec0d7846d0a321f8a290c52111221bfc23484711151236e2b78567149922464bf81b913511bfe38c86ff150e22144488805835e1d0a32dc9d313ba275c4f789330a4211a42b78a868c67196c10f806d06fe196c63c838107ce236c32d86330c9201b41c1837f08520e144c4898318f2201409c8381115e237c14389990af60dfc1c0896f0bde39524b7c37f070207a41e6896f12b225a46c58d8d04da33b24ccce5b21aa003c012923291bf01b41c1837f08520e1432d8989130631e41c088df209e264e2fb90d48c6701b41c1837f08520e1432d8989130631e41c083e702721fd435e8d5502060b3431988df13ba25643d38e5a9313198c265498398f22014036813926ea25864b08983037227741c489d6930726641c4899292c325bc1c4896891bf196c46f821f100a04e4036924713060e141c189610aca23da4c1c5e10bba1c3437185930c5925861c2837f07020e0c4b04973870a0e0465e4961a9260f2403a48f793ca287412d8a0091bf01b4402838106fe196c1f388af11b72c6402948cf803a4e62457c37f0702335a402c06d07020dfc32d83e7141e18ec129824d131e07ec4d9465b8cb649dc2d6813900da1d9c29f85370a6231e4457863b0266094c12688d7100a06e44c488cf1306267408880ed03963dca402c13312e62584465895d01da044440248d7933206e44b7465ba4ee16b463c806d0a7e04e429d89d30a62015432d88af8a625114155465b91ae256402089e106fe0e0409989cd02223034714463380aa0dfc1c0892f0cb6333431988db04b6237a32dc38506fe28c476689648c670dfc1c08ccd0082258412d895c8b5b1ab493b443780aa245451888e9148e27744b788af008233ca13bc26d04ea3fe2036c06d02730c6c554406d8cb601b4091876719b204e408241a7889e4a9a09cc21f02461aec3888bfb0b260c842ef863b0df22e3c95d406d8cb6048c1518b6100da04e40d3853f086d069e09181a68273048c09c81a78d761c4410f413982460a8c5b085bf0a6214dc29d813912ae25b451f80ed0d5a51140d382ab12be2be4402895a827314dc66481390a76015429b85310782178c24e812304ee1adca2282ab0b5a010457d45ad85562d54495857f01da16b44e54277827214ec02a85d90a6e47fc2f18531093a1a5435681331d9a29ac829857f13960a54495406d8cb6048c15185e30bb209dc03681390c6623dc29b853b0d5a12741e091ff00aa28fc535892f13b627446068e5b26ee39d2535c5d923fe01043d38a2e947f17648ff85e3093a2d844a9895712da03b41078b5291ef178c13b86330d4204e42ef821f0c76093447b86f6946f240c5aa46338a62087c2cc8bfa8a4b03a407589da80db196c13b85250a7e1fd43d4821f0a0e01b2292c65b02460a8c5b084368547095c0f8406d8bc609dc350867f16c2048c3568663043e15ec2928109054618ec12c824d00da226c4ef89db13da23544d5851915760cdc49892ed1a461e544ec88210b26139c24689e280db18ec126825716c201b44d381b912f901b631d825716c218cc38c863b04b20dac1188109043e15ec5b08337146e2aec0ae803300da28fc15d8a6b23c224a4976889694d70aec38c87370f3252344428dad0e06494c4c54a3f84ae09641b5823112a628fc44989250f2e02543a080c300c201943c588fc947f096412b889325da249251bc21f0bbe23de6c881308a4b048c3d482a50dee235447b88cd064a0d0c1a281f10e320c0c46888c5119208cc0d491a70576477a13bcb610246178ca098c0118de1aec35b8bf50ea2145ca22864905562fec30e8a3704ee23ac46a88d911ee2334468868d060608cc5938d8304da347a13bc2ab16c206b413b89f9132e298c4ed8a6b13720c0c1198b2684ef06b415583c116c2149453b899b13f6277c4dd8303056e03b41198acd0ec2473c13b4525835a0aac5b08a3f0222261c4d689cb14120c0c1198337057a03b438c858706ba33b43be89f50a4a49bc12b8cc0947f06b41558691147e261c4d689cb14120c0c1198337057a03b438c9304947f28fc07689ed0d1a2f5251fccc51ee928de1558a3f145e27444f988e1146603b4088868d1f0514962928a36a32b37bc0f28de699db11a42b78cec959b1c6419b8acc9f4f1c649324af38a4214a45794c018cc630025a1c2d703e11f8e38c83370b0e1f8a330ce3f03d241fa32dc63b06d61bec5a1865b0cc248227cdcfa11f4e12a47cd4ee987123e6c1378fb49d9b2cdc0f290528e0f0ccc3834d739ae6139a750cea11d992d0e31d836b0df12a061078ee88cb7465454086b70cb6179c31d836b168546be38c85870d1a48a28cac6610c760dc435b517f86721c0a8bac3650b22109c3dd51698b82171c286510789f246ac87fc47f043d33ae13a8ceb03ca4d1442850fb8842087a5bec3c916f9436e1e48962a1a7164c2cb80baa1a310142e89196a19b12f4a4250cb887a36aa862c05d098542f6250909b89ee087a7ebc4ad04ea46526e1c4151b860fea45fc6410da622fa2dec5250b793f2e1ec821e981711dc24280b489271b948bc916b0c0e190c3848a930dba150c16e8c0b09253ee63238ab09f67))) (q (ReplayFast.packedGroup 6 0x81c80392b903f90bde19e8d8f05d9077e18783d505da0d8419e827b13762344073863081ef012435f894312a203dc4a086ff055624d4199868d15fa22043bc87031062077c462846b0a3e0adc6d481431fd2039c0f1826d124a24c4167898883bf01244a880f712821bfc381883112861afc155893506662bf4443868d0e32178c2ef853907aa24c415981df052a106c6b3906304ce2a9459e86db0462081c18a922a83bf0aac49a82b31a863fa41338b3d0446081c0ef892d1252249416a82f68837250c15589350d1a137425a826d04de1d84260841a90630b744a186bf055624d41998afd110a1a3438c85871b063fec23588c50a72201485584dd09ae12d46d991c905e242dc2a186d308be374c5d5894e900b41149959197043e066c22490b68e07250c35f895100921bfc155893506662bf4443868d01ee250438c85e3000a177c36e89390e0611ac46283d512620bec159825b1b06411459e8231040e077c494892516c23484023894b048a223a381c00512720b947fd46ff8092178c00285df17c604dc098892d0596279436e893903f624a40d5cb610c4d03de4a889430092178c2ef84a3093a03dc0d586e3128e123425a8caf055512d64a18137126a1a3485f832da0f20a5481240f792a2250c02485e30bbe1afc36e894f065a048c4f28137126a0ccc3468afd10fe2204925877901ee192432891ad126103de4f28935129e146425185e30bb2106c33d830f15da09ec47c80e701ee36a4462432d929e128c4a185e30bb219cc4a6864b0d060cb420d8c9b026d106e867908b055640cc14a8934865b04c446282ab08d640ca0d5c5e3094612744a1851912a21c642c38049000a1afc3698939065a1bfc4a68683198621fc4408885234620c48f78779057e24c40d58131118a0aac2358ac9058a4094256814083570c6c2518b9d05a2039c07b827d11f219240d582ff0ae61d0c0bb84b508be018420d8387086224f237fc9511286012437f868d126a0aaca0981308dff04e449880050da624e402486ff026e24d412d8ffb08d6504c46246ff8d7e25444a18587000a1b4c49c832d0e06221428c871900920aac098853f18da164c6d2821f127a117c23d856f100a223a024c049157a47d409185e30d4217944918343054a04c429f8acd0b26087c21f92190dfe04c2566c5e30d422af449183430bbe307c371492380922af48fa8d2708f201b22d3c3890fc501268fa8abd0246178c35085df00921b8c18a862d0f0646aa024c5e30d42177c02483430c59012655e86d323ea048c2f186a10cfe1afc15281090092169c6518b0b144e248c19091ab16c21e0c55cc9a714af07ec4e445a7a3ea2af409c81230bc61a8433f80050d7e24e44a1895111f224c4196858706421c0c0fc887b0b4e249469491aa8b4f08c438c832d15725232024c5e30d4247d409182a50262042455e86d3027219fc35f816f0b4e012408286ff8a7e048c66c4049800a2f9c0248acc8b57048c35e45a78b4e25440af8a268b4f169c37f85ab141a057c49d46ff9286057c50b45ab800a146c2d58939127e0cb41d486ff0e0516ae28d917f02be22045098821075213a22d3c5a70b56161c2c58a5714652c2e19c917f110a1e640cb80911cd91f7ea1887de95ff18443098a8495f725dc57cc9a10372279a52bca57127e298428d8a868857255421589aa957b47d42ef85e30dba1a8419d8123054a1b6c098853f000a0bb41b58abd0c7611e42438acd816a39b255ecd27235608bc2c98aad888e087a490c5750aee2482554c41d041e4654526c03f112d291e57f81631615290638f871d15051f8e3f18a3f83d2078c8274a3586960cf436e4a318b2e2f82507c6e10b2a1b724f7c1a9035e2ab24f2c33b054d275e0b88dee9117222c5aa474583061354235811711b11c062c787450e01274e2c8821e939b14ec1f349b3981a38ea4d4c4df053627ea4cec59323b92666809901d086a3c624c7c68d1ae6196a4c4c30f04f5260e020897f9cb60794719496f9a7612724b4c60b0ab610124b2c2e504de312c8b649619dc63b0c6ac8ee092bb1a54957495985a60f02499c645094123fe66a82eb1711237e55e914a87ab0b441ea48db8bda3fa2465cfe5070217bc7ef48af803a47b20d3c5c10c12069a454c059019a4e22452c14700a1225605a9329016d21be2f4886e9123003c669474b8e961f9c038839702de4c7a445c1e303d23e42254c4a91f0240142559022895312a47be84af20011c1e0f48b368dff220441084e8895312b42548f76826b068c09a46b78212068232dc68d0e0d18ce3198c090606308a319c30b060e2fe22e6c3a9012e3d422d6cfb71f9a3ea408c8f828a431584202446d87020e0c055845c886f02a48e542bd960e5092036c06d04ae2d0a036c13900da11b43b3853b0a7e0e0c1bf842926ea001c02a82bd04b20394a38808c857b11b429f853b00da015409c87670a6e0e0c1bf842926ea001c045865b190e10dc29085cd0b5a0af22e6c05506fe222c45786ff0c9225644b4826d1dd10af616686b70c921bfc4ac8895119623fc15e85cc88db18cc236828291171bfc4ac889512ba232c47f82b30b9b00f42e646ff86fe0e0437f87e3981a396a37fc03f0082222a32dc9610a43274c4c781b912c911b610f857b00da0dfc1c2898918f20e041f386330706) (q (ReplayFast.packedGroup 6 0x222c2ec85e30cf247fc17f89d10e0e24ba17fc5d90bc619e466f87e304da276c4f484af0956181489840f7809203dc0f6c137068e04c416581778e120a9a09ec1e903c63c9a07bc0490e1203dc50b82e50d7e03dc17f8a73009204f436781771ff617d47ed4177942e0aac4fd89430bc6176408688eb16fe14fc3d4832502ee19ec0f684d6864b250c155870313f50bfe17f80f70092106c19286cf02790c9635182ab13f6285c2f185d914ea16944ef867504b6193419245a592861a8c2d28a1688371a8c17f80f7142e250c024813d0d9e1b4c2d28a750d46178c2ec841b13bd1b4e15589fb142e250c12d89df0b4b0d0426bc15f122d0d062f185d9063209ec603827c85ff250c07b8a17065601242f1837106d2048c539834111d6135c4ef82c7059e27ec235869f12e21aa42d282ff05fa245c4cd821500fe013c2d446a9846a090c4dd861b14dd169638e85490b65135e02480ef04c60d04475812314e603dc50b80490bc617644fd846b04b604f43678a75083719d49644341824629cc07b8a170092178c2ec82cb05a227ec34f89df04b604f43678a750cea19347fc8325a0860a6c867413d942e250c0b28a6c81ef250c02483410dae29b40b082ed0626245a077c7090555012602480ef01ee04f453b82ab0d1627ea09ec0f7027a012409b81310596279437f4265944e1a0c51140f7827a03bc02480f704ca1a24155832d061a048c2f185df14120a5c14c832513da46b409c86690db612740fe8690864b048c131826d0ec21d9c35d426581de012407b82ab065a0c3409e85e30bbe1b7409c82651412289c12d89ec84cb1a2407740f7827a03bc07b8ca30092178c2ef86bf02122f8c09b81310596279415386dd064a0d7c1b1821704ca106c09c82e5139d106e20d81a905ca26bc4c58233060606247d3888505761e644af92ed03de011c44f441b9572289a132c26508361a0c52b8a268837288c0fd89c4851b09b41378fbe827b03bc2f9813c84cb269c34189a2827b04f407780f700920994155828d0782465c196830d05a6504c22487451fee08247f8432d8d061a1c504430d951a1a34502428d85563fbc111874514121a0ca098a0484cb01242f185df17c604dc09882cb13ca0a9c371835f06c6150c1ea8265214e085c107898084cb40e42ef82271e6618b422d84470866114c10f90a10296053c1fe8f9d15a2391a09ec0ef0092178c2ef813d04ca2f8c09b813113760b2c4f286dd142e07ec0d5899a84cb29dc15589fb0d0a088c53983c1232e115416942239fde0a6c81c41fd878214ec552417781ce1924331866901f229d44ef891705660c1c3e88aec827b17cc0774115859e46b2077c0f71946012435f80ef208a045409b8ffb08d604f408b828d11d629dc8bf888123de05dc4028ca683bf176400e8015213a4af476741778bb2145c29c853d0a7e0f048ff8a3314e642ac84e83c90d5104f602480f701de045409b8ffb027a328c35f8a0922fe22048f789fb0e8a178c0c28f3902ee241c0b089ff0da60f5450390ab0af2137426b8a87217e117c2dc82f082ef0014189948b02fe0bb44e58361067a2f5c43e815a827b27ec3a285e30bbe1b7437189f107aa42ac26e90bf093a057c48380f928e1045602480ef0bc6177c155813105962794371813107aa517485540ef81ee012409e81fd065a32dc65186bf055628248bf887f2346492c19c89fb03be1d1408a89f905ba178c24e81a90bca177c0c280ef20f23d8c59d8221044618b4132845308b6272c90c830f291627fc0b0890681df0b7435f848d04c227fc3e587c70da61e1c39a9149140e05ac2b8830d0ec603bc9c78176865b178c09e849d01ee01242ec8287026e0cb45de810d022e0a544758119030a415479683a523fe103423e853d18aa087c837855908a216920fec5e3027a03dc65180490bb2177c35f86e303fa0a1c19881370e063fa420d82e50442285c5138a150a3245fc440882109d200c44919193002a00747569187200d248e7f485e5243220c60cd901c8e07045c37fc2e5142d0f561e0853d154907f607b80490d7e0b944f88a2704c20aac19c87c702122f8c20d914926ae421a09ec13d03fa0f5417289f087ab07f407b80490d7e0aac0848be302620b2c153832506be0d8c1ea841b85ca289c4d782270e010f561729087042e083c4c541fd809232dc16e813d01ee012435f81df027a012415580f713f61d141ea89cb03fa09b41378f9721161304264841b20f10c4617891c884cb09941338fa683fb09849f487c7229206fc10041df99460aac504917f110a1e6419c8fe9032e024411382f7135904f607b8ca3035201241438331026e07f453b81171fd2351414486ff0622269c1038703041604f43ec835d13da1cdc3be81df044e065a381c20f040e351435f86490e062a3c185927f0dd90c467f4800506224b741b08363067a08544e481cb044e25f478c887d03dd1c0e18a82ed20620d8c1078d048dff0b9451344b581fa0a020fec4a31946178c2ef86bf22fe22048f784b51fd207f414482e50dba285c37289652066198c511851d0d4d12d60868117052a23ac1ea89df04da09bc3b0908b09821324a10841b823241520fec2dd194645fc442879911021de44438719066206a47f4819705120244113802903be0bdc4d5813d04da099c3b08b3d0992) (ReplayFast.packedGroup 6 0x4cc025897912b6232434381111779012e26f841b00961d9c502887d14051f862fb8eb88e67177c23d86a9015218a235bca85117a294c35b89a48b9b01242e692cc8d77181484046b780d2184456f8ef709b63bb2354c5df08f603bc31445f9864e17e22e6c5c70d761adc024834d054e4cac22f81830122111c06b81f103f20be43e882210c3602a42e689fb14e625c453788b105721aa4300887d035e207a2e6ca410fc2173454188bb24061cca40fd1a1156a0a4c0f348058e82202456380c7087210642d8473394ba00142ef88050c0628ec23e840714a20794822906f07ea0b943994727851e1c9a2e6c45f103e17344fb887f14b5207e161889d11721a1c30082431b9a420460d90c68b9b117c2e6847d103e27cc43f8a38903f09041d480a48b9b00142ef84070b9a27d443f8a4e8b9b06bc2c2851d0b82117c35f87e511a61b3c2af848b103e1a1c50185cd140d207e28e86c509ce15d440f8a8510aa2ada469c9ff14f621fe343887d8c02201684081e315691f86520845f0d7e256c4bc896b12ee224c28e86870b0a06bc3f0847d12ce17344bd87e50d9e25d23f2cb410ad236223f0c963172e0ea488647d1888e00142ef80b7090e18a206bc447000a035a35bc5c100920d3435b40d78456035c05b4775a0c617bc8404767852a0794863404b821226a427086af220607944ad40498096171c02481230ece1aea37fc005049207bc699822e8b9b15d438f860d25321bc2111c223125a02644474223813e025c44c41ed82460a8a07bc487009b120c029404980921c243e886ff03da088c025932b0b8e03dc02482ab064a1dd416a815b009a011c3f0811713e622743f284790b9a27da3f2c9f3140a280c0f885ff049242047b5822713591f8649a894d12760a8c4a585ff100a42023bac2ab0eea1f8401987e5126a253415c851d10fa24b40e5823511a642044a58605090624ea43ec2b9069608bc30d8231129618044698805852a431a3f2c033022e281428e87e5100a26b41a5822f0c46186c12589f7140622743008097156920160198221100a0be406ec5df0e1e07e431c80dd0c5211dc0294805846a0cd4161871d0352117c3948b3d0e8221846388ab7113a121c50147e586e20da416887e48fc30aac3ba85c702b60dc41b482d1242e1f8408b87e59396085c0dc89868fc324d449682ef039607a484047d18dfe07b4025932b0b8e03dc0028c0b0e8a21dc223822b055602d419280d501a2056c1b482170fa2045c49d893f0f5224a23e8c9f713e6261c3d4c3a915bd1dd64ad811712491d9e38480488ea33fa41138f188e8b0014059847b01751cf623f86288dff012c02481ed04464cac3848bd483db07b402446ef807e46522b6c56d0ad2243a272c5710aea2912195c5c7000a177c26687210842101a111c0490cfe088c09b8c690261088e33f804b265603dc02485e305561bbc24591c9093a1b5c195832509c2139439e82230dfd1cf614c86ff926a1b4e4f8815f120d139607c921f06d249aa195c67f0d1e0aac002893513e20cac4fb862308f626b444e80b3012a336a195c9350656139466d809f0da5139649a8589000a0244605819713e61e5428d83a910421392377c67f00964cac37f80f68da7025c4d6889d069603be125822e809703dc2f180ef026e012c36983c10dde14fc2dc869f09be17d4348470b8bc616e437fc5f509bd1a462f1853f0d3e16e41e084df177a176429c91ff0bc616e42fb910521b2046485544df8d22137c83184dd20f11bbe0f0804889bf137c270905a8d5f0a5c14d86ae8da7012c024853d03c119ae34886ef1779169632581748aff3fe414b90328a93409414b8ff283c31c3410f404b81ee03bc19281370092178c2ec804b02460784385821f0d5a367429d849d23fe3534a2484a903e6106c4b641e182460c9409b85e30bb22fd43a886bb078214dc34891ff289207cc20d81e112c6333471141e183e6106c4ad88c912c6118414b87e10796401a025c0f701de0c9409b85e30d3e078402581f312b624944bc88c90a3a1a1c15c8ffb1fd215243ba885502821a9c073826d0c920a044ab45498b12207c2fb84e88097178c077869f01ee0c9409b804b09af3fa42f68fe48097178c077869f01ee0c9409b8bb90066078407780f7064a04dc02485490afe0f843578297126a2364502895b0b12147c162866b00961cf426b43e187c234c22bfd1c9183a0bc22a4c0ef01ee0c9409b80490bc617641e0805500a209540f882cf0a923fbc7fa84db1fe6472424e86cf05e2128c33a8c891ff233ac7ba4549800a0a5c49a88d9140a27cc4e5826d04de1f942ff8a030c3618644d680bb13ee027c5d144d7926a001444e92ed135a0d2c3118249016a08ba0f0c5e301de1a7c07b8325026e01240ee841b00aa135c0ee8137064a106c02a80330bc61a7c0f281e1205a3fd414b893511b2281428f866b0efa217c355864904de272c140857f07c230742a4900c8aff106c0ee85e30bb234c46aa900d1562152626d902089af03bc09b80f70092135c698821f0d2216548e444d787c23074348441b8a9215fa192c74508d62312077c049064a0b2c09880ee864b01241a385e30bb20a9415381310e161a5410f814b0a7a16e429c814f07822e748ff81f30cf20bfc4bc895712da258c497864f166e36bc1e88fb485ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ca496c9230f522434241848708fe11e4025932b0092178c00285df0dba1b6c19f91ad295e4b74658808900d6049c3fa89610d420c349da8ecf04de3be2491c7a9121a177c002847f08f2101c02585c10bca178c49186db2432157c1518cef01ee32b2491c7a9121a18e402580490dea177c23c88e5983207e23d4c90d0906121c23f847900964cac2f1800506e20da409182cb05aa085c34d830d011602942e186fb124201ac75e81e51de5170e1b483610b851bb63d488e480d71bb403589909243178c2ef817f0dea0c4c36e48bb88ee0144002808b03e616bc42588bb1bde2e3473c45af88ee11ec02985af1191243602585c10092177c3138625088e4a1a196c34525010c36196830d14e50cb61968a770d0a27ea469c8d31506180c51d48d38c02181451c48bd8bc61a6c4be8979112625c44648b9712c61a0c01e8e7c80971c2402548bb9cd6079471b45af88ea16bc22b48b18c020dd23d4c8eb11c21ea4466489d88fa07d421748299052263228ac03b0a2921d60f9806b107e2184445887510ff24044c280e9119921d62ef8005080e20ac540861107ea296a430c9770c22254a41fc66b1622257a035c6ed00d6240241ec9011316058c4cf482b9496286c53d861116211bb641580650dd920ae4468069121d1dfe106820f1d3d169e2ec83a5114e228c2d388ac8e6738ec379c5f71cc91bbe2ec840d0742014c3778a3913e628f44d8860d039641f40f48e3c8ddf1f8c37786f11172270c501803f039626ca378c6030c1a44241e58e788ddf2a1445e8a07138e180c01f81cb1c751bb603588a68d6f0774029866b0ce21dfc37788a68ce32bfc376466b9d72078c6f8406b95ea01ac44b45cd912e00f446645b184aa2e0a2bac0cb048a08dc4e144b592021bcc56f42158bc635ba064c20f1cf102964b8895312d61ea44b1404b80920d3400286710cd6012437885cd0246012c1b48371014a085c4d140a58b9a048c0258a83096a01241a6867100ce29442d8847d25ea28ec40f8b79172d019e0348611031d012e25a81af0b9a048c5208049069a19c41b4837108be00140528847158e1d94064840d107a0244223883f009614748e486cf042e022c0bf89211055012e2e684b5014a211c3b280c9107a024441f8049088e1034563812314820d34338804b06d20dc499585c708be0014033821500c2022c33b82050e65085620681af042a1bec35b8575105720ac2c2899514b601a433b483f86d20dc4537867700c201a410a899a80cf1474295852314de23ac5318677099e0184033806901f20854480483da59a01223b1c14902660b1c08140c9814a12d42e68049069a19c41b483710b62032410b89908de3024496640c9908e1d9441e880708be177c23a847d0c52485c04880c9103e1bc44b840c986d20dc412080c70192018401f8215131916c641f924b108e1d9425a8049069a19c402585cd06d2117c2ef86bf047a16c423a847d0c52485c04880c701920184032803303e605fc47e803f12191bc64b5812d12c516c61028005149e022c37d8a530c1e1d8c0bf890e814b12d4024834d0ce2012c2e6836906e2029453792f50b6217fc51982170df611f44cd8aff1491029625a8049069a19c402585cd06d20dc437880a5042e26844c892f508fa17fc4c640a586d2117c11e80a525ea30ec2ff86fb14a611f451e40a588be177c527847508fa18a452d8a39242e0ea404880a512ee207e16a874180a207ca378c4b50b9a01241a6867100960da41b8845f000a1afc206881f040a08f403486f1011621d437d874115fe031c2d88eb90122089c11789c2903f0da41b887330b62183410b86fb13491cce1b48371042e2682378c6fb15fe16c4542820b0aea1bc2376c9a10c1a269225ac5cd00920d34338804b06d20dc435f84b5042e225a25ac123117622e41b4845f096a1bec45e44b58c1e0c2c61d883f24961bb43b1864d0c96223444d84b5115919c6243873280970124002804b0cd711e42fcc61b016e4b322bec8b1112e22ac3d488a2809719242e6812305620da41b8932b08be178c40f86cf0942085c02588b1117222ec44b851d047e0644300889305920b5444e813311120446088866a83230dbc355404b903e1b3c02481910c9217341b48371042e178c250812300920d34995887f0afa0b1c16882cf026621cc40e8091009515f61b48371042e21fc0d7812314820ac4024857d1246147446985f91406287c4d089e70d0e0bec193823d18c917e643f82b10246248c28e8a4108be091449686870d4e21744308ac70c6a16c42ff8671130a17e44e74671848a06bc338898b05f60c9c59e46718ce218444a1ca1108fa2832496c5c112b60b541a94923948228145418a23134619c44f448d386ce2be22bec36906e2085c1648afb0556042416582c906d20dc410b8123056209142be836713d206e44d143678a3a18041b386aa8afb21cc091837108be177c4bc8975119214742be88d308ae145423a80912761234e0d781231482117c2ef85af007a18a44b58963242e11f404887e512cd0d9e1b392f490ff06bc0918a4108be29bc50b899b048a0bf443f89df0ce227ec16481b912e119c612281af0ce22b1c10785b090ff048c53982b1058e0b3c4fd8971064e21f630091a0903f173409185c100920d342f185d90cea0b1c16883528097) (ReplayFast.packedGroup 6 0x2674371485d8096170c10f80a50092178c2ef849d0b7212e429b8877287a04cc1a98ba9274a0d7c1bdc6fb0db90a36146837b215120e61768313061e03fa40cc34d0a7e1a541a944af9a9a512414081f30f4e27444ed895711aa414c445898303ca12ac25791308f4f07cc14085d923fe24bc270828d0f4e28bc2d2896c8f4f1e9c59b83cd12c51d9e2ef85e300922ea42e193a50dc6067c025821f0bca4b8440c92188b530c342d4470b8bc61764140827b0dea19ca348c8c1119a019444445a98a7e07cc3488a7313f628cc4b885a90c0a1d9c84040f18096170c10f85390a7e2e740528049287a1c2c2ec85e30cf229cc4fd891714c6277c07887638c9e2b5a385c70b0d211c1e0d781ad1111085630d80b682d300141288247016d04462f1869f02d2044410a46ab800a177c11592608acf159c61b468792ae2a245a645258d8e149446a4653a32e178c2ec813317a214fc29c814f029647fc0f98b9d0cf20bfc4b8895712c625ac47e896d075203c41468f9a8b8701242f185df0b2e168c48686db02a30cfc60f40a5814a0da41b0804b009249e4486821f02a206822dac57f0a8f212c449854711911696020870711a915fe4978957139e0b9449544e1999a079c4b141fba0a628544cb81fb13711376473896d007622b2262c4c512da299c5328601166d13168298b37189a0794113895487470154464895712c62e5c449803d12310dde2f88ebc842b04cc53989fb14c6277c3278ba515ad04460888a05139627e432780ed1f7e3e042708fd882d304cc2f1869f11d623cc46a88e711b2137c3278687222644d426e857e814b0dc4025863b014a0da41b8821702460d8402580490bc6177c0b486fb0b86168c93c921f02fe068c5d4821f06a61b840738c8900c208543b1851725c214d42628c59058e157c54b8081034a224c464895312ae258c11e865282d30da41b0804902d20b2493c890d06a505a6052836902d209e490f416982461924052836906e2085c2f185d90cea19e41bb91970b4a01542da88d3145a048c15888bd120620e43558a6f1472296c478885d0082118c1d18168920714742938a32917b465c5398a3b11e62e4c0208e64907320e448889d890730ac423281908b6b048c15888c912d6254c4bc8977172e119411f852b03211696025853507ce1324a3843778bb2178c0918679014a0da41b88217009601242d0821f06ee145c35992e10a6a1e2c02a891300c22bec0d288c912a6255c5cb8963112608fc01e865304da392a0d2c05510961ccc6068b9a814b0da41b882170246012c02485e30bb200140d285b5058e02942d0821f0b4a170c37d867906ee14d402a89130c76021c45e884b086201ac8b145a5814a16d416381a50096012435f89030c32168410f88390a6a0da437d851701fe0dc410b8123056224b44c289e9120a255c4f589db13ce0c2430085a4925b0da437d8371042e2d3454486c71116013c05592cc924723c4466860f11e920e61b486fb0b42087c28b80ff06e2085c02a863b1072244c3d4884b125d244e05593329073048c158897912ae23f44bd8b97151220e2481c04b009202942d0821f0b6a0b1c0d2836906e2085c09183610bc6176400286750cf21b4429a81a10346015410a80ab0c76021c2298cc700d620fc1b3884b10c321844b343679bda08246f940a58b6a0b1c07f81a506d20dc410b812305620d8402580490bc6176400285df232e49e448186490cea19e4486821f03460ddc29a80550c762bec5fd86cf081618a421480a9011621d42be80a514a20d9c524490d8bc6177c2cb85a30dc5240e024836924f216d416381a506e2085c02585e30bbe1bec2e18a0f259a087c31d89028b4b15cc2d2457982460ac44898a6914ce15e43268174920703fc2ef86290152013c3d48b4d125e2a24425888b0a6a1b1e5d286c711cd1ea60028087130a24144ab89e713d6226c032860f0cd516d61b483610092178c2ef85b506c20d4c02441a586d201241b085e30bbe06942dac5970b460bb437141a58092012c2da87a9059204cc1b081a5019a07ca13bc2771ee91ea61b885df01c202a405593068b6b0b3c07f82c90266178c091869f03ba0da41b8821706c2012c0248005010e16d42d081a5198e01ac5d4830d1d9e3af47568ea3052a2c922dac00506d20dc410b808706c2012c02485df0b6a10b42058559034116d68cb800506d20dc410b80870bc6048c34f804900d62ea41868ebd0bee3b92025c049000a1704025890d08f211fc24384830f5216d41b083690b862d5c37d808b124201ac4728d2906a52396028932b014a212c8ca45b5921a18e42ef8479009601242da89030dea2392481c5b5121a18e424384830f5201440f7847f0bb20e842ef800508f2101c025932b0b8201242f186dd0db60cfca5792dd0abe022403584b519de1bb40528e15120619ac51b8de901d2377a2dac90d0c72121c24187a900a207bc23f85d90742177c0028479080e012c2e385c1009217942f185b50dba1b6c19f91ad295e486407f84d28b6b121c241805108fe17641d08479265600145b086fb2462022c17c83210dda029407f806b096a0b0448185b51a3224bc4ed47a9921a11fc243804b00921ea4491892d16c21bec190806b08fe0014243808b090611e499585e305461fd407b80a50d360cb41868ef303d2)) (q (ReplayFast.packedGroup 6 0x21c044806102a20444024859d0bbe2d8418f82170462093c12381690f5e11d4314416981fe0144292888b1192256c4bb896311262bcc15b846f2569032e0028063010e02240a880cb0dca04e45ca8c390b52197a0aac5e30bb20552065c0490b3a178c2ec85df15b21b7437092cd0196087c2e8853102ab04043398280819711d40b4831680c70544024859d0bc617642ef80cb15b2018c1408d3d0a5a087c0aa86e10657125c2e484cb08420e820aac0cb2462018e0658ad902a201440f98063040a044419581390cde0554080865f24de01ac107883e865701242ce80cb15b2054408885e30bb200142ef86dd0dc24b3419585cd0ce617442e4847908fe101a2e6c531043e186c3e8432b82aa1a4ca0040cb80c603fc06583058a4a1dfa069c0c102463702065c0cb02a20444024852d01a616ac0aa40d380921674296821f019603fc0a881110bc617642ef81550246198c63786930dba1b6c45f832b0b91032e07f8151009216742f185d9000a177c065852d043e11e423f84070742034c2e484d3060a19d437a92790bf21b8a182c0490bbe00142ce852d043e11fc23c84070b92178c33186e10db608548dc40cb8a4a03fc3bf8062818301440f9888b0745018e10c80cb02a2014408880490b3a261c4c688971202173415b852908e203040f989530482018c0738d3d18c214b4035821f08fe215c0aa406392a6098c4c6828100c603ac4cb8669134618144eb40639bca383c70c80631bbd030648080ff10fe26146f28e0d1c1e32741828063051e096c060872e8197054408888d90196086446640cb91c2222423888c100a21c1c03281f31192212c15a8c9901951c9e1068e948d2308346f345e5841a37a2184c295052e3102065c309047a01940658de70e4e37a22e1ca050c0a27ca26ec05103e6256c4b188c911262e5c4bb803d17e238ec7258847052a1df468b415580a207cc10c815512c623244a98893172e23f401e80651bdd055610c8051109628b449591950d22234c71d8e790422268c4c689a1130e11bc14b837482a3217426e85e500921674297821f0906170c0aa81510252177c00282a908fa101c2f1884124f21b8437192cd012202dc909806b107a2a04415820f0ef5210607f859d0a5e087c23e84830552178c2ec836b06d221040f78219095e21fc43a83150cea1ea40dc868690eb086403580ff10ea20ac57b890e90bb13742f285e30bbe05fc944919889bb17942e181550092054409485df000a0aa42ce852f043e11f420385e30bb21374367867510ba1724946485d8432177c00282a9080e176403580ff10ba0e94292877f1d323a5c74f84151321217624b920c8ef71dec0c788ab07ea229a3bdca5b07ea293a3b3c6cd0c51194e11c82451131179600280490b3a14bc10f847d0116022418e84830552177c10b82470c51170e09180490a5e12c426ec0490b3a14bc10f848305521dea0aac04902a204a42ef800505521674297821f08fa101c24185e309ba048c09c85e50116170c32f949d04f601ac18786dd0d2621040f783670a8220fc544867102a90d9e1b38df08b870014024859d0a5e087c23e82a90906177c2f2808b02a204a420385c30e1e189226ec0490b3a14bc10f847d0552001426e808b0bcb471c18b81690345137602481510252177c00282a90b3a14bc10f847d080e120c2f185d90c4a0d342e1828109ba19cc2e4920f24e1137610c80490b3a14bc10f847d0bbe0014154840702a204a42418625069a170c0bd806b050246ac2f1866f1a4a1b3c24f870b16ea0b3c1ef8541107e12bc1b384dd01d623f401d888c8b8701242f185df1a7a20e42e4927124621b822d4c66f0201150610c88cd1192238c1a988888a4b1b1c2928904895f222c3bf8952885f17c475c435380d2083c3354151809216741548005112a05420aac03b114d054669c8048822330bc02440f1800a1204043842e814b11141df40858bb2178c29684f109da19e4025c2ff0f4e255a024c5d90092012c05285c3043e2174042853f0a7614dc07883c123fe0d1415386ad095d021602585c3043e02940248877287a021408880f1029605545d485a881e321742e180490bc6177c1ac813301e1044642e804b0b86087c02485e30bbe14f45e8835901e32ea49d2815108a64e9a042c049014a21dca1e885d0096170c10f80f10502021429e853517a20d4c3b3835f243e0442078c049014a21dca1e885d0096170c10f85e30bb2177c07885410dea49e413d86790a720d64099845317524e9a2a0c5e30bb219cc33a853904f60d7c1a940f18bc617640a881330ca614e4a388672810b01240528877287a217402585c3043e03c40a88653243e51c4189808482a3177c5d48c19034102160788281078201240528877287a217402585c3043e178c2ef86dd0dc20d345d492cd0abe0d4c0a786530d562a5c29c81f302f6021417f863b0d0d03c642e85c30092178c2ef80f102a21b7437092cd08a6157a0a8c0f105020f0402480a510ee50f442e804b0b86087c2f285e30bbe0cfc9d292dd03460d4c0a784530a7207cc94586db05fe186434340f1809251c40a88281078201240528877287a217402585c3043e176445e854123fe03c40a781f30afe0bfc270895b12be096c4ab48bd90ba012c2e1821f0092178c2ec85df0a72134409983a11752) (q (ReplayFast.packedGroup 6 0x11d43f88089093e487c60080f911a6151c9018e7c858302d4145c45b1559031e06e831f16c2086403088931bba25dc23982450096249435f8955012a031c3ae887b05161b443678cbf12bd0a2e0c4897c81bb086400281a5043e037423f92e5191d03760d2821f009600142ef91c701ba11d413cc0b50ecd094e2f185df295e1b7206ec04b000a08640d28089063a085c12380b3049e0dc411891c7043e018402485df0d7e18a43138d270552110c06e82a718de144c1a0812f02ba03e410a85a703561bbc49e809513690856492889312aa25ec4b3897712ae0254183860d0ebd0706278821e8357234c05341a58092178c2ef859119c105560f983a30a8e24ac46988ed125e465473d8e3b058227444f48d810a520c220a8c223127e22ac04a89b6827f24dc44f8095135d04466fd8e0505ca2ca2072c925019f257c0af88fc814f04f470040638b8e051c1ef850c80970124053804b00c6177c21b94a0814f012c0538a3100c601242ce85e3000a177c23d821f019e34e421b81a3259a210c277835f0dba487c4ce81ab0119037e5178a650c66276c53385ff0af1033e10f853301c2037c12a836c814f012c024859d0bc6177c0d192cd067e1b8a025c063009216742ec80050bbe02ac09f85c70a5e1eec0d2804b0d9e102c21480630156177c00281a500961b3c20586d1009204fc299852f014e15742ce85d90b8e1eec29681f3019e258c4b5896d12be259c4ba838907ea2c7a067c049027e14cc29780a70aba018c05581a5019e012c072859d069a313c1df85310a5a0bfc18d921f15c103961a685330a5a0404081817903f209e4918404b814e01242ce813f034a0d3462785330a5a018c05585e3000a177c025810104a60204a3986e08097012409f852d0bc614c42ec86730a6614bc053855d0b3a06941a68c4f00c602ac1df828103e6012a053c0490b3a04fc29985c700c6039499780a704a22ddc1b640e5809204fc29685e30a62176407286730b3a069429785c70f7614cc03180ab000a177c08883691a9a0a04946852506461b5c205811b0efe4c744c68997134624040e089848223012409f852d0bc614c42ec80e50ce616740d2834d189e14bc2e387bb0a66145c08886bf02fe04040aa8151042a23344c389a5132e268c4808985056e1934829829710890856024813f0a5a14c4072853302fe04040aa830482a3178c2ec867302020554292815081cb039403180ab0bbe012409f852f0a6602a431494490f8103960318049027e14bc2ce85d90b8e1eec05585df000a0694367840b0da20d3462785330a6214b405481110bc60dc41b480e5014e0db416781030cf24a340fd852502a22ea42a584f5042a0a5c7e3854f1f990856483816313e1069603180ab0152325a0a8c7271f36265a09fc063015201242ce87d1043d04e6765826f1de9018e024859d00c614cc10f8129000a34e4223889481971a4c2894063809216742f185df00c6032c18c8151027e048c2988139043e2b6436e834d259a035c0fc4151863203f490f413f82a2014406581f30a8e018c18c82630222178c2ec800523fe04fc1b08363069a09f434e8921238e022c937818112b62e5c5624181851624aa09fc5d902a247fc02880cb03e6151c031831904c60444024859d0bc600142ef818115b205fc90f81a103461b74371806101ce042404881a5043e145c627813f12560cac5b08bfb133a022a09fc5471192258c449813f08e2317c06241a58bb247fc02881f30a8e0694258832b12c62bcc10a44b1800a11fc5b0808a865701440f985470517234c18b41818bb205448ff8051019607cc2a380630632098c08880490b3a00140c084c3189e087c0bf81a1034606940308c5d01221f4430d84b1051636620c0c151009216740c08bff065506960f9892b1c96258c5cb926919c906062ec815123fe014406581f30a8e098c2f181a50ce61b940c08e4d1c8a24ac107801d12c625b41c4879e8303069428b806301960c64131815100a20444024859d030207e418b85a90c321aac0d145a991a6085218bce5b1cf20a2e00e8dde842b07cc464895b12f22e5c162828a830301440f985170b8e012426a85d9000a0dc415886b3062e18ec0c0808b081a0854464895b12f22e5c145c3091c75085644588d31cb60a2c73a41a58b8e018c065831902a20444024859d1a8e48c413e8317059e05fc0d0863b042a13cc0d28a8889bb3a1474382971d2508562ce800500c206840d184f5012212c430c82148963014426e884b11a62b14406432b8e12142a0b4c051091207cc2d788d31175032e03180cb064201242ce85e3000a177ca38825302fe040c3d78169069a1b8c2e48423238e022a0b4c0cb00c60c8437d80490b3a032c031947102061ebc0a881a3014a14b408885e30982198c624850a8197018c0a880490bc617642ef80cb0a5a05a433a812304a612c436e4253867e20e4910416980921674296821f0bc617642ef816904a61b6c370834d1071094e296832a82d3012429685e30bb2177c0bd922109a61b848ba83a0819701442f185d9020619ec90f922106d60da40f785b480c70544024859d0bc6176400280630112021c06580ff02d216a433d85cd04a649ba2e6c52501fe034a2d4c0490bc617642ef852d043e109c68c93150cea125c09184b10db505a6065800500c6) (ReplayFast.packedGroup 6 0xfd2034c07f000a022c0258049092e1b3c034842b0356169c377809512790446046813b02920da4024853306be0b6c10f817702ba2ffc0aa87f5032a142c1e9810900fe012c00285df090e11fc23c82c1045e18b40a88215092e1b3c2158301027a0442180c95b12c624944bc896b12f6224c19785270e3a139463342158bc6127c07c8300811b17642f18049027614cc5ff814905b6055410f87f5032a142c1b4835f02ee0574558800509860f4c08482f900fe012c2ef86bf062a0c4c08284970db6023430c854a811b2ffc0028afb01e2023416182c100d60bdc35b865304290b0e19f8a4102ee117c23d86a90122133c149c293056a0b0c50244cf92b6258c492897912ea25ac29381a9066215b45fb429395f628b465091a1099e2b14270828f05264202267c9870372272a0bbc05301ee03543544149809204ec29985df029207e438784cf043e16640bb44cf8e1e177c1bd833d05c3189c0c4c4790c5905260aa813b031201242998bff0096178c2ef86bf06c20ac4091814d02920654267821f0a160b8437d849715c50b8600284c300fe012c2f1849f243e0bb41bd86cf09a60b842a5c48708fe186c18042e18bb247fc2bf84e108be0014520833f15f603c4343808d111628b45c58635118e2c2442482fd05c22cf2269c47908f60cfc59b87a886f7178c2ef837a899f04245ff85df0b32166c27d862d099e0bfc117895b124a25e44be809106661a143804189809214cc5ff818906c2048c0ca85750a2506562f18c48831301242ef83d303f216642cd8177863e0cf4316413b82aa012c02485df025e062409d8d4d0a5a0f4c2cc859b063e0b6c0ca862c827705dc0aa818903f2012402582db025e0f4c0428313064201542e3807f0afe18ec343888b0836169409d88e087a701242f18bff2676144a16dc1a5062a0c7a129c32104a5062609182da82ef01242f185df06be1c3c0bb852d099e125c37d86da82ef1c3c1b081550bc6371c387836106be012c02486bf1afe05da0aac04b0092178c2ef86bf0fa605541af83610e1e0d0c19d86270c5a0c7c37184790a96174438b8177a43e06220aac04902aa0f4c580817702050f4e02a8d65243505de024852d02aa2fbc07f81770996125c1e982a706d2178c2ef86fb15c505a623d847508f205a21e9ca9307760c84176417780920f4c2f185d9156205dc34c825306421bea0bbc0490bbe142c3f885c10b324a9a0aac0490fa6176438b805502ee14b426984cf0742125c1a79107055613ec10f848108fe109c0aa417780921c5c02a83d30fa605dc4ab8979119225b4076864f1f2a17dc7df417780921c5c445852528e2487c129836902ed0f4e5ff84f109e60aaa0c4c0550a4a222c4ab8963124a25f45f9896d11fa24bc59b83d315e606a42c781890ae6202a2bac2ed063d152e10f87af0a663532258c58f032d121602485e30bbe351c1638d7b0b9e09f434c831b0db900e638e8038886f04bc49889cb13b6235408684a887eb24c4482816113c50e8e13a8ea086570a044ea89f50ec6294206ed24906560372042c533025e02121a0c929012a225a195c9b1138a17fc4e1406992c6254c4b6889312ce25ec034829c810b14b4299810105021494298836d010a222c13c895a864714bc242821e863f01242f185df0b224fca180c005011a02ec0a8806b1d0e3a446ac8e8e84a3001405d808d290e054403584dc844714c4299869d025e523a063c2951b9d01fe02485df018e01fc154852f090a087c2cd831f0349085e49a89f7013e26b203fc0c704a201fc111944906d2085a13cc7611f5217d47c342238432031c03f80db019a01242ef8533043e16640d2832316c218a2071c21f01071664180407f83e6086406380e318d60c8c06880830bb20e8403f80490bbe088c47e896312ce09e4642859b043e14b42988533020225b419f88c901d60e247d842798432031c0718c6b06460344128863a8447031c635832304320344128863b0432031c068807f010601242ef8c850b36087c2968533020209e2071c0c701c60864063807f0106012c02480050e8a02ec2cc821f0a5a14cc08081f3044609e64458ae10a49088e08085d9074223f44b688c912c6259c07583891f6238441e684591f55038e12885df07da038c23d8628818f012c0028223044202cc02480c70a5e14cc02885c70a6207cc2a3827906564dd419f432b844e380213cc049018e14cc297805103e6151c2988e3b067e031c2e3937484470124063852f0a660144298804b000a0cac0f982230a8e09e471d433f91a62e5a195c049018e14bc29980510a62012c00281f304460cac13cc279060e234c30e80b506450cae02480c70a6614bc02881f30a8e17642df85c70f7614b428b821900c2081402580051cb60074195833f016a1164379433f848e363c10b432b8a8e014400280b3113226c44dc88d112aa3804120802910f24542111c049018e14bc298853300a207cc0258005086602d4191895504460c1c05343238bc6177c3668a350e1e0c7e5b08624860f26c44e2860512a909e64b589550c3a2e5a06ec9c3113226d432986370f1a15d2063c0dd16c2012c02480050bbe031c12781f106c2207c1548278860b007467d40c7818e037418f8b610432012c02485e3000a177c8e382c10d9a18a43138d2705521b3c13f805317fe)))) (q (q (ReplayFast.packedGroup 6 0x20417c921e822b261446680ed132d03960d481ad118903860f980688103033c38480690e1e513402485330a62025407382810096020449889cb13d223544d58331021a1c7411985b28103012c0248533019e1c24034870f289a04bc04a80e7050214b4292852f0a62145c2df85c700fe0014497805101c2130c275817b28e222a404081411c16039446c88f511ce238c1f488d081cb03b44a089f9145e29544dc8a6906620434231809f09ca2fda070c25501ce0a04292948f0a22186422c80e103e202041b486fb169a248c33880ed1489033e04a80e70502012429685330a4a046c90f4095812a033c08d8069009601242ef811501ba04ec2cc80e482370d7c12941158df60124299852d019e025403485e30bbe1b7491081150205033e04a8069009601242cd870f0e12046c1b8836905aa0b3c067821f0a5a040c90f411b80921c24034859b012a01fc06085330a5e035ea2481f2818300142ef821f03e218e40f9836b0492095431482a908ea110ca24808b0a26051c3c5409580d2012404a811b02aa030438780d70a6214bc0d540c18092012c034809502360554088813b0a5e14c406081b903cf0d840f841b980d201240258095022204ec2978155023614c40d5c0c123d607c209dc0050bbe087c0ba813b05c105d622387770581055608d809500d2012c02480050bbe14cc16a80d71b920b045c0862702770cf461241118092177c2cc8110823701a404a8115009203ec07f811b01af01a403f804b0092166c387870901ae087a08dc00500fe01a416a85b1010e012407d811b0bb204ec0aa84970ba22e0426587f7235622d41d041558bc6177c36d8315237e371a09dc04900d20b5408d85e30bbe04ec36d831505da0d8c0f8413b954604e60a381f28237040408282d1235903ee2968d36812b025406e40df859207c206ec06916f60dea069d21705450256002804b063e01a403f80490bb21afc3878709289a035c10f85170a5a14c4299852f23fe04bc08082810182037407d80d303e604e4311809501be130c275845c81bf07ec2fa85ac812b0da414085d923fe22a422984590236144437d809501bd04e60348049063e012c03f870f0e12035c10f85310bb214bc07d81f30a6614b408080c105025134069812f01ba47fc28b80050bc6177c35f948f0c52130c24f822f0d9e157406f811b012b0cac04a8931120a057c4e740fb80920c7c025807f00d21c3c38480d7043e14b4a268533025e040400286190c3602ec07d8279042d03ee78485f51df503760f8806881830a0412a82570181035e00285df08be171c067836b06e218e406b824904aa2b94314808703e60aa423a84430066512403585130df6051c06e8e830efe0d02067c5c7010b513400285df03e20b54097815517fe144a034c07f009601242f185df0d7e01a41408485010a04e413e91ad05f20c6418d86e10dba1c24572813b0a6603ec10f80cf128224944a68935129e148c2b8864b056a06e40ba86011295033e22f86d30372033c19881a902820ad40d581e7145a21f44d041e7835208ec3948ac703ce180431a41e7923a057c50f41b98c32186c23f82508357247c0af8a2282831c6c38e8a8a827704bc5518d4c827301a4042828101ce12146a3804b009200142ef83610562048c1688195025e0db409c8155027605044ad85c311b2330471d85f51cf905060d4807f066206944b1895312f22324293871d021a05043be81ab06ba0c2c17e897b0da2257a0d5c23f046625dc30d8954834b106c177810d03ce23cc4708299052a1aea09dc2d1025e249409d893482ab0aa42978323043e02d40a4c483276104ee16888c51276106c02082ee82730da41b082ed06f5021614080490bbe16642cd831f05b618b4171833d107101a602485df00d20aa4042859b063e044616d80e58c5a0cf41764085809201a429782a900fe012c00285df043e0c8c22f847d1816120c3fb840701161894314870f1b1e485c37d82a71afe02140468095127a26444fa8a51149e294c4b381a906620c0c307884c812b178c2ec8671169a2ac409c8b21153609bc20b90f6811b24c44c2889b13ce27644ea809700cd021603f8005009201a4191852f043e11f404587f725de0f7c042898512ae226c1a989d4810b01fc0248069064614bc10f847d0bbe0014154840709061fdc977924507be132c04a804b181618a490b8d7f1b1e1bec0458085011a039454481e30cc1039677a91251ede2afc87b4095800a022c4cb896d115a0d4c522408d8ca22e7a042c07f12321e9422b406982aa01a41b58371011a1bec0d2821f009601242df852d0a6602146a6921e811b01a41b8836302aa01fc02580490bc6176422f85c10b8e05dc31c80d707a62ffc35e833f0d5204bc0ca815d0a162ac4046809501ca272c4e8889b007e2b12072c303123229344c6409592ae0c0c4a9408d95f603944ad895712c624944bc889313de0acc1988ce880d3055403f804b0092178c2ec85df027614cc5ff814906be0be41b482db07a6087c084845f0fea0654285817702ba039c558808d02220cfc034847b0c4a025436780e512b6255c4b1897912f6257c12d85270f9d039619f8292812b12042ec85e31562127c07c82c280d305dc024853317fe01fc02585e3000a177c160822f0c4e18a423a8069093e03e4072883d0372) (ReplayFast.packedGroup 6 0x32ea068c37106c6012403585310dee4d4415340c1809201ac29885d90bc601a429686790ce614cc02585df0c4e349c38786cf290a144409780a5858e0a9a046c0690bc6012403585310bb214b433c807f0b7e14cc02585df011a029404880c101a20db41f6862881a30304024804b00fe01ac03485310bb2178c29686790ce61bd404685df059e09548e181f88183012403585c7009601fc03485bf0a6217642f1852d0cf219cc37a808d014a024429783bf04c61eec29980050bbe088490b824b01de047c148827b26661c3c111812f0dc603ec0ee84c30a8605bc05380c12132429c7fb88cf2165030610780c1125206147f640c1a7be461459940a58092012c03f806b00d216fc29885d90bc614b433c86730dca023429785c70a660292053c2e51712080a052c2630bb21eec052836d059e5122052c3bf000a07cc05280bb248e0cfc05391090bee41f2053c1f3077e083c4a9898d132e1f8c1c48af0814b07cc1f680a7067e4d1a046c52f077e16fc2ec85c70f7614cc00280b500a207cc2a3808d02a2029c1078e02811b14bc29881f304c616fc2ec85c70f760206923833f062e392a035c07f009600142ef8081014a034c035808d080e030424380f70906022c1df80d115be083c1068a810cd610d44b540d19252265404b8896818301ac05280910092177c10f80e1063d023603580d3009211fc3aa406b8092177c07180d3014a0244040806900fe012c02485e30bb200142ef85c1018246ac3128d8f0e1e08bc35480dd08fa022c068887307be504c977851302fe051c035865f05da19e40468497107a083c3bf826d1d95034606e847d01a617048d580a50122012c06092170bbe189438782a71b1e01a402485e30bb22fd407881110a1e51fc09780d501a6037423e80a50122177c312870f0d52012c0608d8f00fe0204035800501160bb441f80d1041e24a404b899481a3229c06888968223034c2e0804900d246ac06e847d01e201fc00280a50122177c312870f0d52022c203804b0182485c1538d8f010248ec0ad854102fe01ac1b382ed107e218420d803b10d6043444740f187d6214c97740dd81a617048d580a50122012c06092170bbe189438782a70d52363c034807f010201242f185d9000a0efc0bb84890a16144c09d84c3137e04bc078815d01ab0e6c07c867881a70294040807f00920aa42cc821f0bb211d41d0847908f6014c002808b0886034c4a9898d112e26844c887e3007e180c5548e7881a7014c002808b15be034c02980050116258c44984570bee02fc1e68eb681a72b7c2ec83a101a628a41a988a281a71f8c1e583c9041a37ba052c08100fe01242ec8005014a0aa42cc821f08f611d404580530742110c22380d281a3184445c40a580920294068847f043e166c088831e81a30294040804b009200142ef80832356087c23e8481077e0b0409d833f1e9a17cc7b540a58102012c02485d9000a177c20380dd0d560b0408a80832356189410f832308be029406a80d10742142c08d813b02821b3c09c893d14960594508414180d201242f185d90bbe2b3c370413b824631ba09cd1ab00d201fc02585e30bbe2c4c370849f0326048c251866f14822bec09d8611027104ee4948995131a267c4d181a90b1a149c3f2411b8bb20e84034807f0bbe0014203804b0bc61b4436b849f0326128c08d86710272254c4c689a1134a1bc43f1413980fe2b7c10683671d9612bc76c8eb904da2d9208dc5d90742178c2ef899112ce290c527893d0faa292c5298adf118e1c7c5bc858d0fc615ac42383c70e850456002804b01ba02ec11682c1090e087c18f82db05d9037604080490bbe037410f831f01060386668833d16b1037603f85df000a03748d586250c521c3c90b8d8f01de0a9c04580cf130e13740bf806a81bb00142ec80f70906121c1df83a10116034e05380cf841a083c74740a792a62634053813d181903062ef8629090e0542042c3cb07922ad2040c04b009200142ef8081010a166410f817508f2189c124921703e102561729192810b020402585df254e177c312862d000a05d4069408180960124002859b0e1e1c2462c821f01020924311822f0dfe302c05282d5025e144a040c0490b36087c2ef80810c52120c243881f0545020602580490b36087c3a2806900fe1c2462c870f000a0aa430c847b08ea10fc221808b0fe2144c09782d5010234840fc81470dea05ec03580950efe2a0456f80850dae0c3c1fa8019018209b474340c1992a19c43f04085809601a403f80491626125c0424095930e26041a084dc810301fc002808b06d605fc1b5804b18b204bc03f804900d20bb409c8080810b025458880850ce224f204aca0d142a289414e8a10810b057c56e8b10810301ac1b582d5000a022c2f185d904f631bc33c8497107a291c41588f902ca2422034c07f0092176400285df00d2025407382810102033c06e859b0e12021410f837104aa095c06080870c520aa423a806b07420e8c8f1898513b6083c5c240dd819e0204034804b0092177c06e862d0b3204ea067c08100d2012c124808501ba044409d4085810201a402580490b361c3c384808481030254073828100d2012429685330a5e1494067870f01c2014412a8081045e03340bd408180fe02540738281009214b429981150096039407080330a4a)) (q (ReplayFast.packedGroup 6 0x71c6ba81c8838f0834107842e8293071c0a4923f099f00540078dea838f007491f91b300061e742bf81c7099d15fe20e912f270641d2082c0491c4a04122bccf470bea3c7a0e3d331038d096612c909689b337ec1138e30896317c473a44118be2396a190c5f121e50c4e82681c38be2439a082c1c3020a018c22593d30732488c69e41c3820a112c1df91970a0a13cc23e82f507e105268268e5921d2078c0e141058896123c1df847d07ba10c2031c44b00c60d7c1b584110206041426c8313064205241df837308fa078436f4149889613643048b5f080a15641df8149043d10461b5835f089618245af92850b8a0efc1cc814921a10e661df83990afd018e2bc844b0c120efc03190cb07324342031c57908964a142e293d309aa0efc1e2949b094618245af857f12d2434424180630fee18a41108411003a0e543f487ef0fd645248bc84b1019e07fa258c01d27ea4f7c24890748823168c2088e5d20a23d1476c8029001e12c22d1d095209a3d0427890ec882310449ef457fa5960efa2bcc44b0206041426c85c502fd070e1078d75038515d694987b08ae3003c63e456f819a2c3a2b6c54d05ce21b4173854d18661a2c438403f802a1ee43d887530fda1e7403792bf007e07120a1c2c5028515ae35c8b7f0a6204ca0f5c24903e1051629591ef0ef218840f581448acf01740d88453017606642b0454b8baa36ea272c535043d0dde1bb84e48387083c0e14541841e451c0e145238be23aba1bbc5ed06ed14660a388a500aa095405181f10a270d840d1442f885e3bba287c221232513c614b82e51b9d133e2678eb689cb3adc26ec5f51de5133e2fa8ef31c9e133a269c04924110b8613782e0899f3aac75b85d328c63a341138c9f1d91132e27e81b68913195c19382b90edd0c161828f67091241f41828f6721e2007411383f9812a430a182c30520f90eb61d683f8860b0c1488e90f10bb2175c2658031221245347778417185a133a265c5d90bae453477784cb099f1ee43d18b0d039e2ba2265d0f1003a1cd2263c41726122c32182c5d920fa131c777830528ca3d9a182c20d060a43c2263c05b17b1130e8b787b4896308346394489805241f2243c72d0e721ff4242c7ef24f911b6213839e88af167467344518a66274a215c51b235d011e16a804702b50fd61c0922485230b3c14843e98a5e14321e9c7c5047d0f362ea85d324790e8e2f48d070b8e51f21cdc451043d0dee1ed84eb07810d9e37b866486bb4ee4852435b9b22067a177c2ef27890c0618087a286170f7461f411f8a9e12b408f8fd70c2646da183c30b005a0c1a185c30b1e16008c6fb430b8052009c1854353805a00a4789434187b64eaa195c5330ab90c7e69c819f0b42465a18bc0191f3d0c5618a90c10aa642ba18ac54f0aa242e2187cd59221104d62ea850927864d7c9fe86a10fea1c4c09a430b803e3882183c027004237e2181c3dd18c50c062a787ac85df003c010873885c714cc65442e1841e1f2216dc4fd055d0b460f2801922a64d92161c5ed200d0ace668948e853f4f1439d829da6ae41420d2c1a511221e8a149c5f5213909e6a138cd484b317c481b4253850e300a03fc29500fd094620691b6849f4f0c2af83ba849725bc082423f84de069211ec50916d22a740a382178b420d6210ac5991aad082e241806c83f7091c125930e83731c846d541ab882e4f8a0d2c1e9001e071a0cac3370f85064628c856683030adc14f4177898e51aa0b4c01f16a1059623b816880c71704031415f8b0e263a0aac2bb1b5905061ed8d8482730f746b4411f895a237a08dc5a3172104561c1941e82230ce425840f18b4211b2071c47f085103861a28d2a81bb0d145d640d78a6e32e206ac01d0729034e29a82de818318fca05408d8432093c647408186fe002203fc29920a901ae350869d22d21674298821e80d3164ca48404b86920d0c09740498bb2178c024806900d616fc29685310a6614bc33c808d009601fc32f835b0e16187411782cf0f260cfc22c836d0a8e1cca03fc04b011a01a42f1804900d614c42ec852d0cf216fc29785c70f7614cc359944918d607cc2a3826303e60202020c033007a010463581f31125012e04680690bc6012403585310bb214b433986f50cf201fc2df852f0b8e1eec2998517000a177c0258981138a23444d882c5018226d4214843107fe0184069827b01ce20ec44c8471047a4ad2069c9b111a20b3c1b68955060e010406440c1809201ac297804b136214cc468852d137214c42ec85e300d219e42df85c70f760e24060870b059e0db44c1895481830124035852d009626e42b7852f13620e2429988d10a62271416280690c92039c2de8033008207cc4aa404b80d2178c024806b0a62176429685330cf214bc02582cf01ad012e035807f01822b4c119804a81a3082c59e404b81a201ac02484f109e614cc2df836d0a6217642f180690a5a19e4131867300fe14bc2e387bb0a2e192402585df0c4e1b443a680d3067e258c4bc8977058a11bc0c840d3855606040208cc1034a24ea068c06b009213c427982ab00fe14c42ec852f15a614cc2df836d0bc601a4296867904c6171c3dd80050c7633d412c84290a8e022c2f28691062e11842e1895a818301240358531011a14cc2e3804b000a030431d82590166382c26180d1032a) (q (ReplayFast.packedGroup 6 0x17ac60e92e1213a2834a3090aa882732d482242cd88fe189214dc47709c909d6024849516462c6c10c931a8337055c0028275071e066a13ac15702ce0fec0248283168a15449b8419b82ae059c1fd80490506179485185511435059e2f180050bbe1b64250415782ae05f4325816682fb012498541678336012485081671796158c0be419ba746055c2f1804902ce230c2cc85630c95055e0ab816780921594328415782ae059c325817d80920a0c2f1903b2142143c39f83551fe20aac85b829b13e1059e287815700920a0c50d85f707f6154c81d4157891601242a185630b2a165c2c88bcb179e055c81d85f72141055e024828302ae143c50b415787f6128c2bd85c102ce055c02482830bc600140be867f0d36048c67189cd03360b3438d8275127228340d483a90a36138c00e882108262042166c0490506289451e83a90bc909d6024864c8337284c53086c314bd05f61fd8049050605f40cd8a1314c21b0c346868314be27dc52e82cd01ad066e1d9878e82fb066c822416782ae0fec024828305d6424c5098b4b0aca158c2c885c10b7e2f2c50b909107520f9c50641578092178c2ec817d02ce09d42b285630b222ac42df947b02ad059e02481670aca192a326c3b30bc918ae2ec91ff074a14bc16f416782fa178c2ec8ab1006a12dc25e864b02af0fec02482830ac6165c2c8816702ae0bac13b450f85d60fea13bc281000a273c49c8a1706fa043c13b417d82fa192c13a43178bee179213ac3fb00920a0c2f185d905d6286c18a8ab1219a3e7c1408275216905f60be83fb00920a0c2f185d90aca158c2cb859115622f2ca3d8281076a0c5c7cf8b3f216909d613a89ce876b0a0402482830bca0a344e7431787f6012414182eb050200145098a17139e10d41da8c4d0a1e02ea0bec0490bc617640be83170aca2ac45e580191f0e17dc7ce43178bc6176418b8ab107f6012432643178c960c5a0bec0490bc617642b18653156200d425087af07c60e8423f848100a6014416a817d0a0207c41b182490e2a18aa329c0490ac619461fd864d85060c545a2464b87f601241418b4a8c6f178c2dc84ef0c6b0d6409843fb8092411c2f890c882c710641088c0f002a1e8c397875322be01c40b183fa8c671a6c63d86a08c2705740ab82cb2315184671c81e51ce9183e28481368883120c10f439d8c8a2f6c2aa849e873711041cd4311873a32ac68a83dd00a6175423d83108b4f11241ce84bf09ee3f2c1cf4449897e3e141d242f5873a0bd2202c459187e169c31443db8c12101c204843f02e10f660248e1c8623426c18888c307790e7625b83db163a0e7217ac2f521961014224821e85eb0bd42e983a5096e0f041ec9443043d059e0b381368c1b12fc7d24605893612fc2c992188bf3087c2988537104d17ae25b81708bcb0b9417590ac893712fc24d4499897a190424c45d188fa0f9a17ac2f509d610f484d42f59b560bd2202d0cb02e210122e7c20f0e5d052610781488b8b0f642e2839c8b9b0f641cf85c588ea36aa0e0c5030381170e1f1821e8b7b13cc10f44fb8c8e087c17884fb094116ce62e8501094635244994485900612122d7c81d00d516b60078a948b530f740fa45a789064b5c68792a68b4b28fc4bf45a38bea401a2bfc5f51cbd15662f88f028a4343e42fa9056891f43d42f8905688973f742f8900288633c7c1f8c5f11e85069e2ca81a687af50b47f14399873217c4a274399a81a41ca1b9c7150fad0bd627b8e4882e3155410f406382e2018c0e3c44b077e0bd49e9406380c6112c3048373080e101402d8555077e4f4c29784fd038e120c6a5437386e64f4a0ffc1ff254d0dce22583bf09ee13ac24a92ca83930bac84f4171889605c40e4931300b60efc9e9847d08620bd617a859b034d07fe68987150c520d8c93741e185ce031a0e4c44b06e605c62258609080a018c9e985910a4105260f4872e820b17b471d406380c6112c304848f077e4f4c1e284d5020a05240e4817103fe1dfc0f087b90fda45ec95f840d083a10146be8e9a83ff07fc25583c5041e07843dc87b10fda1e7495f8cff083a3b1a0ffc019078a0e543f49149041e07860248d9b0a5e18240ff82210c52120c0e3417182e2041432483830092182431f85e7060a018c2f88f928393123c22583cf073225a20b8c48f00921824082842f029208646cd844b077e4f4c297806316be07242068969080a156498a817b043e0c8c1ef820d158212ac73b8f5f017e05c455041c9891e10bc1068049020a123c6cd806326fa112c1df83c502920e4c3f4874f229e10ba0a4c44b077e01240828609091e366c9e9852f02920f7c0e3414988960efc0248383020a182431f85e72742123c10c8d9b27a614bc26a806316be0fc4965848312d210140bd86290c4a150c3c886cf239605248748ed51f5e08440f041499c2a07240a48219247e007c7448eff019e07860b883d70e4507267a28ae71cb9071e10f84310b221012082c44b077e4f4c2978609020a432c0f092a68293396c2f68e5e820b17ac22583bf0c1233d40a4840508fa0414953870d05e9052622583bf27a614bc30485591abd041622583bf08fa123c2184063820a018c2258609080e0efc202855927a614bc10f84830c4a18a402d83df0706012436a85e7044225a41ec84d5078a150c13181490002) (ReplayFast.packedGroup 6 0x363c02482830222025c0b0889f121234b41f685b11aca487a0d3c1570bc6128407e8137034e054464b41a7834e01241418a13142e178c2508a1b232e01d41d48a0d00ca055c07e81370596001449c8695144609d46c78d2d0f0619b444f8a1f04ef257c04b813d0c022ad213ac1a700ca01241418a13142e178c2508a1b232e01d41d48a0d0a7a177c31487110881069e03281570bc6128407e813705962f8c1538347192d055e02482831426019405b85e303be055c07581a7063e34e40ce8a17068a27c42d782950d5e26620d3c0490506077c50d806502ae4b3451385e30252049c50b86a113e21a340d3946f2271069e5a585512235055e2f1815702521282032c5df00ca066c0d3862c83bf01242cb8562834f177c0258c92833701249668131182e04ba0a8c5df1b1e485c3c1862480cb01940248283000a177c0a8848b02ae03b41be89390336286c2b1817b0b2a285c513810f0a3e18b41b3815f82be27c20cdc0490506284c00281571272066c4d7809f0bc6150c25081a703be27c408681fd96963c4a0efc0490bc612842ef8aa6834f284c4d7809f0092177c78d810d154e27c20cdc543000a01241418157127202dc2f185d90442363c1b389f1021a291c0cd89091fd63c6c90f80291562025400e90088337055c05b80490506178c2ec8a47169624247f08353243e0254558801d1ffd05ee0248e2682af178c6468d390941054603285df01fa4b3460c819c81fb03ac0248565016e0a0c00280ed143624e407d85530aa2405c0f08f5481f703ec2a78f65030a409a07dcf5b030a407a076c2e5016d03ae0248565016e0a0ca1282e51435034e2358295064a2c0a032c049000a177c032840b0ac2177c00281a7081501962ef80050816150c203804905061554069821f21f60b7c24a8481077e0144075817b1c2a019424b87410a8e03b436380fd01f607242d2895e81f702dc07d8ddf1ccd03f6024828304ea283207dc049079239fc4eb80c911fd03b64458e171c26436c708406582f6087c240805104320efc23f85e3093a1bb463a84b500ca198c33481f300a205ec10c87a901d212ba075c5df000a102c203855501a60b7c10f848100a2125410c83bf1a7a125c26083590dda04c4075949b06be0dac1b48d8f054a07bc0a8846b0a8e37da075c219077e03f425a85ab00cb086424083bf0afa014423f81f311ca151c19f806510523992069c5df000a102c2aa84070092171c0698c8909da07fa069c0490bc6176406984b9093a14c433c867306361be2069cc1d077e01242ef80050816155431b80d30bca171c05b85e3050203ac24e93b50a6e096c07682ab0dee1a6c1a382a5059201549998547125d03b661589f681d70a042ef80050816155431b80d3183a012424b84ed01d6149490f835f06d60dca075c2ab077e01242f280b70ec227dc1d589f281a730741df85df000a102c05b8049050628341be8a1301a60a041da89cf0752285c24b84ed142a0aac076876113e1034e2e380b700920a0c2f185d9097212741ce8a150a620aac33989f128e21d840758908816f012414185e3000a177c0ab819b03be088407d80b701a6101c314862d08fe1654966821f0ac2143c2dc8c890c6e127425c827681a702dc07d819b02ae012414185e3000a164c034856107b612742dc8c89097218dc1ac850f04ed02de0ab845301f6178c0cd804903be08840fe8561093a055c2ef94630506001420380b70a1e034c2408a0d1426285c10f83a9191212e41da41fd800a434a07dc1df0442066c0ab8049000a177c2c8856106ca0ffc07d80bb023618b207dc15703360d941ff81df009216442b081fd092e08842f185d90bbe18a4316847f08a2274c1ce871506be0d841fd827d04f619cc3ed80fa87f70fec0ef43658bc6066c02485910ac2125c2ec803503be055c00285df080e0aa41b2821f0b7213ac54b841303e651241b482cf07f7040c90f83fa88270db427084d887f714947c382271df90d9600285df087e101a0fec0050a620f6c2c88531043e08842ef83ff0e79077e0cd815700920a0c00285df0a1e07f42c883fb080e077c298836483bf143c0248283033607f400281570bbe0fec20385911446077c1b2c49508c5077e1fd819b03fa00140ab85df080e0d941df80490b221584141850f135e13b42778d130556289c4f88685208a42ac0ef803123250fee02482830a1e066c0fe85910ac2125c50a85e30bb200d40ab8069055210fc5088a0d043e0e2427590370bee42420fec0490336055c2f1841303fa164c21f85610b76087a0fec0490506143c0cd841303fa055c00285df080e0fec23e89cd084a118e10c898b041e083476543fb8a1e01241418a13000a055c2ef8407142e139451385870e32066c20981fd07f6178c2ec8a0d0a360ea42318d712072320c3dc87ed22f615ec8ff849d142a42446f090a3071a129c49c919306720274016867c8af71034251853725c64ab48519091084205c2272c19b082607f402482830a1e285c4d781570bc600142ef85950c4615842038a13093a034c29b8a0d092a0ea456f84e38432262a209c0490506143c50b89af0336055c2f180050bbe288c20985950c46186c2b08407232e284c50f849d01a628341d485ff2149104e02482830a1e285c0cd81570bc61a6c13284130b2610fc2b0821f093a))))) (q (q (q (ReplayFast.packedGroup 6 0x147c2c4846901de3f747878d2f044e029c27880d281df026405b838b00920ebc788901528523f7a069c5770d89033e033835900920a0c06780ed01a3001407d837c819f0264032806706b2032c01e80d1043e034c07786f706ce177c00280490ac2102414180ed135e03dc2128725043204fc067898a81ef00141be867f0bc6176407b869b144618643898a1f054a08e416382c901f2257c506841b0536054c50a8679095103e623785ff06e903de09185370d5a28546a684a881df178c2ec8d9d0d3e048c16986ad23fe51246a682810f4e10da069c0490ac2032c0338359013202dc14182ab01a603b450d89f1142e137c2a482970aa240d2069c46b064a23aa065d3d300790266033806501fa00f40328599013210f42de409980ce01942cc80ef06da0aa401e809908f611e406885470a0204ec069409980ca166403380cb025e068c1b180990336177c31d862681df01942cc8067019604bc0d1836303cd032e03282a9007a019c06585c708f611e421e80d100a2140407782c903de0d8ca2640ef80a2151c94780d3867e1cca065c0650b320aa404c80670336012414185e30bb2177c10f84f50a5a14c431380cb06e20b1c16481030cf24ccc02785b481970a9c1b1863a813300f40338065242e10fc025844f0346087c098812f09ea0a9a01ec06700ca032c04c85c1250e00f40698130807b01940be8067013211dc23d8051019607dc2a3803d00920a0c7218b4b1c6d034e90b804b025e1b34153869702c900f603280cb0132110c23b847b02fa019c05b804905060d9c01e8295062e27c204cc0cb00ca188c90b817d00ce176404c80eb01a6472c15485991b4203dc07c8367289207cc6358547007a1184208946d1bfd034e04c80eb00920194065862300ce02dc14185e301de1684098836701a61a840768401106103be04c80eb00ca032c3118067016e117407c835907822f8c15582d301a60c345de40cb80ce0194065809901d603bc07b80fd842e04c207bc5990b7a117204cc0650092178c04c88c31c921172077c0490506019403380cb01de03dc05b829501da00141be89f1055603e42cc85a101f7285c087893881f3178c22e81c112b21a6a07bc06502fa012414180ed135e286c1138f130aa63c6a077c0cb00ca05f403380490506178c002827f259a066c70592e1093e03ac07780ed127226bc50d80fb044e07f2077c5e300ca05f4065827f1c164b8424f80eb0c3200140a080b700920a0c14a80ef182e03b44f840ef8bc6127c033819b00ca167c96680b700920a0c2ec83c101a60b4c1f081f315b60da416381030cf2487c2628402819701940be8067016e01242f185c10b8e11ec23b80ef01ee066c5f480f912ba00f406588c301a603aa01ec05100920a0c00280ed0cce0df4506803d113d03e6033806508f611dc028847902fa02dc024828303e6151c19f86671c7638040f08e7e81ef019423c85df0c4d03be03284790bbe4b3431340e1960e03aa033c065016e012414185e30bb20b9407b80e102fa03bc50d847b08ee11d450683a1142203f4523890900ce04fc6c7921f01f2127c5d38a1480cf012414180b705ca0384032817d143603dc077847b08f2287c23b85d908ea0e8450880fd000a24e42c18a47121215a444f82450e3e06bc22f85e300ce262c18e921f02fe03e4030849f142a204ca4984a5292903f603280f701c203bc23c85df259a4a1c31340e181ee01942f180e10b7210fc10f40e181ee02dc17280490506178c2ec856101a2286c10f85170a6614e429e853f142e285450691ff144612340708a471212529420f86790c9e3d8489b90eb20ee0e34a1440e181ee02dc172804905064b340cf80e1144e04240af40f780ca113c0248283016e0b940328593143602642cf85990bc603ac07b8b4b0aa23d542788dcf16e6446a07bc065013203ac0028049050602dc17285a11272164c50d859901f604dc1438dcf1eb6153ca4a40ef843e1174299853d0781034602480050bbe17042b093268133178c6dd4065816e0b940328049050600142ef8a1301ee101c20580d1135e03bc09e80fd08460264271413d81ee00142ef840b01a2165431640fd8092178c2b085b9043d02661029197000a177c2038423090211f404c857c81df114421184810432227c4c580998132033a068c5df000a03dc205840700920a0c50980651b1e37744c580ef0c4a034423f845081df001402482831b9624e42f185950696158407785b9113e125404b80ce81a301241418a17000a177c07b840b1b9624e40d48d8f1bba262c05b85e3144e054438c833913e21a8409b81170d1a196c7f48887040e0a2406840f780920a0c50980650bc600140ab893901ee158c0bd83d50b2a285c51380fd02a227c43508137022e1a344cc40fd81ee01242b18595192d03de00280490506055c49c8a1300ca069c29980fd0b36087c0ac89af013e14cc10f85d90bbe18a45c0847f0906257c07b813d07420efc5068c0d1c0105662cd80051272284c02492170c36344c1a58a1f0d2603bc37f8a2304ee227a07ec065034e14cc02482831436284c0028157127216342f185df144e325c19c921702a218944f880d7110a1e6413a80fd02b2127c07c81611211035e0248283143602dc2f18705234e1b0433f82970d0a2894a128a2301ae127a13ac109242e) (ReplayFast.packedGroup 6 0x1e406e8ba906fa0a8404c86230c36284c50f846506ea18040f5895e81330b140d68ba902121c7428e803b0e261c4433f803d0122012414189af0fa2087c04c8a130d5616140fc82f90196283460e85350ac2159c50a8a1b01d612342738225167a2092065c585075204b441184e8813306b45d481090e3a00ec33f803d00920a0c2298619015605f450f889f143611cc07c8191141a14d450a407980920a0c01d8075144e1a545118c17142e147401e8b150e261c442f1800500f20a9409880990fa202cc10f85b10b7214e429e814f0296033c17f895e813300ec33f803d00920a0c00286230c36284c05a8a1f0b6211944af8ab70c020dba03cc00500920a0c49c803b00ea289c34a8a230e3a305c50b867f007a024405b82b105960b1c164837d01a2273c4af8079066a26bc311861b1426287c23288b080f316240d481970f2a1cdc3bc87d904d218c203ac03b0cfe00f404880b700920a0c2f180050dfa1c6402089af045a0194511869b185e24e40d4858f0672469c440888510f647bc3cc811102120a9415882cb058e1f641be89cf04d62b22032c03d00920a0c02089af045a00ec33f8091000a048c34b82a5142e04242c38065033224e419c941080cb1bf401e80490bc600142ef8065094212742b185370736101c166817080cb00f458a80490506158450d81b10579010637e803b0cfe00f40248283000a177c11083370fa218b4313845308b605f410f8a1b0b02469c44091ef008214c409182d303da17e429f85370d5a285c4af805506fa28546a68a6b091a1842020c049050600f4229817d1436116c10f8459007619fc2f185d9000a288c34d82a90a661eec2768a0d06fa524c03a83c90c4100ee01e80b700920a0c2ef803b105a289c02089af1b221f443168337043e02ac28b889f035e08dc03289f1185e50f450b82b102460b1c51182650196273a032c049050600ec4168a270bbe0104316803d08a605f450d8581135e02ac44f8237035e36443e8821f0a2e0cdc3138719016e019414b82890396469c4af8881110e07b412b91ef167a288c353826b03e20b3c4e7406580920a0c01d882d144e177c020862d007a114c0be8a1b0b0226bc055889f046e1f446c88091032a03ac34285f91445010601d803d016e012414185e30692010408482ab034227c42ce8597052a285c58a84a109bd01060248283007600f40588a130152227c2338091000a0104196943d29460df4091895f1446090428a404180920a0c01d803d0162284c054882d144e024400289f100ca225403c821f17a228340208a170cb6220c096404180920a0c01d882d144e0ccc002812900820df203cc049050600ec4168a27066600f40588a130152227c23381af0b16177c312871901220014241847f141a101c50881df143615a43f2842b0a52285c09488dc80cb0124141803b105a289c01e85e3000a16742cb8199142e2c5425093130d1a20c426f403b816e012414185e3000a24e401d8a2700ca188c689834b0b7e166c2ca8d31142e02645f184a1262627c426f8117052e20c2032c049050600ec5138005127200f405b89af017602cc3a2845308b6186413f817d255e1c5450f8517143627c41b083630472160c023810d0e0614cc46e404780920a0c4f889af066a00f404880b7000a065c3ca87970ef21efc11482890396257c2d881ef15d60df201dc00500920a0c49c803d0122177c37e858f0672011c03289f10556042408887970f321efc4428705007626bc05d87450c4e114c22d817d043e286c3608a2516c2262c119822900f2285c098853f04c901e601e845b043e0124141845302fa286c22c84ef160d00ee0028049050624e401e8091008e01944f882ab021204443ca87790f320ce438c81a906862f8c11582a7289a04ac1b48123058e257c1be8a23139e14ac0a18155190200ec4c5890900f2227a032c00500920a0c49c83390b1e1bf401e8091016e177c14c868d0d0a044450b8a230f3214c4091888500ca0b040ba80ad043e164498980d6808f0014024828312720ce42c7803d012202dc8d388850f32044408482ab13e20434089870311ba14cc03282c10442011c8c9895f037606f469f40cf8a72052c5ce40cb8e3a09bc1338c648133340415540698556178c5d483450d36048c152406784f619e2032c00501761d142cc821e8083042405b80490506145c27984f509de14b4298852f0ac218ac5118a0d14361a14020806700ca43e42a890ec80cf445c2a8910480cb0adc1e583c9061101060c090550796418a01ec06700920a0c00280ed06fa02640658d391272033c4f8810d00ca0aa45068599007a178c21f821f0a6201a44d792170c465124020869d08c23882034c049050603b406580650b3200f421f821f0a5a285429885d905523684002838f00ce0df404c8d391272033c4f8810d141a02dc06985110ea2059c14b80691fba0e2450840d39446178c33f869d0c32287c11c80f8819f019c0248283000a03b41be806501960aa45068529013234e449c8599007a305c1b382ab0d2e289c4d7867f14460cdc2c782c5087e469c10f88810a5a47bc50a86a7057e192458286e9139d032e01e8065089e026401e806700ca02dc02482830bc61764002835901ca032c067848b02ce12742a1806905360e84076837d142e24e450880d1141a)) (q (ReplayFast.packedGroup 6 0x644051801d03da03749de84f1225235648934207801e006470d41eb8be239f20e2c19101cb17d480840cb81ca0022051c0cb01463d720d7c2270f7206ba065c0a30052089c04a93dc814706440d08bc71672028c9e481c5004600b4065820927f237ec7868f391bb21424a3e40cb838a008c10493f91bf63cc479c85e90195071639a87a30f72083c9ab81c503ca3cd2051d3c922ba10549ff8803178212ac5e98023014607aa09cccab027236da0d0c0290e6a1ee40d08029044e17c41fc4205834244720fed34109460e942068bc083e70b948c641979de23b240cb8dee8273128c12840cb8272032a0f7c419178107b62f890de82d305a43a48dda835b06b400140a38a9e17c47b38e011e2e028c6e141eb8a9e0fdc78241578e72055a0f3c26d01f5077e14a9418839717dc9e641bd852e3b420dcc5f1212d06be2f893df218506462fb8190835b4544131874a8323018c0c841a9803a005476b41a79f463c0c2788fd28343089c9ef419180ea0642063c2e5018d06460c8819f802a066e2f88ede832f09bc09e41959dbe30448524191a78217c49fc910882fb17d4226417b805a3ff20bcc2951ff905d62f890d481470f140514171897a36da0b3c5cd05e505965ec80de82c3190c25f849d233a13e427682f100d211b20afc20d1b4d056632380d0810f05e40434157900651520aac2dd0775054e00f931682a30a640138cce828b20041fe414384024a7c417414186fe048e2f48122827f191425f919d093a13e42b1413d80462c5a09dc20d0b5904c68bc91b0825b14242db813510ee0a849034005800a501a040c005010104560028114825700148e64129800a5192091c0051791046e002914c822f00143cd4113800a1972088c0052379043e0028bfc80130014004410d800a179a07fc0fb01fb074c0ec8c5a81f7007407cd15503a2333a07bc4cb07b103be137915481cb02ec07240ed897e037c15785cd163a426a075c37f09fe181491d40e59f6630d42ce851881c351ec71390cc81bf0abc1ee88fb077d0376002919e815b02b405740d789fe02aa069c4d51869034627f8db50e7d033e1738aee809300142f4837f028e002426483a5180a040c18c804881970f741e081b90a061eea05ec3dd014502ee45280bb1ac9028e4528d65014602ee12a80de814700148de8c351f66141428c4073800a2a740a38009186a0d140278d7b054e028c07f837100e64dea05bc4bf1aa502be24c885306f636948cb40ad89ee13ac2f484bd0b8a087a055c6411b6a2b0a054c6451b7d02662848b69047a02bc54e4079843e2fa461e4075800a3892034c3e50b85019638488770a6e18ca024c07b02fd011e1369158808309b47cb403d841a005493d403b841a4a42002c0ed007a012414185e3000a00ec03280410e221c4c03487d1043e011c50f861901762ea427a88190559011e02482830076178c03280410e2200f403487d1043e367450a851713e226bc197867f012202dc00285df0c5e08e4314845302fa286c24f80eb052a072c4af8075113e02ac12a89390b06065c023879502460b3c8f78a23057e273a03ac049050601944f880b7007a01a42ef862f0c52114c2f1803b00821c443e8821f1b3a05f424f80eb052a286c38f8a150e2619fc00280bd035e11cc9c4819109ea285a034c03b00821c4c3888049050601944f8803d016e178c00285df0c46186c1158a1f0e3e01a4156812303f20be403a881900f202a410f889f035e02640f8895f056a1ca414780ad0c06283423e840703be128407540ad80920a0c01e80410c36287c03a80a9113e024497a88470eca19dc030820d09c502660248283007a01d4054889f0076010438885e300ca1c4c03482ad1032087c03c86231426285c2c2861b143e11940488809100a04b44a1407580920a0c0208623142601a450b858500761c442f180650e260ab44f8803d0122001449c8331022e065c3cb8809025a283429d8c0b043d01a602482830082188c509861b143e119438f803b0e2201944f8867f007a0244002869314460ae40348939016a06a42c68323141a1bac293885510be201c3a1843907e615142b18a1a80d30124141803b0082188c388803d000a177c5d4811b27fa158496180e114350106024828300ca27c401d867f007a178c00285df144e1a8434e871900820ccc09189af045608b40fc82f900d202a422b80b1113e0df45098625235207b44af8707056e221c1208b3c80d301241418a27008226bc03285e300761a74350853113e20ccc33f803d012202dc00285df12720b040ba858f015a087c8d38a1309f22214961879901d60a5468d4065807619fc01e8091016e0124141800500ea0d441ab8065144601a460b8c2f144e24e4020858f135e469c1168881110a47bc3cc811102120a9441982cb058e257c1be89cf028a09c4564406580760124141869500ca289a034c0750076012414185e30d461a6c03486230c3226bc11c8a1e80d300ec2f186a30d361c4c03a803d00920a0c002809900d20a9405d82c90c36257c1218a1e813301241418a130076178c351869b0e22285c28e80750cfe00f4048800502120a840658a0d013201e40988c0b0a7a087a04cc231135e08d40f8895e80f300f402482830c3602a450f8245113d01d601d867f00920a0c0028075144e305c34a8a171446) (q (ReplayFast.packedGroup 6 0x3f440b9873f09fe51ec2a194331f61065e1368ddf02b244220cac5f1000a06540168f7f04da377c8144195800a17c4172937304da4fa47bf4177823610ba0b9c11b1d39058608d8ed6800b17dc00240ff9dd6043c87340058be203fc03e8045217642940958ec9214a0e140168173044200143038c3f162a11643148b1d09ee110207fc5f701fe4f040ac81a681ff01f402290bb21463fcc9fe93fa817b046c779407d8bee17c407f804502c203fc022807d021e0dfc0da819706ee17a4269407d808a01f407f8095005a0dfc08d810b02ee02f40da8eaa817b012405e8195221505de0508e9c81ff03fc02285f70be2066a07fc5f1036a011407f8ed70256264a07fc5f700fa046403e8045036a073c07f812b1d563a740bb8def0b5a083c777417781320dda07fc0ff04de098c0e78edf201a3eec8858059001218fc2eb8177035e39940118094835f051c6ad855d020607741e285d109460a120d4c26d09560de20c3c11b1d9101f603e81870be201142fb816186fe046c00780151dbe0c2c6f7407d830e17c40b08191008a06a42458069005a1cb43fe87350f7204240878ec9041a05cc100822105ba181c58a845900fa0aca0d4c1a92161061e02281af003a00542fb8186835f17c402281b500d204ac76441a9835217bc0d741a9841a490a0cdc01d035204ac86a41618bee01140b080150032003c0e2819b02563a9c74a80bd1bd1066e0e28161002a0114087819a838b058400a801d008a061e0c3909082c301140b093c127fa069e2f88ff482c3069c0b041b98be208ca0d3c5f1008a043c0da84dc82c306e40b08045032212ac0d393bd038a4f040e6812b1d4d07362db8b69078a10cc1ca87e90ffa2f920e2c417041a07320d3c04502fa04ac0da837682c306e40b08045034e4fb40e281e3278204ac26393fd1d4d071602293c1025607140f284c71d4e02646f441c59c9602647fa41a782c2071420b854f041a51545e081a710050716022817d02560dda0b0c045032207140b08ff08133026408841e78032459a0efc01d00323eb20e9ccd107e9073e13680fd03cd07365a392ad034e1fba0dac0a101971cd43d180ca835f3b1409590a0835b105c0d641a7a3121cec0e6409585ca1cd404a87cb285506265d0826f01f9061e0958ec082eb084c20e81ac82c34ff48504125a006340c7d8410b83b2074c59240cb82e6073c58640a183ae074c2ba8ae880fb181c3848b6b077501a62fb90a4808b01a405086470322032c59c8045178e01f41f88bc317bd01f600780230c8e121c2fa807d17ba13f4032c065093901f667784fd1ee1011659c800f03c6008c019810b0e6a1e8c2ac93650046003c39a87a303c64aa439587471e6e01f47868f3509fa0114a3d8f308217191c39f84ff0aae127431a810b195a0d8465240cb80d22b5403480a1014e2ce203ec5f51e7101a62fb80cb001e01a4050812502c2061c25f807d05e6109c0d34161803a003c208412580d2081c065c1f30bee02841c293c1000a132c11840698bee01a2063c6070e1206246934069814206bc11a80c7036a005400e80290c8e032c2fa8175097e467424e85430aae135403480ed073e10340b08185052a0494931877082c3404c0b08ea882eb029c0ba40cb8c8e0e141148147097613ec06585c107c618d428084f121b106d60f981ae818f06bc0508647036a17d42fb8019003a077c0638f7903163e0a0efc5f11f62024c7dd41b5835e02842fb86470bea06d411c818b0be2077a0c5c2db0315077e014873122d6191c1c2900d03be2efc38484d309aa33e488542398be2443481681df09aa36e20dac5f5036a00a411c82d102b23f0211cc159221907ce01481f2846b02842fb81912776029e0888647014d028e6dc84eb014506d61c284d30a0231740da8876835f17dc0d7801d014208d411c8167037108e600c93ec82cf12fc0b34235835e006400a801d01424fbc0ba85f11dbe05840be40a7953e2c7432380a7153d06be0148735035d062e1aa84fd1bb2062c24e42298c8e08a2119c5f5205908a639f84ff028e08642ab8358843313fc54e40a7836e028e27b8078814302847ae80a10146029c0078ad4814f028c0508191003a0fc45e683031671028605380a3001e12c40c880a30032029c10c801d01420dfc11384f105ca080c3db916b0be245b49c284d32265028600090dd23aa3ebc27882e5193e43b46e7820320020a1c3d9823d1f661d5c69a80a0843317dc05380a3001e0864258801903223e849e683dd022249141df805f044b0abc22a8b4f043d086600e9094814f17dc05342178c0e0dfc269814128fa382c1d141a7801e0054890416f801e07aa096c5f11c95029e10b80a3001e00640c88225070208a406e80a709a604b40b783030be2089c64f8e2882df0e0426987090c0e06bc8af8c4517ca1034219862d27420e8c17b839f0b920eea053c54f0462089c17280a70be246440b78219034d08c62f885f5218d08a6112854f0c0e007411486430e1206e411382e524ae45cc2f88c9f050e10cc8018b630c5908a6114801d09e20c82112c60700320074112823102824f042f8830f221508c69e084f1089908a600e8292844b153c7d59091044e0b94053919102de08668a49320842f028c007801d03224eec0f680dd042e28ac1ee824f05ee349c9ac92d6842f) (ReplayFast.packedGroup 6 0xb9426b80a905322cea054c6411c8241548408021002249543b487390ffa128c3f783cf20de49f484340a7a8aa1ffc401878522d6507204dc41722b6515203ec09b02d901ce966819d068a1a82020c06300e60104053407380e6071c03e80d7008201cc054912d216e02b489480cf023a39c203ec073038e01cc0ae86bf0082038403e9245281205fc2ea85ed01be447c0678e6a82ff0dec1758db9217a13542a185ed20320a643c0415d8cfe01cc02080d721720a0c172807d015a0c7c80f912b06f6061435a91230d4a2f1206bc15100e7010403180730152035c85b41598a86050a06bc063281101ce020806300e6029e0548f5900c601047ab4073814e018c02083a702fe0564174815d09fe0f0406b80a9078a01cc837912900522e62039c0a90316065c836916d0f961fb44488d631c6e01cc7c64197805249348b8418ba1c2412c01481bc82bb3f8401487350f9645c48b6825f1a82406c1368cef1ef50566053817f0082018c0ac818b20e209bc01480a91a1a44b20acc06302b205720c5c063203e035c895417f80c6010400e800f03be3ffc72b809900e5029e05381e1000a018c02085f12245029e053804101520ba4013818b0e6a05fc94e418b80c6007487185ed21bd029e02080a7015205fc01387350f96018ca0c8d1109aa06dc6dc83d90c8244aa0bfc063053241ba053c063003a003c87280a71cad0436322810c82e309b47c6415d800a3f820adc00f0afd04160bf836902b5024e1378f948083024c0a88041014e024a057c0151d6102ae0828e408083024c02080051a39024e05480af0156024c0ae804100e6007400c8efe815702bc1f9807d015602ba0aec041015e0574049817100e6062c00e936c8317089c00082e516760a1c8c5818324ea1d6a039c4ff070201ca0b8c09309fe0e044578073843230d467794a300e5057605783f300fa010468e8171003a05720b8c01d09e2003c72f415d801e3912057c15d023a02bc020801d0af105760578041031605741f9816f06f605c20c5c00f003237d20b8c5a7084e4b7c10f84f7093505be00e800f1bf9057600780151bc50496161900281f717d43b940eda11e17b484140af808202bc07d8019001e04942fa80ec824b00742d140ed9f0603b471640fb801e034408e8e2d001e17b471440d1803a3f72057c041015e034408e85f502dd034602080af01a2003c08e8e510bda392a068c041015e003c068811d01f63a0208ec3dd06f62ffa07dc5ed1cfd03460208019001e02bc068829901d5034672080ed1f2d02be02080af003a42742f69096815f034405740eb85ce47cc3e587870aa650e2057c2ab00fe0a0c18f81c9015d034600e8040815f06145d7407d89fe0474075404180fa0014020407d808201f406884fd01ae03ec0578f3b1e1a465c5e9855310c902be01484fd015e19042f89097090e430a07dc0fb00fa034402084fd19de035c2f88f171e060a54592818b25d103ee068807d09fa02bc67780d70c8201042f88029024a121c07d826d1f9d03460688bdd0081034602085f100fa190402080ad005217d489e848721e501f603e804102ba191406881a70be240bc81482e12055057603e804107e606e427f92ff247604741e2843302e203ae27f809306f618d407586130a2605720b8c5f50be244f487984151ba901f60b8864509fa0e04265810d00fa0a1ca0b407d808204240cb8bbb0be201f20cbc04103b600b42f8924f1ed905c6020817117be32cc9e585f10f962efc8a041718bea01020b3cf2f004e3faa0a8c3d9248a06dc0ca82f281ef154c50582e90ffe45ac4348b66815713fc97f92cf0b7e14f431a40658c8a0192020c0ab01ee2f7c055816702a2065c02080ad206d010632385ed20aa05c42f48e41156201040d241978156059c0a893e50bda422c82a826f034a390404983dd1fd2009c8aa81dd077e065c1bd8da5069d054681f9081209e0544056907e82cf2f7c0b380ab035e191c6dc41af89fe06bc01388da835f191c24381ae82cf02ac32381591fca009c243907c82a309bc0a881591fc902ae05480ab039a423c82280d702ce48ea055c0ab11b6071405581cf0bda423c82a8f2d208a009c9e5884f015a422c373826f0caa17f48aa41cf838a02ac20a85ed24a23cb20e6c5ed0155071605581af8bda421a067c01f019d05a600b816883370dac0fd418b8c8a062a0cbc2f50621065625b909a82e317a40b8417d8bee05f20c8c01d099d062623b821482ef092414840f188f603c20b9c5bf0445051600b874a81ff154c8b340ab828a13fc07f9083247602ac0b3c43305ca154c5058d9722ce1ffc3c2916b02da45b404d8f2a828b03fc1728fe51e4e2abc84140ff81fe0a0c27f80a925fe48ec0558433218e4324a40855305d605143408689188d03fe79a807d9fea43241758aae808b11146d540058be2059c00c8015003a001403e804501fe0e140b081731f7205dc08d8d59270d03fe00a801d01fd059e2fb81670be2064487e807d2232191c6df80e482cf17dc0ca85f1000a01f402282e503120254011802d02ce065c32384bb09f6066c27f85cb19de0ef41ef8e7a83370e1408d8e652216051c2608d3c832f440c73a80992819059e810900d2056059c095819320063aac2a19432832b06542f8800500fa011417281891f920e1432381971f76)))) (q (q (ReplayFast.packedGroup 6 0x50488541b7819217c42fb81b32212440c87e820f0a9a429417382e122c2442c20688168193018c06485f12232035c85d40c9808217c40de820f019244fc88e8023036d06f602081bc83830efc22c805e837b16b473f82791cd506e61ee9245044a0efa0dbc00f286905a6922816925c24c620dac063166906ce2fb910e80d317c403441af80c64462021c00f1565002e0058042815f007405741ad87e601020cbc017035901ce69c807282270e1426986070ab60f3c0ca81131525065638483cc82d70b940b5925b04bd050e1758142831b0bac2a881428317016c04041878ba6176c55840eb8f0a45ac0754183897e33f48ce417f8a7a0fba075d17905d2154410e80eb04c1010e00f804281d703ac0b64175801e084c559416997d235da0aed3a9079902fe1379150808702fc021415b80c601020abc01502e905460078025184e05261d9933e826300740078e56824b1e8c586412189b62df208ec0cd009d03ce25680f2822f00340fe40fb8a0224ca07bc13125a503ae1438dc481cb0b942a7917280ef17a43208ab0807f01dc01f80d7000a039400780230be250d48a140e587e601040f540778bea00fe0728077210200fc06b80f701d63cb207bc0e500ee00fc06b8b1509aa03dc84580dd211e153417392950366203c090908681ef420417283d281d7003c0a981a50a9a09bc84780dd211501de03b80d70bda15b484140778bda00fc06b860700ee2dc49e24077822e41fa01fc03f000a035c2fa80eb003a01dc0119435000a03ea03bc3f300823a0403b8df3025607cc70340eb807e17d400280d707e601040ad8e5f21f2008ca1a403f81ca03ac6658377041a105c01f935481d7039400780d702564f1c5ef40e587e6010405540e1882e05a2069c0d30b6d035e06b8035001e0b9407093f9286d03860079075029241ca06bc3f3008200d42588e3881ab00540da40d39bae2da204dc01702ad01f6106820080ef153420b80a324b206ca020c041277e026c18580d300fa026c1ee804107020abc1df84d50012017c03b84a30922203c8a485f1040a2f32069c09b07ba30fc03e809b07ba01041c082af077e1354004805f00ee128c248880f019f45249ab906a80ef0f741cf807705c62fa204dc09b00824efa05ec28701a502a61438fb28137026c054801d05ca0254056c1d903ae2cea054c09b008207b204dc04100fa412c08c82e51fc2026c04c944081373e340b88a9080fb00d49f0804180fa0c0c020407d80820f7492283c1006a07041cc4041808201f461f83c501360964095854f0702028c2918186813701f404d409d802e487203ec07d00822c5426a809d0256046458a84d50152218c40787fd0a9e515440a87cd003a001491f8b1b03b20982054cb1509aa218c40787fd0a9e515475293fd06ed0276431880f2292024414e8005231e218c40a87cd101e219c2a7848f0392490436591d722e20a3c14a858b282101f60208035062604ac04e807d025600d4a1d409d806a3ad403ec417041a30b49b04079806a413401a81c2808300d4020807900fa0c5404d801d18c64f141e287391b8641040148bba813700d481e803527b901f603c8041013601f404e82e918c64f141e287cd04c2153c3c4816d03060a1c3078119003a370c39c81d91fcd027608c801d278a1ce404e80290be23db204ecfeb16d2026421991651f3101f60208079013602745ef801d05d204642a783a718c64f141e287890f9a1ce4783816d00fa098204ec04101f603b204dc01d013a02a42a982e9015a2da42db850908660f148a283fd01361fe43ff87e70f0a45ac43480d502d648dc8b6926d0d9102b6174801d006a02b479293e91e2902b600e8035155e0f5a054c01d006a3d940f9907a813b00d41cc407f98c6005c1e2809a80fb0a1c0c1801d031a02746de91a51baa135434784a7094a103c09b8d450fbd01e601a80410aca524c12c807900fa10c49e287890f9a123c1749237287245b4136844b16d2026428484331f6a18f407b407d8af201e49e287890f9a01f429082e9246e05b4130826d03060a1c7d991f880fb0c7c155812500fe06145d94079806a43bc7a09095209a00a42fa90ed00f240045b480990866079c7d74079852a03aa020c0411bb24f0c03c4041808202a42a7801d000a2f7c9e287890e761ce49f382e500fa080a054c0051995010601a800520f2476401ac03509fe2c54020403580824f6c01a40a78aa60bac99240a3802e026a049c26d012500d601a93e7196600d42fa93e6806b02a40dc80a3014e010458a84f708b2491401a85d3269e344c20240a78152028c0538040806b010458a84f708b249140ca8035074a176c0ff40a9814602a4155828309ae010461f948101ae0b940318299237650fc61487c710ce0b942f686811ada420a054c0a3015202b402081b9014f018c2fa838101f617c407282e90aa643cc05380bc815302b402084d705ca018c05490552102423c83790870aa6105405393e3019d02a6172806323761f2c8af85ed23fa420c834907d082a503a051c0a3000a135c02081510152035e845908105ca086c1e980cf9d7a45dc72040a980c6181c22c82990bda413c83f906905ca082492b91bb04421f2c3168c510e1e38ec10d88a91ddd028e002804102a2191c05184590c0e30fc58a84f709d6087c24186290442) (q (ReplayFast.packedGroup 6 0x2260448c7f028e487a039c0b70706020c10083810bba232c05482030006382c0c2807303a6030a039c5e100e60e141c085dd07060a941a3833b0c4e11e422e85931b0e2522061c3850bc20e0c48586a10aca509438981a28153020c10083850702018401985110556137c4de80c30122033405440c387020e1426f851111961774001818506b6251205bc08304020e141c0836106d20bb406188cb1152000c0ce8185016e144410e40b7870a0e041c180e50b2602dc2b240e5870a0e0c6c381a281870d841b482ed010608041c28383006604240a680b10cfe0a8410a82310aca509453f89c1143a2804477852b06520602058ccf102464bcc31a40a9870a0e0428884df116627f411b80c3065e1ef43ae408d80a60b540284087811a014a041c43304421874058808301d20244066822d04020e141bf80070706018407880a901ca4b7404382ec81530e141c19067207604641728b3b0152232a072c38306fe0e1407880e5207a0b944508a211b4610540c740e597ca200c39d80e527be4102078d04d2096039481b40e98162020c21980e904020e14001822106fe0e041c183431f66232c3ac81b5003a412c139904881d30e041c18e0b045e092410c40b18702001c1c1834901e202c42d086cd17621172041c37f040222bc1c0838301d2036c06c80cd01061172074c383000e0e04100837f115e066c04180e919160b02074cd8f08ba11d490f80888107187411084330bba116c04180030cca1d64074417182e240ea0d1c00311960674a3340e9826e232a060c055070a0dfc2eb80e909a214d406040e9809e036c100838506fe17842eb867920a603a446b89dc826705341b08133025e25cc0d1412182422772118c5e105420854624421d89be2512091c0cd023a157410e92f10266088c09182a6843b001c0cc821c844b03341c28381000e051c08e855d044a14bc5ba850b043b33c405a40678bc2175c10e806684530e141bf84cc84470534164813282070e141c08147044608940818cbd25d60b2402880d903e1040e1c2838125e22164028810301b24d32112cc3529462a72111c14706fe0e046ad80550b7e14bc31a421d8bc2175c33c831b0ce508661bf8381000e036412380530ba2022a10ac37f07020b5c16c86b11aa9084e1c285e10702081c0b4869f258a14341f4832a840f0b5c16c811c840300141004203870a17841c08007019a22a4059812300d72ea4035420187060e142b282830406080450e420387020c5a100c38507020e0c58341b5a09a416c467906682d30b2c164811c8247001c1a183450165034e9c990588007048c78f8f29036a3c8c20a8f2716563c840208df900222ed43f38bdf0006034c18341239e5205a479781231df62edc78e416981ba04d609182031df6080479284ad036a3c8c1098b3482472cd41008f251e3a05a47858bdf16d2142421981b51e4604d410181230c7a187c12986a082d33c740b48135040d05a679381690405081e0da8f2282d316a46fc932d1e5104d632482071e3e06b46fc8f2717be003c137823f03d2316c3d18287026a36547854135826a05a2109c1ad1e3a37e479382011e4a2f7c137823f0f461e848bd8835247219642498f2e840f06b46fc820304023c940088f2707a2460a034c20f272a01a2102cd5900d1080e7b485f11e5502b6056812c840300d4598410d8c0e065408641ff806a0014598414b87d6484422a92cf029613cc31a40478032011a0fdd16d060907ce72a80771c2507b601780271e4106ce81f85ef207104861468093024103a6140811d009e1fcc002905313ba23a448a809301d23e1a0bfc1b300c601040bf41b38046018c0208e730366394c0f5d3fd007d079673080771c3d078e83481291e4d048681b903d1f0e4114090903e83bb3f7c0ee8fdf1fca06b471081e9001e3f9c17285ce83bf3f747ef815b1c423f9c0318fe1082a083c5f58fe482cb06e40b241dd80c63f820ead05b0bde41ca013c02b004e3f7a0e7c20f20bd0236046808a82470e0409140a3806a035c833409b81460ec404d41cda5823cba096c0690be2018c85880690be204b40e6800f0046001498b854d2191073601a90ba825b01a403180410259071e08d8f00838b0d0c6e841c3806200a47a7416d8a9e05b20bdc03102f506ce011802d1c5d03ee2ad80fa81d703ac3984105a71e084420e8104821b0e140864183806a403a0bfc029004638220a2c0310046398a09fc2eb0aa64582056c2e7015a0b9c92781d5232504160a287b0820301d402040c98e12190c063862d1c1611742cc8632816f031c22e407b89da0bc422387f71af20e7a03bc005019201dc03d8035027e05f203dc05d010101de064810500ee17040e184270ac6060a03bc077020a032425f817f0202070c040807b0306389c2244077819201dc25f8035038a0f8c8ff85d5016e17c42fb81b3166a42940f0900c838b03240e281c7019200d40be41c789da13e410f41c5897e00d424e864502f9070e02f8080820b032401a81c3020a05f20bfc4bf006a05fc30691ff0baa0712082c4bf0c8a31741ce824b0b8e01d40828d3c8387032425f803503860e740be41c588a246720e1c3e308420e7a0dec031005a517a05dc51901763eca0dbc3412786491410f40c9819217c42fb91090bee17c40db80c902fa06cc852860905c2) (ReplayFast.packedGroup 6 0x1fe001807f1c86023c841407f87ba420c03f81670b6e041a03fd089006a41ec03f80c11d7d023e0478ebf00ff00d483d807500fe013a047c175211101fe095807f1f320044095837f039a06e4004407f80fe17a4844811f008501fe09c8e43039a045a02ac0551d7e153c03f809b20c901fe02a8ebf00b3153c03f4055870e153c24580591f32006c0549165165e10cc02a906516d203b202cc3872106023c841812b18c617b48478b690132052a02ac02b00aa01640014055804a012c721401180aa004482b40558202390c82380550bd2420c021800f03d203ba02ace43006a41ec00781fd016900460808e43002200d483d873900ea015204bc0971f25033601f80b48047448c01182e9008d032600c810b286903160d38fda818707747ed40c183de02d205bc7ad0f4501860309050816b018c02740b3806a01b2030c06100d902c6031805480c3018c030804e815341ec2559056814b00d406b903c813f003c04f803527fa2da481e80030866007c99f409f813e0bbc7ed409f806a40f2030c061206d025e01a8f8f07ee00d42a78f8e80f7125c03d408d90de04d42f98435005602342f783d9210206542a181e6811b21bc09a843507e6191c01a936b097e061c8ce85430be60ff43fd85ef0eae42040648c5d04424a8c7f2408b806a0226a2b9064810f3e2c1369038810b00640078e0c810717bc2f9908080e7018c051406da6b64122035d13b20bd019e12f848904b901861078060801741f4820885b0bde417c0d68e3d03d2019c0358003034a002c137826d078a010c0fa8f9280d74ff47f38d950249019e82f905101c206ac00193fd03bd010e9b4906107024214107815b1c7e019c75d811b20fe010c0014067a10a4da4830815b00c6013c330816280c30f0c9e24055a78a013a029c00f02a501461078b2c809f013c029904a809f41a40288e370bde41640278fe1265a41aa027d069207601442f6906f27fa013a029c0d3036e5102028c04101a5013e71b8003003e0044067872c809b41a401a85ef20b100ce019811a80970024019c38506fe178400385dd07060804028804b00660244026862d0c4a363c126822f0cca0d841a481c5067a1a840b9804f1f66141c13d8053146a038c105821f01b6021a029c385070615941c183850702509450e88f726a61792027c0510bc201340258385006602442ee862d0c4a093433286a1045e0d240b9833d04020e041c188cb266e0eec0c294251291013602780d901b61774028804d260d013e2ee8051009a18a4025837f0bc20e0402a848300a6013c1f389cd054614bc164869e80ab1774028804d0c524d6404692aa80a71774028804d0c520dfc1c084832715013602587110e2600cc0488007045e0924123807301b2014c045853d05bd00ce025805104020e1400383830066000c0669157016a013438480551bc2509445b404d809a01448ab822b000e033405a806102d2049c0f8811c80c317740288625019a455c1168007016a012c2f086a10d3a115c10382a3023901561c1838507021c2430d82831bc2509450e8a7d0bca17bc55a404d80a2455c1168007019a02d402583850bc20e0410982a500d5012e0288201070a0e040308033009602440669157009a232c28882ab09be29644fe88b308ce03143ae887b100e015453c861b14e22ad42f790390532418a02ac58b066646a42f9843a809b01440259157045a08ac00380cd016a17740918199029e05340fc856f009a43fc312404d809601448ab8123029a053c00380cd016a089455d8199040220b4033856b043e08b411581f90dea15bc1c2837f0bc2175c1c1847d0abe133467b8b1302ee19ea025c3850702012c036804d069a0d1c0428137029e1fc2026c083009601b404b80510bba08bc314805501b60132041c04b00da025c0f882c902650156028804b00da025c2ee80890b7e0dcc0a7808306fe0e0402a89cd17a202940604089870a0dfc1c087f101120f9c111814d00a9025e028837f000e17741c180970c524b9431c8428812f01cc124814f043102261c283810fe20a9c9668136810b0d341a3812e8107040c0364073869608bc06c8a9880db012c1008385000601441c0851109be207452c8945013e025c4de88b306960364117404b84020e1400180510702177431686251b1e0934332822f0692012c7d988cb0a22137c0c2894480970cf41b0838500060e041c1827b0096144426f8a5913fa28644f0825b02e210d481c404b86920cf41c285e1070217741c1804b026e053c28585910dc6487ca12891a80a308041c2837f0bc20e042ee8383010602dc03980510162051c457806d00064bcc0448d910b26167c09b82a706be0cec90f827b0dc6100ca128171143a4c8c2f2406d80e60144058814f0515019e1c2837f070208a4033905305020482028c0730106080403080510122033422d8447010a01b427a821e810b0e0c1c2837f0702186438485650506509450e88b714fa072417285e5031e02146e1903a80db001c06680b306fe17841c086a10d36049c4e6855c80a301cc1c1808304020e141bf83810bba382c02880890b8236442c9859f19e22a7431384cd0bc21a6c1c285d70bba0e0c319806d0db619ec1419425294a246a044c381000e0e0c22e863508f611d404440518702001c1c185070312117423d847500a2))) (q (ReplayFast.packedGroup 6 0x17a440b8115113a10b201bc077074e09bc0d94031a86a00861d3801f0042000c9fe80c2801700c40168077001600f41bb8063041a013c01b85ed1c820c0463b4037801600f403b8063009e00fc81f400b805a01dc0058de71d6e17bc7598077006e15c475c4037803e008400193fd1d49002e03b80370016018c30481b3028202e4021400b806e00c403b804f002a07bc0054037806200b403b8081006a000c565806300bd00d600b8081041a01dc1bf805d009e00d4022845904f2004468384d2806b002c2a78419264a314c17283b906b900c600b80771c72005c03b8399005e018c01b804e805b005c03b8075009e00b40188035073238e401bc0d7013d00d603b802d006a02ac03b8075009e153c01680310256014c001403580ee01d4027802d006204ac00180350a9e49149e187ad278a1eac3e5878902d638c201ac54f013e003c00f82e50e62015c3c2816c806300bc01885ef02a238ea018d05d1c6a07a4007905f0b9e0b941ae402d80ee01d40278165005e00b40248043006203041ae40318bde38ac9b7903e805b01dc0b2802f007a00cc0018075009e00b42f782731fc900b603b804f20be083c01680dd102e0154206813e805b005c1bf8043005a004426982170e120572017c01703a900b6107818c802f00b42fb8017006a2cd4016802f006a083c67d8019003a17c410280d921a900be00b802d000a00d40e1802f22223d3c096822705ce464c023801d1f7a01dc86b402f8bee00b60268031005e005c03f802d00aa044c027808d26b500b6018802f26b601fc322820f006200b400c886f008617bc7c882eb02b24672018c02f006a417c824886f1a1100b601a807f009a00c4437804300a2083c81c802d18420b8401b4051806221bc0218017000600ac026820f017e4d4a018c0b3005f00bc0188035007a00d482f835d041e00b45db8c31006f14045b78054806300bc01a9039005a3e2c01884c118ba00f2018c0351a1600be89d8017000600ac00e85ef272e40fa00bc02f006a005c018908c802f035400b40318bee005e026801710de010c01780510062013c06381b10a86050a018c02f00a2005c43780431a9e3abc0538055041200c48224017805e005c01780351b260b9405a809104224e3c93d87b90f621d4c3f68837006a01b4108841d0726497c30a80370bf62ad2026c03500d5005e81b8eaf002e02da018c86f021a01ec032402f870a046a00bc5f3006200b40968017005e3f6a00bc07100de00b409680550c8e005c9c0848709460f3c0264071805a4f62018c01700e200c4065407180de0154038804d018e0f3c07d81ff0946421c015938080e301bc02a8647002e105c2d98017210e4114242873b272101be00b848b05d64e6c108841d271e1ee43d887530fda20dc037807123022d6c1c983970c2e18542388573078e1b9c12284b31922206a01dc2e700760744493408f9c6a02b4734407f806a00f60be807e805b0314016803d0132023c069403d8bee00b6062803d005a01446a7804310de02bc8e2402d80ea00b2067cbb71c7900f601680c5006a00f402d80cf0042012c71a40cf806a00b401e8d9f00aa0b9c0c59049003a073c93d403d807a00d47598015041a4e5201ec035005a0e14013805d001100b601680d1006a00f400e904910de010c060cd5920bd00f601a80d1005a0304759803d0436010a060c02d01a2031401a80cf1c6a00cc060803d1742010a067c0c5005a36543dc80d1006a35aa016c0d1018a00b404c808f800a0a5401a8385003a003c00c81f30066033c03b81c7011e3f0a067c03519ba033a016c0c5005a0a5406880d30e6a1f2c8f98bbf000a00d401e911481a700d40cf40d18bee00f402185ef1ab241f2063c04f218a0152062c0c5273e17dc062c03503ba001480a80c501a62edc0c140c5803a02b2034c00521c900f64378035007a009c03480d1025a000c02780c5003a40da062c435025a03149cc80ff04420154063802881a317dc1728035004e21bc001804f086a036c45780d1032606142a1919a81b70b943989395264645ac10785530bde07ec1ec805480d300d401e806906b9009e01381bd000502de01a835c80d319044378035016e01a40bc904880d300d400e80db037a0a54034900e816f0b94320886f006a033c00e80b701b7038c02740b7806a06f492780b6819f41240548f3c807b00f400e8641019e013c07180e1018a036c82040e18c8244ec00e80e081c7007401a903920be03869fb8484819f007401a85f7019e026480740db805e121a063c3d9018e1c24683854b043e13b49b1403d90de00d401e80b51fba412481b91c5041e414201ec86f006a04b40bd82e5007a21bc1c285f102c1036601a807710de3efa069cf7900ee3ff205bc0051ea600140699014816b347401980ae8117153c045918f076e48fa045c3b90291022600e854f1aa2054c20b8de680ff480c3ba4055811600460448055002201fc02a80b520f5015682b907b28ae0154832409d882e005c3f6915f0e6a0eb404e40b5809e122c0878ebf041a50948418c3f07ba390c05b8c7680ab411c08c8feb00aa02d2069c1db0259033e9fc812c818306f40f640a99b9e04b204cd3eb0259020ea14812c805317dc04140278052009a047c1e10259000600080fc80ff018c044401180fe000400a80111d7d) (q (ReplayFast.packedGroup 5 0xfa004c0170012000c0058bb720bd002e2f480cd00c6037c05180cf00c6013c0068030801303740084003801217bc2fb80071f22310c9ad903f0006010c06e8055176e41f2001c5f70bde000c0128009000e3e4481f800d0e621dac39a87cb0e7221442f980f7095a09c407980670a56195a004c5f7074e00ba001c5f70bde0e9c0038e3b1f2200bc001803302523adc02780130115000e2fb85ef000e3e446b08d5d0006002c75b801326ba0022005c5f70bde001c7c880190bee01d402783a7002900263dc87a3161a057c03e8ae905760bec19487dc800f002c0968007000a00240ec81d7155605fa004c009003a002c04a812c8017002c004800700c6013c02c80a48017005c004801d000e002c81e8eaf025604040018e31003e1ce4058400b80120074003800b025604040018075009e028c2a78d51082a054c71e400b802e002400383a71d6a0464061800b0006018c02780410111002e03181eb009d002600380090016018403c40098016001c004806300d201040988e57010604ec79f812b1da50026096800707e601040048017000e0fcc020800b02560014172949305061594013816f044e02a460a81d103ee2fb2013c005015a06847a440098016039c0c880ad000a079409d8eda800f001c013800b001217dc002820f015a4442004c0050bee00740dd81bf212233742a090d6800f009c2f885f70016435401385f10bee429401481190012009c014801d19f600142fb802d000e00d40568f530b5a023c019802a806b007400285f72202402c01d8edd00960514075402d8012009c00e8cfb000a17dc01691011e9600ec08d8edc805b009c00e8cfb000a17dc0568f53023600ae77380a1032d0026013801d19f617dc1c18009000a016c02e8e8b00763d4a014c0170396009e017802700164d6c00b8029004e00f4015804f013a026c3dc85430a9a01f40aa8010805717bc1f9907d03c600ac0ab4029836600a400b804f004e002c00a8d1d016a0074001904d086a09cc2a78c57180602f47ee4029804e17bc03a8eb6804f002c824835d00523acc1728075004d00a61ae82e5001641241ae820d0986098c082905e804f005c82d804f20be153ca2c4015811600ba005c017005200b403b80372406418c82d8eb3041a005400581b3006a4e52005c077006e06cc005802707c600a403b8037005a3acc90190630436010c2f48817022a10b2013c029005a01dc00580371d660054106920320c607d402181b304de4e346098027050e020461a8507017500de005802d07ba044403181c0805317bc01680771d6e41f400a8029170e01dc8f84029805200b403b80370086) (ReplayFast.packedGroup 4 0x204b40048005009e000c02093e7013e38c2002c0630007000c1ae80018006001c00485f1000a3eec13680190012000407c4005802e00242f8800501ae06ba002c00b00c600242f880071f8a010400280231cd5002e0048005035a17c4003800b1cfe3f54136813c801700240d685f1000e032470b800f015900260058007001a013c004809700160024008800d0082013c00983911c7a06a483e4009802600440048007001a013c7c4826d16d9004e0088009000e002c006804f053e12ac04b401180e6002a006c0630017005c00180071f16416c00490490956002c02a808716b9002e0018007010e005c00182e5000e3e2c82d8009209212ac00d8b6d04be013c3e587cd0c161db45a480f500b63aca004c0170006001c0048043001a3e2c82d8271095a002c02780130a862d746d880110f96182c3b680f51cde3aca009c0170006003482d80090086001c7c584ad22f9002e00b80090006003400380431f1609c4005905a801b001c031804f0082028c0048093008600fc042867f001a45448aa87350e62333c8ac82fd111608ec427876b064e12b432b80f30bfa00e2006c063009e00fc003804101460024049804300423834005c4ad16d9002600b8007001217a40018f8b01be38347c7800f00c6037402780550062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38905 : (runProg 6 (evenMask 217) (s38905,get4 s38905 0) p38905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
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
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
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
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h18 h21 h50 h51 h57 h66 h67 h73 h77 h82 h83 h85 h89 h110 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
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
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s38905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,Z7355,(R u1 Z3 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4496,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1901,Z5459,Z1901,Z1901⟩,⟨Z2646,(R Z6742 u116 116),Z2646,Z2646⟩⟩,⟨⟨Z288,Z3883,(R (R Z7621 u83 83) u116 116),Z288⟩,⟨(R (R Z1357 u82 82) u89 89),Z4706,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u112 Z2071 112),Z5865,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u51 Z3004 51),Z6883,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4130,Z7775,(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1523 32),Z4985,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2231,Z6160,Z2231,Z2231⟩,⟨(R Z3233 u55 55),Z7044,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z723 u110 110),Z4314,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5196,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2404 48),(R Z6522 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3443,Z7185,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R Z7377 u116 116),(R u1 Z90 1)⟩,⟨Z1148,Z4540,Z1148,Z1148⟩,⟨Z1951,Z5624,Z1951,Z1951⟩,⟨(R u119 Z2828 119),(R Z6766 u83 83),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R Z326 u5 5),Z4008,(R Z7697 u89 89),(R Z326 u5 5)⟩,⟨Z1396,Z4753,Z1396,Z1396⟩,⟨(R Z2135 u73 73),(R Z5977 u83 83),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z3051 u115 115),Z6914,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z536 u9 9),Z4182,(R Z7806 u116 116),(R Z536 u9 9)⟩,⟨(R u96 Z1561 96),Z5063,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2253 48),Z6226,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7098 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z773 u77 77),Z4354,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1761 u66 66),Z5230,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2436 112),Z6574,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3493,(R Z7241 u89 89),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z161,Z3828,(R (R (R Z7583 u83 83) u89 89) u118 118),Z161⟩,⟨(R u32 Z1218 32),Z4588,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,Z5724,Z2007,Z2007⟩,⟨(R u113 Z2927 113),(R Z6816 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z372,Z4050,(R Z7717 u89 89),Z372⟩,⟨(R u32 Z1430 32),Z4806,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2172,(R Z6058 u89 89),Z2172,Z2172⟩,⟨Z3108,(R Z6982 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z588,Z4226,(R Z7840 u116 116),Z588⟩,⟨(R u96 Z1602 96),Z5095,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2292,Z6282,Z2292,Z2292⟩,⟨Z3335,Z7130,Z3335,Z3335⟩⟩,⟨⟨(R u18 (R Z904 u17 17) 18),Z4404,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5263,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),(R Z6632 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3542,Z7263,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z247,Z3864,(R Z7602 u83 83),Z247⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4646,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z5787,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2983,Z6847,Z2983,Z2983⟩⟩,⟨⟨Z403,Z4082,Z7745,Z403⟩,⟨(R u13 Z1478 13),Z4916,(R u13 Z1478 13),(R u13 Z1478 13)⟩,⟨Z2209,(R Z6118 u83 83),Z2209,Z2209⟩,⟨Z3156,(R Z7004 u118 118),Z3156,Z3156⟩⟩,⟨⟨(R u13 Z622 13),Z4272,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1644 96),Z5144,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2344 u77 77) u110 110),(R (R Z6427 u83 83) u116 116),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3394,Z7155,Z3394,Z3394⟩⟩,⟨⟨(R u18 Z991 18),Z4448,(R u18 Z991 18),(R u18 Z991 18)⟩,⟨Z1853,Z5312,Z1853,Z1853⟩,⟨(R u113 Z2518 113),Z6710,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,(R Z7324 u83 83),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3684,Z7361,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u21 Z1099 21),Z4510,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1922,Z5492,Z1922,Z1922⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6747,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R Z295 u66 66),Z3974,(R (R Z7626 u83 83) u118 118),(R Z295 u66 66)⟩,⟨Z1362,Z4720,Z1362,Z1362⟩,⟨Z2079,Z5871,Z2079,Z2079⟩,⟨(R u51 Z3016 51),Z6891,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z512,Z4146,(R (R Z7782 u116 116) u118 118),Z512⟩,⟨(R u32 Z1533 32),Z5005,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2235,Z6170,Z2235,Z2235⟩,⟨(R u119 Z3248 119),Z7051,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u13 Z737 13),Z4324,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1723,Z5208,Z1723,Z1723⟩,⟨(R u48 Z2408 48),(R Z6532 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3449,(R Z7217 u83 83),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R (R Z7383 u116 116) u118 118),(R u1 Z100 1)⟩,⟨(R Z1173 u55 55),Z4554,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5660,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6773 u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z334,Z4016,(R Z7702 u89 89),Z334⟩,⟨(R Z1409 u89 89),Z4763,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2144,Z5992,Z2144,Z2144⟩,⟨Z3077,Z6923,Z3077,Z3077⟩⟩,⟨⟨Z545,Z4194,Z7815,Z545⟩,⟨(R u32 Z1574 32),Z5067,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2260 48),(R Z6250 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3317,(R (R Z7102 u83 83) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4368,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,Z5240,Z1770,Z1770⟩,⟨(R u48 Z2457 48),(R Z6582 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3505,(R Z7246 u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z185,Z3832,(R Z7588 u83 83),Z185⟩,⟨(R u96 Z1232 96),Z4598,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,Z5743,Z2014,Z2014⟩,⟨Z2946,(R Z6831 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z378,Z4058,(R (R Z7722 u89 89) u116 116),Z378⟩,⟨(R u96 Z1444 96),Z4854,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2182,Z6066,Z2182,Z2182⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6986 u89 89) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z594,Z4236,Z594,Z594⟩,⟨(R u96 Z1606 96),Z5104,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u13 Z2310 13),(R (R Z6406 u83 83) u89 89),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3359,Z7136,Z3359,Z3359⟩⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u50 50),Z4418,(R (R u18 (R Z908 u17 17) 18) u50 50),(R (R u18 (R Z908 u17 17) 18) u50 50)⟩,⟨Z1821,Z5267,Z1821,Z1821⟩,⟨(R u112 Z2482 112),(R (R Z6656 u116 116) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3559,(R Z7272 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z263,Z3870,(R (R Z7606 u83 83) u116 116),Z263⟩,⟨Z1313,Z4666,Z1313,Z1313⟩,⟨(R u48 Z2041 48),Z5810,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2988,Z6855,Z2988,Z2988⟩⟩,⟨⟨Z471,Z4096,(R Z7749 u118 118),Z471⟩,⟨(R u13 Z1485 13),Z4924,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2214,Z6129,Z2214,Z2214⟩,⟨Z3165,(R Z7011 u118 118),Z3165,Z3165⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4280,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u96 Z1648 96),Z5160,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2350 48),(R Z6442 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3412,(R Z7160 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u18 Z1005 18),Z4458,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1866,Z5360,Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z6720 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3635,(R Z7330 u83 83),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3703,Z7367,(R u1 Z39 1)⟩,⟨(R u21 Z1105 21),Z4518,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1927,Z5507,Z1927,Z1927⟩,⟨Z2750,Z6754,Z2750,Z2750⟩⟩,⟨⟨Z300,Z3984,(R Z7688 u89 89),Z300⟩,⟨Z1372,Z4732,Z1372,Z1372⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5926,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3028,Z6898,Z3028,Z3028⟩⟩,⟨⟨Z522,Z4158,(R Z7790 u118 118),Z522⟩,⟨(R u96 Z1547 96),Z5042,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2239,(R Z6192 u89 89),Z2239,Z2239⟩,⟨(R u119 Z3254 119),Z7059,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z741,Z4334,Z741,Z741⟩,⟨(R (R Z1733 u33 33) u50 50),Z5213,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),(R Z6548 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3456,(R (R Z7221 u83 83) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R Z7390 u118 118),(R u1 Z104 1)⟩,⟨Z1201,Z4564,Z1201,Z1201⟩,⟨(R (R Z1976 u110 110) u118 118),Z5692,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2852,(R (R Z6807 u83 83) u89 89),Z2852,Z2852⟩⟩,⟨⟨Z346,Z4026,(R (R Z7706 u89 89) u116 116),Z346⟩,⟨Z1413,Z4770,Z1413,Z1413⟩,⟨Z2158,(R Z6008 u116 116),Z2158,Z2158⟩,⟨Z3088,(R Z6961 u83 83),Z3088,Z3088⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4202,(R Z7820 u116 116),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1578 32),Z5071,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2274 112),Z6258,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3323,(R Z7118 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4382,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1775 51),Z5248,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2461 48),(R Z6606 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3517,(R Z7251 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3849,(R (R Z7592 u83 83) u118 118),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z4610,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,Z5749,Z2018,Z2018⟩,⟨Z2965,(R Z6837 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z383,Z4066,(R Z7732 u89 89),Z383⟩,⟨(R u96 Z1451 96),Z4904,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2187 u110 110),(R Z6081 u118 118),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3135,(R Z6991 u89 89),Z3135,Z3135⟩⟩,⟨⟨Z601,Z4250,Z601,Z601⟩,⟨(R u32 Z1629 32),Z5127,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u13 Z2314 13),(R Z6416 u83 83),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3376,Z7143,Z3376,Z3376⟩⟩,⟨⟨(R u51 Z945 51),Z4430,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1834,Z5280,Z1834,Z1834⟩,⟨(R u112 (R Z2487 u110 110) 112),(R Z6670 u116 116),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3566,(R Z7280 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3875,(R Z7611 u83 83),(R Z272 u5 5)⟩,⟨Z1317,Z4680,Z1317,Z1317⟩,⟨(R u48 Z2048 48),Z5815,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2992,Z6861,Z2992,Z2992⟩⟩,⟨⟨Z478,Z4106,(R (R Z7754 u116 116) u118 118),Z478⟩,⟨(R (R Z1515 u77 77) u89 89),Z4940,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2223,Z6137,Z2223,Z2223⟩,⟨Z3182,(R Z7024 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u13 Z676 13),Z4290,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1652 96),Z5184,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2360 48),(R Z6497 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3425,(R Z7165 u118 118),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z4470,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R Z1870 u116 116),Z5389,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6726 u118 118),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3654,(R Z7345 u89 89),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3710,(R Z7371 u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4532,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1934,Z5592,Z1934,Z1934⟩,⟨(R u119 Z2821 119),(R Z6759 u118 118),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z310,Z3994,(R (R Z7692 u89 89) u118 118),Z310⟩,⟨Z1376,Z4737,Z1376,Z1376⟩,⟨Z2130,Z5955,Z2130,Z2130⟩,⟨Z3044,Z6909,Z3044,Z3044⟩⟩,⟨⟨Z532,Z4170,(R Z7797 u116 116),Z532⟩,⟨(R u96 Z1557 96),Z5058,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2243 48),(R Z6212 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7066,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z768,Z4344,Z768,Z768⟩,⟨Z1749,Z5217,Z1749,Z1749⟩,⟨(R u112 Z2432 112),Z6569,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3465,(R Z7226 u83 83),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3813,(R (R Z7579 u83 83) u89 89),Z152⟩,⟨(R u32 Z1210 32),Z4574,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2001 u55 55),Z5707,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2876 119),(R Z6811 u83 83),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z351 u67 67),Z4034,(R Z7711 u89 89),(R Z351 u67 67)⟩,⟨(R u32 Z1420 32),Z4778,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2165,Z6035,Z2165,Z2165⟩,⟨Z3101,(R (R Z6966 u83 83) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z565,Z4212,Z7832,Z565⟩,⟨(R u32 Z1582 32),Z5083,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2281 112),(R Z6272 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3327,(R Z7126 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R u18 Z894 18),Z4394,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u51 Z1785 51),Z5259,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2467 48),Z6622,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3524,Z7258,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3860,(R Z7597 u83 83),(R u65 Z221 65)⟩,⟨(R u96 Z1247 96),Z4628,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2022 119),Z5760,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6841,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z391,Z4074,Z7739,Z391⟩,⟨(R u96 Z1458 96),Z4911,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2202,Z6098,Z2202,Z2202⟩,⟨Z3151,(R Z6996 u118 118),Z3151,Z3151⟩⟩,⟨⟨Z614,Z4264,Z614,Z614⟩,⟨(R u32 Z1637 32),Z5140,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2335,(R Z6421 u83 83),Z2335,Z2335⟩,⟨Z3385,Z7150,Z3385,Z3385⟩⟩,⟨⟨(R u51 Z956 51),Z4438,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1845,Z5304,Z1845,Z1845⟩,⟨(R u113 Z2510 113),(R Z6686 u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,Z7290,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z281,Z3879,(R Z7616 u83 83),Z281⟩,⟨Z1349,Z4692,Z1349,Z1349⟩,⟨(R u112 Z2064 112),Z5852,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2996,(R (R Z6869 u116 116) u118 118),Z2996,Z2996⟩⟩,⟨⟨Z498,Z4122,Z7768,Z498⟩,⟨Z1519,Z4957,Z1519,Z1519⟩,⟨Z2227,(R Z6146 u116 116),Z2227,Z2227⟩,⟨(R (R Z3208 u110 110) u118 118),Z7034,(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z714,Z4302,Z714,Z714⟩,⟨(R u96 Z1656 96),Z5192,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2364 48),(R Z6504 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3434,Z7179,Z3434,Z3434⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4486,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5436,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u51 Z2633 51),(R Z6735 u83 83),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3661,(R Z7350 u89 89),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3670,(R Z7356 u116 116),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4498,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1907,Z5463,Z1907,Z1907⟩,⟨Z2647,(R Z6743 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z289,Z3884,(R (R Z7622 u83 83) u116 116),Z289⟩,⟨(R (R Z1358 u82 82) u89 89),Z4710,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u112 Z2073 112),Z5866,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3005,Z6884,Z3005,Z3005⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4134,(R Z7776 u116 116),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1530 32),Z4996,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2232,Z6162,Z2232,Z2232⟩,⟨Z3234,(R Z7047 u116 116),Z3234,Z3234⟩⟩,⟨⟨Z724,Z4316,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5198,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2405 48),(R Z6525 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3445,Z7186,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,Z7380,(R u1 Z91 1)⟩,⟨(R u21 Z1149 21),Z4542,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1954,Z5636,Z1954,Z1954⟩,⟨(R u119 Z2833 119),(R Z6768 u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z328,Z4010,(R Z7698 u89 89),Z328⟩,⟨Z1405,Z4757,Z1405,Z1405⟩,⟨Z2136,(R Z5978 u83 83),Z2136,Z2136⟩,⟨Z3052,Z6915,Z3052,Z3052⟩⟩,⟨⟨Z537,Z4186,(R Z7807 u116 116),Z537⟩,⟨Z1570,Z5064,Z1570,Z1570⟩,⟨(R u48 Z2254 48),Z6227,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7099 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z774 u77 77),Z4358,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1762 u66 66),Z5235,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2437 112),Z6576,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3495,(R (R Z7242 u89 89) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3829,(R (R Z7585 u83 83) u89 89),Z164⟩,⟨(R u32 Z1219 32),Z4590,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2009 119),Z5733,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2930 113),(R Z6817 u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z374,Z4052,(R (R (R Z7718 u89 89) u116 116) u118 118),Z374⟩,⟨(R u32 Z1431 32),Z4812,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2176,Z6061,Z2176,Z2176⟩,⟨Z3109,(R Z6983 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z590,Z4230,(R Z7842 u116 116),Z590⟩,⟨(R u96 Z1603 96),Z5098,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2295,Z6285,Z2295,Z2295⟩,⟨Z3337,(R Z7131 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u50 50),Z4406,(R (R u18 (R Z905 u17 17) 18) u50 50),(R (R u18 (R Z905 u17 17) 18) u50 50)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5264,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2475 112),(R Z6636 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3543,Z7264,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z258,Z3866,(R Z7603 u83 83),Z258⟩,⟨Z1307,Z4650,Z1307,Z1307⟩,⟨(R u48 Z2035 48),Z5788,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2984,Z6848,Z2984,Z2984⟩⟩,⟨⟨Z404,Z4086,Z7746,Z404⟩,⟨(R u13 Z1482 13),Z4921,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2210,(R Z6120 u83 83),Z2210,Z2210⟩,⟨Z3157,Z7006,Z3157,Z3157⟩⟩,⟨⟨(R u13 Z628 13),Z4274,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1645 96),Z5145,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2345 u77 77) u110 110),(R (R Z6428 u83 83) u116 116),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3395,Z7156,Z3395,Z3395⟩⟩,⟨⟨(R u18 Z992 18),Z4450,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1857,Z5340,Z1857,Z1857⟩,⟨(R u113 Z2519 113),Z6713,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,(R Z7325 u83 83),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3688,Z7362,(R u1 Z36 1)⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4512,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨Z1923,Z5493,Z1923,Z1923⟩,⟨(R u113 Z2724 113),Z6748,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z296 u66 66),Z3976,(R Z7630 u83 83),(R Z296 u66 66)⟩,⟨Z1364,Z4722,Z1364,Z1364⟩,⟨Z2083,Z5872,Z2083,Z2083⟩,⟨(R u51 Z3017 51),Z6892,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z517,Z4148,(R Z7784 u116 116),Z517⟩,⟨(R u32 Z1534 32),Z5006,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2236,(R Z6182 u83 83),Z2236,Z2236⟩,⟨Z3249,(R Z7055 u83 83),Z3249,Z3249⟩⟩,⟨⟨(R u13 Z738 13),Z4326,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1725,Z5209,Z1725,Z1725⟩,⟨(R u48 Z2409 48),Z6533,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3452,(R Z7218 u83 83),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,(R Z7385 u116 116),(R u1 Z101 1)⟩,⟨(R u119 Z1184 119),Z4556,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1972 u110 110),Z5666,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6776,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z335,Z4018,(R Z7703 u89 89),Z335⟩,⟨(R (R Z1410 u83 83) u89 89),Z4767,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2145,Z5996,Z2145,Z2145⟩,⟨Z3078,(R Z6926 u116 116),Z3078,Z3078⟩⟩,⟨⟨Z548,Z4196,Z7816,Z548⟩,⟨(R u32 Z1575 32),Z5068,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2261 48),Z6253,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3319,(R Z7104 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4370,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u51 Z1771 51),Z5241,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2458 48),(R Z6584 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3510,Z7248,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z186,Z3842,(R Z7589 u83 83),Z186⟩,⟨(R u96 Z1235 96),Z4602,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2015 119),Z5744,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2958,(R (R Z6833 u89 89) u116 116),Z2958,Z2958⟩⟩,⟨⟨Z379,Z4060,(R (R Z7724 u89 89) u118 118),Z379⟩,⟨(R u96 Z1445 96),Z4875,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2183 u110 110),Z6070,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6987 u89 89) u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z595,Z4238,Z595,Z595⟩,⟨(R u96 Z1607 96),Z5116,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u13 Z2311 13),(R Z6413 u83 83),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3372,Z7137,Z3372,Z3372⟩⟩,⟨⟨Z941,Z4422,Z941,Z941⟩,⟨Z1822,Z5271,Z1822,Z1822⟩,⟨(R u112 Z2483 112),(R Z6664 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3560,(R Z7273 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z267,Z3871,(R (R Z7607 u83 83) u118 118),Z267⟩,⟨Z1314,Z4670,Z1314,Z1314⟩,⟨(R u48 Z2044 48),Z5811,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2989,(R Z6857 u116 116),Z2989,Z2989⟩⟩,⟨⟨Z472,Z4098,Z7751,Z472⟩,⟨(R u21 (R u13 Z1486 13) 21),Z4926,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2217,Z6132,Z2217,Z2217⟩,⟨Z3167,(R Z7016 u116 116),Z3167,Z3167⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4282,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u96 Z1649 96),Z5164,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2351 48),(R Z6446 u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3417,(R Z7161 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z1008,Z4462,Z1008,Z1008⟩,⟨(R Z1867 u116 116),Z5362,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R Z2574 u82 82) u116 116) u118 118),Z6721,(R (R (R Z2574 u82 82) u116 116) u118 118),(R (R (R Z2574 u82 82) u116 116) u118 118)⟩,⟨Z3637,(R Z7331 u83 83),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3704,Z7368,(R u1 Z40 1)⟩,⟨(R u18 Z1114 18),Z4522,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨Z1929,Z5508,Z1929,Z1929⟩,⟨Z2754,Z6755,Z2754,Z2754⟩⟩,⟨⟨Z305,Z3986,(R Z7689 u89 89),Z305⟩,⟨Z1373,Z4733,Z1373,Z1373⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5930 u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3031,Z6899,Z3031,Z3031⟩⟩,⟨⟨Z529,Z4162,Z7794,Z529⟩,⟨(R u96 Z1548 96),Z5048,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2240,Z6198,Z2240,Z2240⟩,⟨(R u119 Z3255 119),Z7060,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z742,Z4336,Z742,Z742⟩,⟨(R (R Z1735 u33 33) u50 50),Z5214,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R Z6550 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3460,(R (R Z7222 u83 83) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7395,Z141⟩,⟨(R u32 Z1203 32),Z4566,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,Z5701,Z1977,Z1977⟩,⟨(R Z2864 u55 55),(R Z6808 u83 83),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z347 u67 67),Z4028,(R (R Z7707 u89 89) u118 118),(R Z347 u67 67)⟩,⟨(R u32 Z1414 32),Z4771,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2159,Z6029,Z2159,Z2159⟩,⟨Z3094,(R Z6962 u83 83),Z3094,Z3094⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4204,(R Z7821 u116 116),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1579 32),Z5072,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2275 112),Z6261,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3324,(R Z7119 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4384,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u51 Z1782 51),Z5253,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2462 48),(R Z6608 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3519,(R Z7252 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3854,(R Z7594 u83 83),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),Z4614,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2019 119),Z5752,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6838 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z385,Z4068,Z7734,Z385⟩,⟨(R u96 Z1452 96),Z4906,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2188 u110 110),(R Z6084 u118 118),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3141,Z6993,Z3141,Z3141⟩⟩,⟨⟨Z605,Z4254,Z605,Z605⟩,⟨(R u32 Z1630 32),Z5133,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u13 Z2315 13),(R Z6417 u83 83),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3378,Z7144,Z3378,Z3378⟩⟩,⟨⟨(R u51 Z946 51),Z4432,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1837,Z5293,Z1837,Z1837⟩,⟨(R u113 Z2507 113),(R Z6672 u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,(R Z7281 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z275,Z3876,(R (R Z7612 u83 83) u116 116),Z275⟩,⟨(R u18 Z1325 18),Z4682,(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨(R u48 Z2050 48),Z5816,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2993,Z6862,Z2993,Z2993⟩⟩,⟨⟨(R Z483 u9 9),Z4110,(R Z7757 u116 116),(R Z483 u9 9)⟩,⟨(R (R Z1516 u77 77) u85 85),Z4945,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2224,Z6140,Z2224,Z2224⟩,⟨Z3184,(R Z7025 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u13 Z678 13),Z4292,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1653 96),Z5185,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2361 48),(R Z6498 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3427,(R Z7175 u83 83),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z4474,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1871,Z5416,Z1871,Z1871⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6729,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3656,(R Z7346 u89 89),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3712,Z7374,(R u1 Z44 1)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4534,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1937,Z5597,Z1937,Z1937⟩,⟨(R u119 Z2822 119),Z6761,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z317,Z3998,(R Z7694 u89 89),Z317⟩,⟨Z1380,Z4740,Z1380,Z1380⟩,⟨(R Z2131 u73 73),Z5962,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z3046 u115 115),Z6910,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z533 u9 9),Z4172,Z7801,(R Z533 u9 9)⟩,⟨(R u96 Z1558 96),Z5059,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2247 48),Z6222,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7067,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z769,Z4346,Z769,Z769⟩,⟨Z1750,Z5222,Z1750,Z1750⟩,⟨(R u112 Z2433 112),Z6570,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3467,(R Z7238 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z158,Z3823,(R (R Z7580 u83 83) u89 89),Z158⟩,⟨(R u32 Z1212 32),Z4578,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2002 u55 55),Z5712,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z2892 u116 116) u118 118),(R (R Z6812 u83 83) u116 116),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R Z352 u67 67),Z4038,(R (R Z7712 u89 89) u116 116),(R Z352 u67 67)⟩,⟨(R u32 Z1424 32),Z4779,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2166,Z6037,Z2166,Z2166⟩,⟨(R Z3103 u116 116),(R Z6968 u83 83),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z567,Z4214,(R (R Z7834 u116 116) u118 118),Z567⟩,⟨(R u96 Z1599 96),Z5087,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2285 112),(R Z6273 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3328,(R Z7127 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u18 Z895 18),Z4398,(R u18 Z895 18),(R u18 Z895 18)⟩,⟨Z1796,Z5260,Z1796,Z1796⟩,⟨(R u48 Z2469 48),Z6624,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3525,(R Z7259 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3861,(R Z7598 u83 83),(R u65 Z227 65)⟩,⟨Z1255,Z4634,Z1255,Z1255⟩,⟨(R u119 Z2023 119),Z5781,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2973,(R Z6842 u116 116),Z2973,Z2973⟩⟩,⟨⟨Z392,Z4076,Z7740,Z392⟩,⟨Z1463,Z4912,Z1463,Z1463⟩,⟨Z2203,Z6102,Z2203,Z2203⟩,⟨Z3152,Z7000,Z3152,Z3152⟩⟩,⟨⟨Z616,Z4266,Z616,Z616⟩,⟨(R u32 Z1639 32),Z5141,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2338,(R Z6422 u83 83),Z2338,Z2338⟩,⟨Z3388,Z7151,Z3388,Z3388⟩⟩,⟨⟨(R Z957 u17 17),Z4442,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1846,Z5305,Z1846,Z1846⟩,⟨(R u113 Z2515 113),(R Z6688 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,(R (R Z7321 u83 83) u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z282,Z3880,(R Z7617 u83 83),Z282⟩,⟨(R (R Z1354 u82 82) u89 89),Z4694,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u112 Z2065 112),Z5860,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2997,(R Z6871 u116 116),Z2997,Z2997⟩⟩,⟨⟨Z501,Z4124,Z7769,Z501⟩,⟨(R u32 Z1520 32),Z4962,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2228,(R Z6148 u116 116),Z2228,Z2228⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7040 u83 83),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4306,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨(R u96 Z1657 96),Z5193,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2401,(R (R Z6510 u89 89) u116 116),Z2401,Z2401⟩,⟨Z3436,Z7180,Z3436,Z3436⟩⟩,⟨⟨(R u21 Z1044 21),Z4490,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5450,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u51 Z2634 51),(R Z6737 u89 89),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3663,(R Z7351 u89 89),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3675,Z7359,(R u65 Z29 65)⟩,⟨Z1095,Z4502,Z1095,Z1095⟩,⟨Z1918,Z5464,Z1918,Z1918⟩,⟨Z2648,Z6745,Z2648,Z2648⟩⟩,⟨⟨Z293,Z3885,(R (R Z7624 u83 83) u118 118),Z293⟩,⟨(R Z1359 u82 82),Z4714,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u112 Z2074 112),Z5867,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3006,(R Z6888 u83 83),Z3006,Z3006⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4138,Z7780,(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1531 32),Z5001,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2233,Z6164,Z2233,Z2233⟩,⟨(R Z3235 u55 55),(R Z7048 u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u13 Z735 13),Z4318,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5202,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2406 48),(R Z6526 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3446,Z7187,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,Z7381,(R u1 Z92 1)⟩,⟨(R u21 Z1159 21),Z4546,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1957,Z5652,Z1957,Z1957⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6770,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z329,Z4012,(R (R Z7699 u89 89) u116 116),Z329⟩,⟨(R (R Z1407 u83 83) u89 89),Z4761,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2138,(R Z5979 u83 83),Z2138,Z2138⟩,⟨Z3054,(R Z6919 u83 83),Z3054,Z3054⟩⟩,⟨⟨(R Z538 u9 9),Z4190,(R Z7809 u118 118),(R Z538 u9 9)⟩,⟨Z1572,Z5065,Z1572,Z1572⟩,⟨(R u48 Z2255 48),Z6232,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7100 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z775,Z4362,Z775,Z775⟩,⟨(R Z1763 u66 66),Z5236,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2453,(R Z6578 u116 116),Z2453,Z2453⟩,⟨Z3496,(R (R Z7243 u89 89) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z165,Z3830,(R (R Z7586 u83 83) u89 89),Z165⟩,⟨(R u32 Z1221 32),Z4594,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2010,Z5738,Z2010,Z2010⟩,⟨(R u113 Z2933 113),(R Z6829 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z375,Z4054,(R (R Z7720 u89 89) u116 116),Z375⟩,⟨(R u32 Z1432 32),Z4831,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2177,Z6062,Z2177,Z2177⟩,⟨Z3115,(R Z6984 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z591,Z4232,Z591,Z591⟩,⟨(R u96 Z1604 96),Z5100,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u13 Z2304 13),Z6287,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3339,(R Z7132 u118 118),Z3339,Z3339⟩⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u50 50),Z4410,(R (R u18 (R Z906 u17 17) 18) u50 50),(R (R u18 (R Z906 u17 17) 18) u50 50)⟩,⟨Z1818,Z5265,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z6646,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3553,(R Z7266 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z261,Z3868,(R Z7604 u83 83),Z261⟩,⟨(R u18 Z1309 18),Z4658,(R u18 Z1309 18),(R u18 Z1309 18)⟩,⟨(R u48 Z2038 48),Z5801,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2985,(R Z6850 u116 116),Z2985,Z2985⟩⟩,⟨⟨Z405,Z4090,Z7747,Z405⟩,⟨(R u21 (R u13 Z1483 13) 21),Z4922,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2211,(R Z6125 u89 89),Z2211,Z2211⟩,⟨Z3158,Z7007,Z3158,Z3158⟩⟩,⟨⟨(R u13 Z634 13),Z4276,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1646 96),Z5146,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2346 u77 77) u110 110),(R (R Z6432 u83 83) u118 118),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3397,Z7157,Z3397,Z3397⟩⟩,⟨⟨(R u18 Z993 18),Z4452,(R u18 Z993 18),(R u18 Z993 18)⟩,⟨Z1859,Z5345,Z1859,Z1859⟩,⟨(R u113 Z2520 113),Z6714,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3620,(R (R Z7326 u83 83) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3697,(R Z7364 u116 116),(R u1 Z37 1)⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4514,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨Z1924,Z5495,Z1924,Z1924⟩,⟨Z2748,(R Z6751 u83 83),Z2748,Z2748⟩⟩,⟨⟨(R Z298 u66 66),Z3978,(R Z7631 u83 83),(R Z298 u66 66)⟩,⟨Z1368,Z4726,Z1368,Z1368⟩,⟨Z2084,Z5887,Z2084,Z2084⟩,⟨Z3018,(R Z6895 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z518,Z4150,(R Z7785 u116 116),Z518⟩,⟨(R u32 Z1535 32),Z5007,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2237,(R Z6183 u83 83),Z2237,Z2237⟩,⟨(R u119 Z3251 119),(R Z7057 u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u13 Z739 13),Z4330,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1727,Z5211,Z1727,Z1727⟩,⟨(R u48 Z2410 48),Z6535,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3454,(R Z7219 u83 83),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R Z7386 u116 116),(R u1 Z102 1)⟩,⟨(R u119 Z1194 119),Z4558,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5671,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z6777,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z336,Z4022,(R Z7704 u89 89),Z336⟩,⟨(R Z1411 u83 83),Z4768,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2146,(R Z6005 u116 116),Z2146,Z2146⟩,⟨Z3081,Z6930,Z3081,Z3081⟩⟩,⟨⟨Z557,Z4198,Z7817,Z557⟩,⟨(R u32 Z1576 32),Z5069,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2269 112),Z6254,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3321,(R Z7105 u83 83),Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4374,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1772,Z5242,Z1772,Z1772⟩,⟨(R u48 Z2459 48),Z6594,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3514,Z7249,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z187,Z3847,(R Z7590 u83 83),Z187⟩,⟨(R u96 Z1236 96),Z4604,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2016,Z5745,Z2016,Z2016⟩,⟨Z2959,(R (R Z6834 u89 89) u118 118),Z2959,Z2959⟩⟩,⟨⟨Z380,Z4062,(R (R Z7726 u89 89) u118 118),Z380⟩,⟨(R u96 Z1446 96),Z4900,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2184 u110 110),(R Z6078 u116 116),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3133,(R Z6989 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z599,Z4242,Z599,Z599⟩,⟨(R u96 Z1608 96),Z5120,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2312,(R Z6414 u83 83),Z2312,Z2312⟩,⟨Z3373,(R Z7139 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z942,Z4424,Z942,Z942⟩,⟨Z1828,Z5272,Z1828,Z1828⟩,⟨(R u112 Z2484 112),(R Z6665 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3561,Z7276,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3872,(R Z7609 u83 83),(R Z268 u5 5)⟩,⟨(R u18 Z1315 18),Z4674,(R u18 Z1315 18),(R u18 Z1315 18)⟩,⟨(R u48 Z2045 48),Z5813,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2990,(R Z6858 u118 118),Z2990,Z2990⟩⟩,⟨⟨Z475,Z4102,Z7752,Z475⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4932,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2218,Z6133,Z2218,Z2218⟩,⟨Z3180,(R Z7017 u118 118),Z3180,Z3180⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4286,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u96 Z1650 96),Z5173,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2352 48),(R Z6448 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3418,(R Z7162 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z1014,Z4466,Z1014,Z1014⟩,⟨(R Z1868 u116 116),Z5368,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6723,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3639,(R Z7343 u89 89),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3706,Z7369,(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4526,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1930,Z5537,Z1930,Z1930⟩,⟨(R (R Z2757 u50 50) u53 53),Z6757,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z308,Z3988,(R Z7690 u89 89),Z308⟩,⟨Z1374,Z4734,Z1374,Z1374⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5934 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3032,(R Z6906 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z530,Z4164,Z7795,Z530⟩,⟨(R u96 Z1549 96),Z5056,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2241,Z6202,Z2241,Z2241⟩,⟨Z3260,Z7061,Z3260,Z3260⟩⟩,⟨⟨Z743,Z4338,Z743,Z743⟩,⟨(R (R Z1736 u33 33) u50 50),Z5215,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R Z6552 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3463,(R Z7224 u83 83),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z146,Z3764,Z7397,Z146⟩,⟨(R u32 Z1206 32),Z4568,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1990,Z5704,Z1990,Z1990⟩,⟨(R Z2865 u55 55),(R Z6809 u83 83),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z348 u67 67),Z4030,(R Z7709 u89 89),(R Z348 u67 67)⟩,⟨(R u32 Z1418 32),Z4773,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2162,Z6030,Z2162,Z2162⟩,⟨(R Z3099 u116 116),(R Z6964 u83 83),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R Z563 u67 67),Z4206,Z7830,(R Z563 u67 67)⟩,⟨(R u32 Z1580 32),Z5075,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2279 112),Z6262,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3325,(R (R Z7122 u89 89) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4386,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1783,Z5257,Z1783,Z1783⟩,⟨(R u48 Z2465 48),(R Z6610 u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3521,Z7254,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3858,(R Z7595 u83 83),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),Z4622,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2020 119),Z5757,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6839,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z386,Z4070,(R Z7735 u116 116),Z386⟩,⟨(R u96 Z1456 96),Z4907,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,Z6092,Z2189,Z2189⟩,⟨Z3143,Z6994,Z3143,Z3143⟩⟩,⟨⟨Z606,Z4258,Z606,Z606⟩,⟨(R u32 Z1631 32),Z5137,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2332,(R Z6418 u83 83),Z2332,Z2332⟩,⟨Z3380,Z7145,Z3380,Z3380⟩⟩,⟨⟨(R u51 Z954 51),Z4434,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1843,Z5298,Z1843,Z1843⟩,⟨(R u113 Z2508 113),(R Z6680 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3579,(R Z7282 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z276,Z3877,(R (R Z7613 u83 83) u118 118),Z276⟩,⟨(R u18 Z1327 18),Z4686,(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨(R u112 Z2058 112),Z5835,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2994,(R Z6863 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R Z484 u9 9),Z4114,(R Z7758 u116 116),(R Z484 u9 9)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z4946,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2225,Z6142,Z2225,Z2225⟩,⟨Z3191,(R Z7028 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u13 Z680 13),Z4294,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1654 96),Z5186,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2362 48),(R Z6500 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3432,(R Z7177 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z4478,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨Z1873,Z5417,Z1873,Z1873⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6731,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3658,(R (R Z7347 u89 89) u116 116),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3715,Z7375,(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4536,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1943,Z5601,Z1943,Z1943⟩,⟨(R u119 Z2823 119),Z6762,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z318,Z4002,(R Z7695 u89 89),Z318⟩,⟨Z1383,Z4744,Z1383,Z1383⟩,⟨(R Z2133 u73 73),Z5963,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z3047 u115 115),(R Z6911 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z534 u9 9),Z4174,(R (R Z7803 u116 116) u118 118),(R Z534 u9 9)⟩,⟨(R u96 Z1559 96),Z5060,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),Z6224,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7096 u83 83) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z771 u77 77),Z4348,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1759,Z5226,Z1759,Z1759⟩,⟨(R u112 Z2434 112),Z6571,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,(R Z7239 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3826,(R (R Z7581 u83 83) u89 89),Z159⟩,⟨(R u32 Z1215 32),Z4582,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,Z5720,Z2004,Z2004⟩,⟨(R u113 Z2921 113),(R (R Z6813 u83 83) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z353,Z4042,(R Z7715 u89 89),Z353⟩,⟨(R u32 Z1425 32),Z4802,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2170,Z6038,Z2170,Z2170⟩,⟨(R Z3104 u116 116),(R Z6969 u83 83),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z586,Z4218,(R (R Z7835 u116 116) u118 118),Z586⟩,⟨(R u96 Z1600 96),Z5091,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2286 112),(R Z6274 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3331,Z7128,Z3331,Z3331⟩⟩,⟨⟨(R u18 Z897 18),Z4400,(R u18 Z897 18),(R u18 Z897 18)⟩,⟨(R Z1812 u115 115),Z5261,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2471 48),Z6628,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3536,(R Z7260 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3862,(R (R Z7599 u83 83) u116 116),(R u65 Z233 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4638,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2025,Z5782,Z2025,Z2025⟩,⟨Z2978,(R Z6843 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z398,Z4078,Z7741,Z398⟩,⟨Z1466,Z4913,Z1466,Z1466⟩,⟨Z2204,Z6105,Z2204,Z2204⟩,⟨Z3153,Z7001,Z3153,Z3153⟩⟩,⟨⟨Z617,Z4268,Z617,Z617⟩,⟨(R u32 Z1642 32),Z5142,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2342 u110 110),(R (R Z6425 u83 83) u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3392,(R Z7152 u116 116),Z3392,Z3392⟩⟩,⟨⟨Z989,Z4444,Z989,Z989⟩,⟨Z1848,Z5306,Z1848,Z1848⟩,⟨(R u113 Z2516 113),Z6702,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3616,(R Z7322 u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z283,Z3881,(R (R (R Z7618 u83 83) u116 116) u118 118),Z283⟩,⟨(R (R Z1355 u82 82) u89 89),Z4696,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2067 112),Z5862,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2998,(R Z6872 u116 116),Z2998,Z2998⟩⟩,⟨⟨Z504,Z4126,(R Z7770 u116 116),Z504⟩,⟨(R u32 Z1521 32),Z4979,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2229,(R Z6150 u118 118),Z2229,Z2229⟩,⟨Z3211,(R Z7042 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R (R Z720 u77 77) u110 110),Z4310,(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨(R u96 Z1658 96),Z5194,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),(R (R Z6512 u89 89) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3437,Z7181,Z3437,Z3437⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4492,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5453,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u51 Z2637 51),Z6738,(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3665,Z7353,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3680,Z7360,(R u65 Z30 65)⟩,⟨(R u21 (R u18 Z1096 18) 21),Z4506,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨Z1920,Z5480,Z1920,Z1920⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6746,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨(R Z294 u66 66),Z3886,(R (R Z7625 u83 83) u118 118),(R Z294 u66 66)⟩,⟨Z1360,Z4718,Z1360,Z1360⟩,⟨(R u112 Z2076 112),Z5868,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3009,(R Z6890 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R Z511 u66 66),Z4142,Z7781,(R Z511 u66 66)⟩,⟨(R u32 Z1532 32),Z5003,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2234,Z6168,Z2234,Z2234⟩,⟨(R Z3236 u55 55),Z7050,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u13 Z736 13),Z4322,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨Z1712,Z5203,Z1712,Z1712⟩,⟨(R u48 Z2407 48),(R Z6530 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3447,(R (R Z7216 u83 83) u89 89),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,Z7382,(R u1 Z99 1)⟩,⟨(R u21 Z1160 21),Z4550,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1963,Z5658,Z1963,Z1963⟩,⟨(R u119 (R Z2835 u115 115) 119),Z6771,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z330,Z4014,(R (R Z7700 u89 89) u118 118),Z330⟩,⟨(R (R Z1408 u83 83) u89 89),Z4762,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2141,(R Z5986 u89 89),Z2141,Z2141⟩,⟨Z3075,(R Z6921 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z544,Z4192,(R Z7810 u118 118),Z544⟩,⟨(R u32 Z1573 32),Z5066,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2259 48),(R Z6242 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7101 u83 83) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z777,Z4366,Z777,Z777⟩,⟨Z1765,Z5237,Z1765,Z1765⟩,⟨(R u48 Z2456 48),(R Z6580 u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3500,(R Z7245 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z184,Z3831,(R (R Z7587 u83 83) u89 89),Z184⟩,⟨(R u96 Z1229 96),Z4596,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2013 119),Z5740,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u113 Z2936 113),(R Z6830 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z377,Z4056,(R (R Z7721 u89 89) u116 116),Z377⟩,⟨(R u96 Z1440 96),Z4848,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2178,Z6065,Z2178,Z2178⟩,⟨Z3121,(R Z6985 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z593,Z4234,Z593,Z593⟩,⟨(R u96 Z1605 96),Z5101,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u13 Z2305 13),Z6290,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3352,Z7135,Z3352,Z3352⟩⟩,⟨⟨(R (R u18 (R Z907 u17 17) 18) u50 50),Z4414,(R (R u18 (R Z907 u17 17) 18) u50 50),(R (R u18 (R Z907 u17 17) 18) u50 50)⟩,⟨Z1820,Z5266,Z1820,Z1820⟩,⟨(R u112 Z2481 112),Z6652,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3557,Z7270,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z262,Z3869,(R Z7605 u83 83),Z262⟩,⟨(R u18 Z1312 18),Z4662,(R u18 Z1312 18),(R u18 Z1312 18)⟩,⟨(R u48 Z2039 48),Z5809,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2986,(R Z6851 u118 118),Z2986,Z2986⟩⟩,⟨⟨Z459,Z4094,(R Z7748 u116 116),Z459⟩,⟨(R u21 Z1484 21),Z4923,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2212,(R Z6126 u89 89),Z2212,Z2212⟩,⟨Z3163,Z7008,Z3163,Z3163⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4278,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u96 Z1647 96),Z5147,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2349 48),(R Z6441 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3399,(R (R Z7158 u116 116) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u18 Z1001 18),Z4454,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R Z1865 u116 116),Z5357,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z6718 u83 83),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3632,(R (R Z7327 u83 83) u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3701,(R Z7365 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u21 (R u18 Z1102 18) 21),Z4516,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨Z1925,Z5505,Z1925,Z1925⟩,⟨Z2749,(R Z6753 u89 89),Z2749,Z2749⟩⟩,⟨⟨(R Z299 u66 66),Z3982,(R Z7632 u83 83),(R Z299 u66 66)⟩,⟨Z1371,Z4730,Z1371,Z1371⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z5902 u83 83),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u51 Z3019 51),(R Z6896 u118 118),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z519,Z4154,(R Z7786 u116 116),Z519⟩,⟨(R u96 Z1546 96),Z5028,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2238,(R Z6190 u89 89),Z2238,Z2238⟩,⟨(R u119 Z3252 119),Z7058,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u13 Z740 13),Z4332,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1730,Z5212,Z1730,Z1730⟩,⟨(R u48 Z2411 48),Z6536,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3455,(R Z7220 u83 83),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R Z7387 u116 116),(R u1 Z103 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4562,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5679,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2840,Z6778,Z2840,Z2840⟩⟩,⟨⟨Z341,Z4024,(R Z7705 u89 89),Z341⟩,⟨(R (R Z1412 u83 83) u89 89),Z4769,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2156,(R Z6006 u116 116),Z2156,Z2156⟩,⟨Z3082,(R (R Z6960 u83 83) u89 89),Z3082,Z3082⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4200,(R (R Z7818 u116 116) u118 118),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1577 32),Z5070,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2273 112),Z6255,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3322,(R Z7106 u83 83),Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4378,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u51 Z1773 51),Z5247,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2460 48),Z6604,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3515,Z7250,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3848,(R (R Z7591 u83 83) u116 116),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z4606,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2017 119),Z5746,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2962,(R Z6836 u89 89),Z2962,Z2962⟩⟩,⟨⟨Z382,Z4064,(R Z7730 u89 89),Z382⟩,⟨(R u96 Z1450 96),Z4903,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2185 u110 110),(R Z6080 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3134,(R Z6990 u89 89),Z3134,Z3134⟩⟩,⟨⟨Z600,Z4246,Z600,Z600⟩,⟨(R u32 Z1628 32),Z5122,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u13 Z2313 13),(R Z6415 u83 83),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3375,(R Z7140 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u51 Z943 51),Z4426,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1831,Z5279,Z1831,Z1831⟩,⟨(R u112 Z2485 112),(R Z6668 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3564,(R (R Z7278 u116 116) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3874,(R Z7610 u83 83),(R Z270 u5 5)⟩,⟨(R u18 Z1316 18),Z4678,(R u18 Z1316 18),(R u18 Z1316 18)⟩,⟨(R u48 Z2047 48),Z5814,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2991,Z6860,Z2991,Z2991⟩⟩,⟨⟨Z477,Z4104,Z7753,Z477⟩,⟨(R (R Z1514 u85 85) u89 89),Z4939,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2219,Z6134,Z2219,Z2219⟩,⟨Z3181,(R (R Z7022 u116 116) u118 118),Z3181,Z3181⟩⟩,⟨⟨Z671,Z4288,Z671,Z671⟩,⟨(R u96 Z1651 96),Z5183,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2359 48),(R Z6494 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3424,(R Z7164 u118 118),Z3424,Z3424⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4468,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R Z1869 u116 116),Z5381,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z6725 u116 116),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3641,(R Z7344 u89 89),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3708,Z7370,(R u1 Z42 1)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4530,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1931,Z5583,Z1931,Z1931⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6758 u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z3990,(R (R Z7691 u89 89) u116 116),Z309⟩,⟨Z1375,Z4736,Z1375,Z1375⟩,⟨Z2110,Z5954,Z2110,Z2110⟩,⟨Z3035,Z6907,Z3035,Z3035⟩⟩,⟨⟨Z531,Z4166,Z7796,Z531⟩,⟨(R u96 Z1556 96),Z5057,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2242,(R Z6210 u116 116),Z2242,Z2242⟩,⟨Z3264,(R Z7062 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z749,Z4342,Z749,Z749⟩,⟨(R (R Z1737 u33 33) u50 50),Z5216,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6568,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3464,(R Z7225 u83 83),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z148,Z3810,(R (R Z7578 u83 83) u89 89),Z148⟩,⟨(R u32 Z1209 32),Z4570,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1998 u55 55),Z5706,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2866,(R Z6810 u83 83),Z2866,Z2866⟩⟩,⟨⟨(R Z349 u67 67),Z4032,(R Z7710 u89 89),(R Z349 u67 67)⟩,⟨(R u32 Z1419 32),Z4775,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2164,Z6033,Z2164,Z2164⟩,⟨(R Z3100 u116 116),(R (R Z6965 u83 83) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4210,Z7831,(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1581 32),Z5076,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2280 112),(R Z6270 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,(R Z7125 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4390,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1784 51),Z5258,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2466 48),(R Z6612 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3522,Z7255,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3859,(R Z7596 u83 83),(R Z192 u67 67)⟩,⟨(R u96 Z1245 96),Z4626,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2021,Z5759,Z2021,Z2021⟩,⟨(R (R Z2970 u50 50) u57 57),Z6840,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z389,Z4072,(R Z7736 u118 118),Z389⟩,⟨(R u96 Z1457 96),Z4910,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2198,Z6094,Z2198,Z2198⟩,⟨Z3147,(R Z6995 u116 116),Z3147,Z3147⟩⟩,⟨⟨Z613,Z4262,Z613,Z613⟩,⟨(R u32 Z1636 32),Z5138,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2333,(R Z6420 u83 83),Z2333,Z2333⟩,⟨Z3384,(R Z7146 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u51 Z955 51),Z4436,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1844,Z5303,Z1844,Z1844⟩,⟨(R u113 Z2509 113),(R Z6684 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,(R Z7284 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z277,Z3878,(R Z7615 u83 83),Z277⟩,⟨Z1330,Z4690,Z1330,Z1330⟩,⟨(R u112 Z2061 112),Z5837,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2995,(R Z6864 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z497,Z4118,(R Z7760 u118 118),Z497⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4955,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2226,Z6144,Z2226,Z2226⟩,⟨(R Z3206 u118 118),(R Z7029 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z697,Z4298,Z697,Z697⟩,⟨(R u96 Z1655 96),Z5191,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2363 48),(R Z6501 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3433,Z7178,Z3433,Z3433⟩⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z4482,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5432,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6732,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3660,(R (R Z7348 u89 89) u118 118),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3716,Z7376,(R u1 Z89 1)⟩,⟨(R (R Z1147 u82 82) u118 118),Z4538,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1950,Z5603,Z1950,Z1950⟩,⟨(R u119 Z2827 119),Z6763,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z320,Z4006,(R Z7696 u89 89),Z320⟩,⟨Z1385,Z4751,Z1385,Z1385⟩,⟨(R Z2134 u73 73),Z5966,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z3049 u115 115),(R Z6912 u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z535 u9 9),Z4178,(R Z7805 u116 116),(R Z535 u9 9)⟩,⟨(R u96 Z1560 96),Z5062,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2249 48),Z6225,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7097 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z772 u77 77),Z4350,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1760 u66 66),Z5228,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2435 112),Z6572,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3491,(R Z7240 u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z160,Z3827,(R (R (R Z7582 u83 83) u89 89) u116 116),Z160⟩,⟨(R u32 Z1216 32),Z4586,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2006 119),Z5723,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2924 113),(R Z6815 u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z354,Z4046,(R Z7716 u89 89),Z354⟩,⟨(R u32 Z1426 32),Z4804,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2171,(R Z6050 u83 83),Z2171,Z2171⟩,⟨Z3105,(R Z6970 u83 83),Z3105,Z3105⟩⟩,⟨⟨Z587,Z4222,(R (R Z7836 u116 116) u118 118),Z587⟩,⟨(R u96 Z1601 96),Z5093,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2287 112),(R Z6276 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3333,Z7129,Z3333,Z3333⟩⟩,⟨⟨(R u18 Z900 18),Z4402,(R u18 Z900 18),(R u18 Z900 18)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5262,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),(R Z6630 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3540,Z7262,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3863,(R (R Z7600 u83 83) u118 118),(R (R Z244 u77 77) u85 85)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4642,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2030,Z5785,Z2030,Z2030⟩,⟨Z2979,Z6846,Z2979,Z2979⟩⟩,⟨⟨Z401,Z4080,(R Z7742 u116 116),Z401⟩,⟨(R u13 Z1476 13),Z4915,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2205,Z6106,Z2205,Z2205⟩,⟨Z3155,(R Z7003 u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u13 Z621 13),Z4270,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1643 96),Z5143,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2343 u77 77) u110 110),(R (R Z6426 u83 83) u116 116),(R (R Z2343 u77 77) u110 110),(R (R Z2343 u77 77) u110 110)⟩,⟨Z3393,(R Z7153 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u18 Z990 18),Z4446,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1851,Z5309,Z1851,Z1851⟩,⟨(R u113 Z2517 113),Z6708,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3617,(R Z7323 u83 83),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z287,Z3882,(R (R Z7620 u83 83) u116 116),Z287⟩,⟨(R Z1356 u89 89),Z4700,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2070 112),Z5864,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,(R Z6873 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4128,Z7774,(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1522 32),Z4980,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2230,(R Z6152 u118 118),Z2230,Z2230⟩,⟨(R Z3232 u55 55),Z7043,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4312,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5195,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2403 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3439,(R Z7182 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4494,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1899,Z5455,Z1899,Z1899⟩,⟨Z2645,Z6741,Z2645,Z2645⟩,⟨Z3666,Z7354,Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38905 ok38905)
