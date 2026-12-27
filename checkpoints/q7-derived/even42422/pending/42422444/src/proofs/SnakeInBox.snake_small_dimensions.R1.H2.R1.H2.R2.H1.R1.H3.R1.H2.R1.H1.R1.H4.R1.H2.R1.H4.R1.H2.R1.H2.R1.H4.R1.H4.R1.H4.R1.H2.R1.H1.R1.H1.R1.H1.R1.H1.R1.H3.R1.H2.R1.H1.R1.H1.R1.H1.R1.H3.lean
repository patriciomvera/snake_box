import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s26857 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 774711499381112872) (lf 548875) (lf 548875)) (node (lf 64324987412517) (lf 9372026947921477763116) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 78074452492296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827377979499) (lf 1125982378402398230) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 113260302041231) (lf 7379409277394614468624) (lf 113260302041231) (lf 113260302041231)) (node (lf 16980091061) (lf 88519813136392) (lf 16980091061) (lf 16980091061)) (node (lf 16846119123) (lf 891789696731086860) (lf 16846119123) (lf 16846119123)) (node (lf 3547567) (lf 7248166948) (lf 3547567) (lf 3547567))) (node (node (lf 17044376608779) (lf 6862900449926877265948) (lf 17044376608779) (lf 17044376608779)) (node (lf 1026937276964839556) (lf 107756703195156) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 23757406274) (lf 82472901722126) (lf 23757406274) (lf 23757406274)) (node (lf 3473729) (lf 945863681135755332) (lf 3473729) (lf 3473729))) (node (node (lf 12215238824) (lf 8043555122140730982430) (lf 12215238824) (lf 12215238824)) (node (lf 14832738445) (lf 115459526115378) (lf 14832738445) (lf 14832738445)) (node (lf 16577896691) (lf 3355738132) (lf 16577896691) (lf 16577896691)) (lf 3211639))) (node (node (node (lf 92919001391241) (lf 1080958476085649452) (lf 92919001391241) (lf 92919001391241)) (node (lf 16577405111) (lf 9298113875234985246772) (lf 16577405111) (lf 16577405111)) (node (lf 119311441748119) (lf 891787497707880456) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 7248052250) (lf 2072701) (lf 2072701))) (node (node (lf 7674638256168252833928) (lf 7896107262643771342864) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292319) (lf 725162012774154252) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 1125976880844062732) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 1044950569250865188) (lf 3178773) (lf 3178773))) (node (node (lf 51129237069845) (lf 6641602571436743295004) (lf 51129237069845) (lf 51129237069845)) (node (lf 1646665) (lf 141304022384660) (lf 1646665) (lf 1646665)) (node (lf 2023655) (lf 1098956382188896270) (lf 2023655) (lf 2023655)) (node (lf 3457353) (lf 9224471022924181962820) (lf 3457353) (lf 3457353))) (node (node (lf 7181017099) (lf 9150422816960100646942) (lf 7181017099) (lf 7181017099)) (node (lf 5436448841) (lf 13154656324) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028053) (lf 891820483057057812) (lf 139104933028053) (lf 139104933028053)) (lf 3375485))) (node (node (node (lf 42333143932939) (lf 954863182198366262) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416622761) (lf 8043744288718243676218) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 1098953083654127624) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634616894) (lf 1044942872669356058) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1252047977422454807) (lf 7379409281792660979736) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1548449) (lf 1157559254048997388) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 7748515293456293724172) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 107759387836466) (lf 3375389) (lf 3375389))) (node (node (lf 34636696870927) (lf 9371756723147742019612) (lf 34636696870927) (lf 34636696870927)) (node (lf 114912455614601) (lf 107762944606234) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803241) (lf 9224254820455253835790) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 137452242026566) (lf 3318163) (lf 3318163))) (node (node (lf 11812577420) (lf 7822230227550390878248) (lf 11812577420) (lf 11812577420)) (node (lf 12470404365078758056002) (lf 1126008769299300422) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1684415537923154006) (lf 14093533204) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 900799095143686160))) (node (node (node (lf 918828892453707908) (lf 1135026961187029059) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 137451705696443) (lf 9372026973210245202010) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 1044909887589253128) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 1126015363751493658) (lf 3162371) (lf 3162371))) (node (node (lf 963870386419859607) (lf 9150395792063801491480) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1459208065542299714) (lf 9529729038) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1827037) (lf 9003056020057410568204) (lf 1827037) (lf 1827037)) (node (lf 3244331) (lf 15570108466) (lf 3244331) (lf 3244331))) (node (node (lf 270367) (lf 8043735265026314502172) (lf 270367) (lf 270367)) (node (lf 15772377295) (lf 17247387684) (lf 15772377295) (lf 15772377295)) (node (lf 68726792478797) (lf 137448483930126) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309929) (lf 16509747308) (lf 3309929) (lf 3309929))) (node (node (lf 11879702697) (lf 7896107278036934131756) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 141303619682412) (lf 1744981) (lf 1744981)) (node (lf 9372063017957162926262) (lf 82466727739414) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 774704902311346204)))) (node (node (node (node (lf 9463472261) (lf 918826688061136936) (lf 9463472261) (lf 9463472261)) (node (lf 12617973941) (lf 7822230230848925761582) (lf 12617973941) (lf 12617973941)) (node (lf 1098999269653364932) (lf 882780298318872584) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69827243499579) (lf 9224254824853300346902) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1187857) (lf 7379454313390888255504) (lf 1187857) (lf 1187857)) (node (lf 4228341815) (lf 945844441561317384) (lf 4228341815) (lf 4228341815)) (node (lf 6241869901) (lf 9395404812) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 891820483057057828) (lf 3326217) (lf 3326217))) (node (node (lf 50029725442059) (lf 7822131141761518780444) (lf 50029725442059) (lf 50029725442059)) (node (lf 12027664488512367419458) (lf 115459526115348) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1925351) (lf 945833992576516110) (lf 1925351) (lf 1925351)) (node (lf 3178821) (lf 1044942872938086468) (lf 3178821) (lf 3178821))) (node (node (lf 1384489) (lf 7822230222052832739358) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 1318962) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 127550328438804) (lf 16577880275) (lf 16577880275)) (lf 3375481))) (node (node (node (lf 756688309946753156) (lf 837765192699297838) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1107989974287310998) (lf 9371846809433940754486) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804653068499) (lf 1107960283042889736) (lf 135804653068499) (lf 135804653068499)) (node (lf 114852675792889672658288700) (lf 137447141048346) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46731190542357) (lf 9371846788543219826704) (lf 46731190542357) (lf 46731190542357)) (node (lf 516157) (lf 141296639705100) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 945832893064970252) (lf 16980353229) (lf 16980353229)) (node (lf 3211543) (lf 127550597431332) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736280084) (lf 8043555121041219354652) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 40136939708425) (lf 88520752775190) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 1044913185855258638) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457357) (lf 9002956972751445442630) (lf 3457357) (lf 3457357))) (node (node (lf 1342130966965370924) (lf 8043681222930297585694) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436416017) (lf 1126007669787672644) (lf 5436416017) (lf 5436416017)) (node (lf 139104664461493) (lf 13153894420) (lf 139104664461493) (lf 139104664461493)) (lf 3473789))) (node (node (node (lf 42334217805837) (lf 954865381221621818) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622809) (lf 9371927876426256826426) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 107761266884616) (lf 5973401625) (lf 5973401625)) (node (lf 9445881521099733975230) (lf 1107993268392067098) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100615582834835) (lf 7379454317788934766616) (lf 100615582834835) (lf 100615582834835)) (node (lf 2105529) (lf 141296773791758) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 9002893890470824935436) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 945864778902454322) (lf 3359007) (lf 3359007))) (node (node (lf 52231030431767) (lf 9371765730346996776988) (lf 52231030431767) (lf 52231030431767)) (node (lf 128107132035269) (lf 127554154201114) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063144) (lf 9002902898769591320590) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473761) (lf 14093746258) (lf 3473761) (lf 3473761))) (node (node (lf 1433647) (lf 9372026945722454507560) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 14094180434) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672183) (lf 15570108436) (lf 140204444672183) (lf 140204444672183)) (lf 774702703288090648))) (node (node (node (lf 25840603766799) (lf 7379382255796850196496) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124077) (lf 9372081032898448162936) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 9127690248) (lf 16711884953) (lf 16711884953)) (node (lf 3227907) (lf 1126027458379579418) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346069) (lf 7379535382582227583000) (lf 48929945346069) (lf 48929945346069)) (node (lf 125907840344261) (lf 1098966829294845966) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826977) (lf 1125976880844734476) (lf 1826977) (lf 1826977)) (node (lf 3162419) (lf 137447141638194) (lf 3162419) (lf 3162419))) (node (node (lf 1319071) (lf 9150566931048665137180) (lf 1319071) (lf 1319071)) (node (lf 15705260236) (lf 115459526115364) (lf 15705260236) (lf 15705260236)) (node (lf 68727060930605) (lf 10066509844) (lf 68727060930605) (lf 68727060930605)) (lf 3285391)) (node (node (lf 11879686289) (lf 7896125292435443646508) (lf 11879686289) (lf 11879686289)) (node (lf 64327672045589) (lf 16375881844) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950812216) (lf 10066542614) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 981870486714081308)))) (node (node (node (node (lf 1122313) (lf 810742495423397932) (lf 1122313) (lf 1122313)) (node (lf 16376103093) (lf 9371765743541136310324) (lf 16376103093) (lf 16376103093)) (node (lf 65426781003847) (lf 74774038609928) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140459) (lf 115458787917846) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 26939175854089) (lf 7527055287578597376016) (lf 26939175854089) (lf 26939175854089)) (node (lf 8523341879) (lf 141296371859464) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 76968230076428) (lf 8389369941) (lf 8389369941)) (node (lf 3326221) (lf 13153894436) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 9150296715071022415900) (lf 50031738740763) (lf 50031738740763)) (node (lf 118211393167559) (lf 17247862804) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580645) (lf 1098956382188814350) (lf 16443580645) (lf 16443580645)) (node (lf 3293509) (lf 13154222148) (lf 3293509) (lf 3293509))) (node (node (lf 10920940896786848227336) (lf 8043600158137004769310) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 14966972615) (lf 141303753916466) (lf 14966972615) (lf 14966972615)) (node (lf 68727597867061) (lf 107756703334420) (lf 68727597867061) (lf 68727597867061)) (lf 3473785))) (node (node (node (lf 900812294652559497) (lf 963865983540813870) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639541) (lf 9371909859828724056118) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 1044909887320260616) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245757) (lf 127550328553498) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1243039680132481045) (lf 5829873772398985314328) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 96718788214909369626001440) (lf 945844441829752844) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 1098955282677268492) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 137447141638180) (lf 3408153) (lf 3408153))) (node (node (lf 103364831715468) (lf 7527055294175667142684) (lf 103364831715468) (lf 103364831715468)) (node (lf 99135164195684672269221896) (lf 141297311383574) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361843598065704) (lf 1125977980355887118) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3277139) (lf 127556637229126) (lf 3277139) (lf 3277139))) (node (node (lf 1417261) (lf 8043744273325080887326) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 1044943976006484038) (lf 16174948559) (lf 16174948559)) (node (lf 9298276040563618513076) (lf 1044943972181000212) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 1116994970222878778) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228341787) (lf 9372081006510169096264) (lf 4228341787) (lf 4228341787)) (node (lf 8120901705) (lf 7748524298456525225992) (lf 8120901705) (lf 8120901705)) (node (lf 1056895) (lf 108858899480602) (lf 1056895) (lf 1056895))) (node (node (lf 118209782161559) (lf 7379481339386699038744) (lf 118209782161559) (lf 118209782161559)) (node (lf 9445588753034933305504) (lf 88520215904270) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 9002902897670079692812) (lf 778329) (lf 778329)) (node (lf 3227941) (lf 1098987168514752562) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614550798350) (lf 8855274910680699322396) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 128106595131529) (lf 2105370) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052578913616040) (lf 1044913186124136462) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162467) (lf 135254024044626) (lf 3162467) (lf 3162467))) (node (node (lf 104465417232526) (lf 7822230229749414133804) (lf 104465417232526) (lf 104465417232526)) (node (lf 133605361377491) (lf 1157560358258262098) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204310421719) (lf 134148204101652) (lf 140204310421719) (lf 140204310421719)) (lf 837753098071392280))) (node (node (node (lf 43433863667727) (lf 6420169578360718196752) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107765) (lf 137449759055994) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844770185298) (lf 137448081276936) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3293443) (lf 137447141638170) (lf 3293443) (lf 3293443))) (node (node (lf 84628054252200188107210760) (lf 8043681219631762702360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 125908377247941) (lf 88520752545812) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810593) (lf 882783596853755918) (lf 1810593) (lf 1810593)) (node (lf 3309875) (lf 1126034055449444402) (lf 3309875) (lf 3309875))) (node (node (lf 29140078370853) (lf 9372080982320913285148) (lf 29140078370853) (lf 29140078370853)) (node (lf 59929625468997) (lf 2105380) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788191944845393964) (lf 108856348983316) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3482023)) (node (node (lf 16174686353) (lf 9150539918246993887276) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400518164) (lf 16778272890) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775554777) (lf 82470620135446) (lf 136905775554777) (lf 136905775554777)) (lf 774706001822973982)))) (node (node (node (node (lf 1188989886728896521) (lf 927836086473351212) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 65424633258007) (lf 8043681235024925491252) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 8559964864919107715080) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372081034555501002938) (lf 3355738138) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 79724190736521) (lf 7822257235954015617040) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819325103) (lf 1125988426656464904) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 1044912086343434252) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 1044943972181000228) (lf 3440913) (lf 3440913))) (node (node (lf 10404369013426501148682) (lf 6641584557038233780252) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 117661570236615) (lf 141303619682324) (lf 117661570236615) (lf 117661570236615)) (node (lf 16577798375) (lf 891790796242845710) (lf 16577798375) (lf 16577798375)) (node (lf 3260743) (lf 134153572876356) (lf 3260743) (lf 3260743))) (node (node (lf 1044936280432255112) (lf 7822257243650597011486) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 999913480378695822) (lf 945863684692525124) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1675407239156768820) (lf 7248166932) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3219847))) (node (node (node (lf 1812062219) (lf 1144009971319988270) (lf 1812062219) (lf 1812062219)) (node (lf 12416639157) (lf 8043681238323460374586) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 945830694041829384) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606779068) (lf 135247849472026) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 47830836387863) (lf 7379400274593406222360) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564833) (lf 88520082161676) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 76973062111244) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 1108019656671526948) (lf 3522841) (lf 3522841))) (node (node (lf 990895282853224588) (lf 7379508363183486566428) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 119310502125765) (lf 10804822042) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835899593) (lf 882783599538503694) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424597) (lf 1098987168515063878) (lf 3424597) (lf 3424597))) (node (node (lf 59927477723173) (lf 9371927861033094037534) (lf 59927477723173) (lf 59927477723173)) (node (lf 16174948553) (lf 13288874054) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040562678857908) (lf 1107994367903711252) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 711647910458277904))) (node (node (node (lf 774704907479523460) (lf 1117002666804314179) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8254873627) (lf 9372026969911710318676) (lf 8254873627) (lf 8254873627)) (node (lf 14564384969) (lf 9076689871766028861448) (lf 14564384969) (lf 14564384969)) (node (lf 2105599) (lf 1044950569250865178) (lf 2105599) (lf 2105599))) (node (node (lf 118209782210711) (lf 7527082313574408159256) (lf 118209782210711) (lf 118209782210711)) (node (lf 1613893) (lf 945844441963970574) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 115458116829196) (lf 729169) (lf 729169)) (node (lf 3424553) (lf 14093533234) (lf 3424553) (lf 3424553))) (node (node (lf 999903581619609750) (lf 7822320292945868685340) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8560262142083443753096) (lf 141303753916442) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1007723) (lf 1098956382189486094) (lf 1007723) (lf 1007723)) (node (lf 3309923) (lf 1108013059601694824) (lf 3309923) (lf 3309923))) (node (node (lf 3288670225) (lf 7379535393577343860780) (lf 3288670225) (lf 3288670225)) (node (lf 981902380739747986) (lf 1157559260223012968) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9372063017957968363734) (lf 16509747220) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1116976278525206552))) (node (node (node (lf 96217938927759) (lf 7600761199080276983824) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107373) (lf 88519813005320) (lf 12685107373) (lf 12685107373)) (node (lf 16846135515) (lf 76967558938636) (lf 16846135515) (lf 16846135515)) (node (lf 3416479) (lf 107756703334436) (lf 3416479) (lf 3416479))) (node (node (lf 972865490711134344) (lf 9372080980121890029592) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1026937276964864197) (lf 10804822036) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2105553) (lf 78072573493262) (lf 2105553) (lf 2105553)) (node (lf 3350935) (lf 108864805060676) (lf 3350935) (lf 3350935))) (node (node (lf 160532187676709) (lf 6862963501421172195358) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027432133) (lf 137449758998564) (lf 14027432133) (lf 14027432133)) (node (lf 111225898279994892218925104) (lf 213012) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3277173)) (node (node (lf 168229171789875) (lf 9298122878036193493036) (lf 168229171789875) (lf 168229171789875)) (node (lf 134705007206611) (lf 630578717978099720) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854497302812229816) (lf 891795194289471510) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 927828389891956766))))) (node (node (node (node (node (lf 17314627594) (lf 783718698635870248) (lf 17314627594) (lf 17314627594)) (node (lf 64324987412501) (lf 9298276000423524368428) (lf 64324987412501) (lf 64324987412501)) (node (lf 990910679573217476) (lf 74768535683080) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827377979483) (lf 7305793441184017317910) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 113261375783055) (lf 7526983229984559317008) (lf 113261375783055) (lf 113261375783055)) (node (lf 12684992669) (lf 88519813251080) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967399051474) (lf 945832893064839180) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3383707) (lf 409636) (lf 3383707) (lf 3383707))) (node (node (lf 32437673631771) (lf 7379409283991684235292) (lf 32437673631771) (lf 32437673631771)) (node (lf 1630279) (lf 107762944606228) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 78067741704206) (lf 1892581) (lf 1892581)) (node (lf 3506497) (lf 115461874925636) (lf 3506497) (lf 3506497))) (node (node (lf 15436464296) (lf 7379481342685233922078) (lf 15436464296) (lf 15436464296)) (node (lf 114912724033677) (lf 141302814277682) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846332147) (lf 107756703219732) (lf 16846332147) (lf 16846332147)) (lf 3228023))) (node (node (node (lf 110511187435657) (lf 1116987273641484332) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819292311) (lf 9372026952319524274228) (lf 12819292311) (lf 12819292311)) (node (lf 135804250415303) (lf 1044909887320178696) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084845) (lf 294938) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161207443) (lf 8043681215233716191248) (lf 14161207443) (lf 14161207443)) (node (lf 17114325175) (lf 1157507577001721868) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 76969169682444) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 115455969345572) (lf 3277077) (lf 3277077))) (node (node (lf 51129237069837) (lf 6862963500321660567580) (lf 51129237069837) (lf 51129237069837)) (node (lf 44535120453701) (lf 88520752578582) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892551) (lf 882783596854001678) (lf 1892551) (lf 1892551)) (node (lf 3490121) (lf 8560235114981610897478) (lf 3490121) (lf 3490121))) (node (node (lf 7181131823) (lf 9297996769550045495326) (lf 7181131823) (lf 7181131823)) (node (lf 7583965261) (lf 17248583748) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028021) (lf 945863679390810132) (lf 139104933028021) (lf 139104933028021)) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 1144014369366499382) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622837) (lf 8855419042361449857082) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 1125974681821003784) (lf 5973401685) (lf 5973401685)) (node (lf 14093889002893577273406) (lf 107759387836442) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1252047979033067543) (lf 7895918115857467949080) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 2105533) (lf 1107974028415385612) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 8560172032700990390284) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 13153894450) (lf 3391773) (lf 3391773))) (node (node (lf 52228882915343) (lf 6863008536317934354460) (lf 52228882915343) (lf 52228882915343)) (node (lf 128107668906183) (lf 108862456250394) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 7748524301755060109326) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375457) (lf 9224480031222948347974) (lf 3375457) (lf 3375457))) (node (node (lf 103365905588364) (lf 9371765736944066543656) (lf 103365905588364) (lf 103365905588364)) (node (lf 1522263958689046594) (lf 1044950573076250706) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1684412239320891446) (lf 1098993765584617492) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 1080943082922860560))) (node (node (node (lf 7527046286980976582788) (lf 1117024657037197379) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16778756283) (lf 9372081016405773746266) (lf 16778756283) (lf 16778756283)) (node (lf 14564368537) (lf 127552476479496) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 127550597431322) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 9297969744653746339864) (lf 1253401) (lf 1253401)) (node (lf 1459212463588810818) (lf 10805690382) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 1827033) (lf 9396125708) (lf 1827033) (lf 1827033)) (node (lf 3260715) (lf 1099005860212703282) (lf 3260715) (lf 3260715))) (node (node (lf 270365) (lf 9298122869240100470812) (lf 270365) (lf 270365)) (node (lf 128657491869900) (lf 107762944606244) (lf 128657491869900) (lf 128657491869900)) (node (lf 68726792478765) (lf 9224470993237368012814) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178861) (lf 16778215532) (lf 3178861) (lf 3178861))) (node (node (lf 11879702673) (lf 8855337969871575646252) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158341) (lf 135250735710316) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372058511608756486326) (lf 882787994900316182) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 819740898585133084)))) (node (node (node (node (lf 13221568645) (lf 1080956277062393896) (lf 13221568645) (lf 13221568645)) (node (lf 134153036562613) (lf 8043618181331607306286) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269854716100) (lf 891787497707831304) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 13946306041455445884986) (lf 891795196839772182) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 9346855575561) (lf 6420241635954756255760) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341791) (lf 1044923633363648520) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 1098955282677137420) (lf 8389369947) (lf 8389369947)) (node (lf 3178765) (lf 945863679390810148) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 7895918118056491204636) (lf 50031738724379) (lf 50031738724379)) (node (lf 1468216364308684866) (lf 127554154201108) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1990887) (lf 1044913185855062030) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 127556503011396) (lf 3195205) (lf 3195205))) (node (node (lf 26940786647049) (lf 7896017198347805163550) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448519) (lf 2105394) (lf 14027448519) (lf 14027448519)) (node (lf 16846315731) (lf 7248052244) (lf 16846315731) (lf 16846315731)) (lf 3408249))) (node (node (node (lf 900803498022609028) (lf 900815587818102830) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3825655833) (lf 9371864823832450269238) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 74770146426888) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852675792889672121417788) (lf 107756703334426) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46732801155093) (lf 7600977371862391160848) (lf 46732801155093) (lf 46732801155093)) (node (lf 516153) (lf 88520081686540) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 1044912086343516172) (lf 14832738461) (lf 14832738461)) (node (lf 3277079) (lf 15570108452) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663781805736280076) (lf 9297933718055750565916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 882794047717539862) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 78072573739022) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162451) (lf 9076743949046417866822) (lf 3162451) (lf 3162451))) (node (node (lf 1342130966160048138) (lf 7600977379558972555294) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 7583965201) (lf 945864778902454305) (lf 7583965201) (lf 7583965201)) (node (lf 139104664330421) (lf 1098986069003108372) (lf 139104664330421) (lf 139104664330421)) (lf 3506557))) (node (node (node (lf 9887652997286160605194) (lf 963872580610580538) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1531963) (lf 9372026955618059157562) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 9002893888271801679880) (lf 5973385289) (lf 5973385289)) (node (lf 1153061709118423230) (lf 1126007667169984538) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 118207768879251) (lf 6641602569237720039448) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450145) (lf 88520215707662) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 7748524300655548481548) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 1044943972181000242) (lf 3408159) (lf 3408159))) (node (node (lf 86440483642843358226989070) (lf 7822257242551085383708) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 114912455598217) (lf 141302814277658) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855486620552901755048) (lf 9224263827654508593166) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490145) (lf 1098993765584830546) (lf 3490145) (lf 3490145))) (node (node (lf 3288719375) (lf 9372080988917983051816) (lf 3288719375) (lf 3288719375)) (node (lf 118211795902611) (lf 17248698450) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775440087) (lf 1099005860212703252) (lf 136905775440087) (lf 136905775440087)) (lf 783709902542848024))) (node (node (node (lf 43432789811215) (lf 7895891089861657165840) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124061) (lf 10805583892) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 1098953083654602760) (lf 1794139) (lf 1794139)) (node (lf 3252619) (lf 884762) (lf 3252619) (lf 3252619))) (node (node (lf 31337759301641) (lf 8043618169236979400728) (lf 31337759301641) (lf 31337759301641)) (node (lf 112713432342661) (lf 1157559254183215118) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810649) (lf 78067070566414) (lf 1810649) (lf 1810649)) (node (lf 3195187) (lf 16375513138) (lf 3195187) (lf 3195187))) (node (node (lf 1319069) (lf 9298140883638609985564) (lf 1319069) (lf 1319069)) (node (lf 15705260238) (lf 141302814277668) (lf 15705260238) (lf 15705260238)) (node (lf 62129722466349) (lf 2416132116) (lf 62129722466349) (lf 62129722466349)) (lf 3408241)) (node (node (lf 16174686381) (lf 8855355984270085161004) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 17248977012) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445145505848) (lf 1125982378402201622) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1116978477548462108)))) (node (node (node (node (lf 22541666230281) (lf 837764093187670060) (lf 22541666230281) (lf 22541666230281)) (node (lf 134153036562613) (lf 7822257255745224917044) (lf 134153036562613) (lf 134153036562613)) (node (lf 47834326425623) (lf 9126969352) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067032763) (lf 10067214358) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 82209907429036952849072140) (lf 7379508356586416799760) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228243487) (lf 10805641224) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 76969169600524) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 1098986069003108388) (lf 3211535) (lf 3211535))) (node (node (lf 10404224882845128286218) (lf 9297870667660967264284) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 127007486189767) (lf 1318932) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241477) (lf 1125977980355690510) (lf 15638241477) (lf 15638241477)) (node (lf 3342661) (lf 1098986069003436100) (lf 3342661) (lf 3342661))) (node (node (lf 89464347826477860678565896) (lf 9371765731446508404766) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13893165199) (lf 137449758998578) (lf 13893165199) (lf 13893165199)) (node (lf 66528305913909) (lf 108856349179924) (lf 66528305913909) (lf 66528305913909)) (lf 3506553))) (node (node (node (lf 1006739467) (lf 1080959575597277230) (lf 1006739467) (lf 1006739467)) (node (lf 3825541145) (lf 9372026953419035902006) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 9127100424) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153060609606975708) (lf 7248166938) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1243039680132513813) (lf 6346382606463792283672) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1564861) (lf 1157540562351046668) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 882782497342373900) (lf 8523604059) (lf 8523604059)) (node (lf 3424537) (lf 16375513124) (lf 3424537) (lf 3424537))) (node (node (lf 120957017759884) (lf 7600842270470639566876) (lf 120957017759884) (lf 120957017759884)) (node (lf 99135754527527676485877768) (lf 10805755926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915977) (lf 7305793436785970806798) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293523) (lf 9003056051943247773766) (lf 3293523) (lf 3293523))) (node (node (lf 3020201997) (lf 8855419026968287068190) (lf 3020201997) (lf 3020201997)) (node (lf 14027448465) (lf 1157552660871446598) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618382004) (lf 108858899480596) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3408255))) (node (node (node (lf 112710479126669) (lf 1135009369000796218) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959840795) (lf 9372026965513663807564) (lf 3959840795) (lf 3959840795)) (node (lf 5973286937) (lf 891787500258377736) (lf 5973286937) (lf 5973286937)) (node (lf 1056893) (lf 13288128538) (lf 1056893) (lf 1056893))) (node (node (lf 100615985488019) (lf 6715425574329711493144) (lf 100615985488019) (lf 100615985488019)) (node (lf 565315) (lf 882794047180668942) (lf 565315) (lf 565315)) (node (lf 778321) (lf 9224263826554996965388) (lf 778321) (lf 778321)) (node (lf 3260709) (lf 1126008766681628722) (lf 3260709) (lf 3260709))) (node (node (lf 86441664369572614550765582) (lf 9150422815860589019164) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8560262142083443769540) (lf 134151224066074) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 9003056021156922195982) (lf 1925227) (lf 1925227)) (node (lf 3195235) (lf 137453047332946) (lf 3195235) (lf 3195235))) (node (node (lf 3288703017) (lf 9150395803058917769260) (lf 3288703017) (lf 3288703017)) (node (lf 120410953375891) (lf 127554154233960) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204310323415) (lf 135247849947156) (lf 140204310323415) (lf 140204310323415)) (lf 900803493190197272))) (node (node (node (lf 9961448981879765196810) (lf 6641530507245635469328) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4094009373) (lf 725156514947497992) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844770185242) (lf 639588114645499916) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3318163) (lf 16375513114) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252200188107194376) (lf 9298059816646293913624) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 117111747289221) (lf 141297310679060) (lf 117111747289221) (lf 117111747289221)) (node (lf 1777873) (lf 891790796242714638) (lf 1777873) (lf 1777873)) (node (lf 3326259) (lf 1126035154961088562) (lf 3326259) (lf 3326259))) (node (node (lf 1315079681447624741) (lf 6641584558137745408030) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 59928551661581) (lf 134151224066084) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 115454224056340) (lf 1974385) (lf 1974385)) (lf 3506545)) (node (node (lf 32439284441139) (lf 9298113870836938735660) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311307530437) (lf 17249026170) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641238745) (lf 10066624534) (lf 136905641238745) (lf 136905641238745)) (lf 783713201077731358)))) (node (node (node (node (lf 1188989886728962057) (lf 954857684640227372) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 93696104730989123407855638) (lf 7822338320538517733428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 74769206820872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372081034554964132026) (lf 107756703219738) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7674566190327676371080) (lf 8043618164838932889616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819325087) (lf 725157614727577612) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 76973061914636) (lf 14832853205) (lf 14832853205)) (node (lf 3457297) (lf 108858899480612) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 6862945485923151052828) (lf 1286173) (lf 1286173)) (node (lf 126457663258823) (lf 135250735710228) (lf 126457663258823) (lf 126457663258823)) (node (lf 15638257863) (lf 945833992576598030) (lf 15638257863) (lf 15638257863)) (node (lf 3293511) (lf 135253084520516) (lf 3293511) (lf 3293511))) (node (node (lf 3959808045) (lf 7896044219945569435678) (lf 3959808045) (lf 3959808045)) (node (lf 5436465225) (lf 1044942876494856260) (lf 5436465225) (lf 5436465225)) (node (lf 1675405039931916340) (lf 409620) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3244411))) (node (node (node (lf 122891) (lf 837768491234181172) (lf 122891) (lf 122891)) (node (lf 12416639145) (lf 8043699252721969889338) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 1044909887320375304) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609204125884) (lf 137447141163034) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 47832447000599) (lf 8043483061248158040088) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105535) (lf 141296640294924) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 9395650572) (lf 6375989279) (lf 6375989279)) (node (lf 3244315) (lf 891820483057057842) (lf 3244315) (lf 3244315))) (node (node (lf 17044242358287) (lf 7822230220953321111580) (lf 17044242358287) (lf 17044242358287)) (node (lf 128106595147973) (lf 17247272986) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899561) (lf 107761669537806) (lf 136904835899561) (lf 136904835899561)) (node (lf 3539285) (lf 1107994367904022598) (lf 3539285) (lf 3539285))) (node (node (lf 59926403915789) (lf 9372026940224896368670) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399313) (lf 17248600134) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 1126008766681628692) (lf 2023543) (lf 2023543)) (lf 756683906732064784))) (node (node (node (lf 918820095555379332) (lf 1080976068271767619) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12752224443) (lf 9372081013107238862932) (lf 12752224443) (lf 12752224443)) (node (lf 16711885015) (lf 8560235080896750436360) (lf 16711885015) (lf 16711885015)) (node (lf 2105597) (lf 115455969345562) (lf 2105597) (lf 2105597))) (node (node (lf 819742003801809042) (lf 7822230218754297856024) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 46734412161093) (lf 1044923633766301710) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056857) (lf 9002956940865608237068) (lf 1056857) (lf 1056857)) (node (lf 3506473) (lf 1098993765584617522) (lf 3506473) (lf 3506473))) (node (node (lf 999903581619609742) (lf 8043681221830785957916) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 14698537165) (lf 137449758998554) (lf 14698537165) (lf 14698537165)) (node (lf 2056427) (lf 1125977980356362254) (lf 2056427) (lf 2056427)) (node (lf 3342691) (lf 1126027458379612264) (lf 3342691) (lf 3342691))) (node (node (lf 7583703081) (lf 7527109346167288709164) (lf 7583703081) (lf 7583703081)) (node (lf 1089988771796639890) (lf 1108013062487457896) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9372063017957968363702) (lf 16778215444) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1134990677303123992))) (node (node (node (lf 113811198713999) (lf 8043483056850111528976) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107357) (lf 141296371138568) (lf 12685107357) (lf 12685107357)) (node (lf 14967070931) (lf 76968230027276) (lf 14967070931) (lf 14967070931)) (node (lf 3449251) (lf 108856349179940) (lf 3449251) (lf 3449251))) (node (node (lf 972878685320454294) (lf 6346391615862070296604) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 954875284611965060) (lf 17247272980) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1712289) (lf 9529622542) (lf 1712289) (lf 1712289)) (node (lf 3375425) (lf 9002902928456405270596) (lf 3375425) (lf 3375425))) (node (node (lf 12282355881) (lf 7379472335485979164702) (lf 12282355881) (lf 12282355881)) (node (lf 14027432077) (lf 141304022384676) (lf 14027432077) (lf 14027432077)) (node (lf 140753663492304) (lf 134148203429908) (lf 140753663492304) (lf 140753663492304)) (lf 3309941)) (node (node (lf 168229171806259) (lf 9298140892434703007788) (lf 168229171806259) (lf 168229171806259)) (node (lf 134704470319301) (lf 7748263089678137262088) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445854497302006923448) (lf 1044917583901769750) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 981871586225709086))))) (node (node (node (node (node (lf 1204357) (lf 837761894164414504) (lf 1204357) (lf 1204357)) (node (lf 64325255864357) (lf 9372080991117006307372) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269854716114) (lf 74769206771720) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827377979451) (lf 882787997585014806) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 927837191354318991) (lf 7895918111459421437968) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16980091053) (lf 882794046778015752) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 1044912086343385100) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 134148203626532) (lf 3178761) (lf 3178761))) (node (node (lf 50029859676187) (lf 7526983236581629083676) (lf 50029859676187) (lf 50029859676187)) (node (lf 47834058006599) (lf 107760797122580) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 78068681228302) (lf 1925349) (lf 1925349)) (node (lf 3522881) (lf 9002956971651933814852) (lf 3522881) (lf 3522881))) (node (node (lf 15436529832) (lf 6862999530218191224862) (lf 15436529832) (lf 15436529832)) (node (lf 121509793800333) (lf 10805411890) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 108856349065236) (lf 16443662547) (lf 16443662547)) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 1135001672419401772) (lf 110512261177481) (lf 110512261177481)) (node (lf 16577454263) (lf 9372080995515052818484) (lf 16577454263) (lf 16577454263)) (node (lf 119311441649815) (lf 9127018504) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366109) (lf 134148203511834) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14094090387) (lf 9150485859658302554128) (lf 14094090387) (lf 14094090387)) (node (lf 12819226783) (lf 88520081489932) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 882782497342259212) (lf 16980353237) (lf 16980353237)) (node (lf 3293461) (lf 14093533220) (lf 3293461) (lf 3293461))) (node (node (lf 33537050976269) (lf 7379472334386467536924) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964805) (lf 88520752660502) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 891790796242960398) (lf 1908841) (lf 1908841)) (node (lf 3539273) (lf 945864780647383110) (lf 3539273) (lf 3539273))) (node (node (lf 7181131787) (lf 9371783745845017919518) (lf 7181131787) (lf 7181131787)) (node (lf 5436448785) (lf 1098986072023400516) (lf 5436448785) (lf 5436448785)) (node (lf 136905641074869) (lf 1044942872669356052) (lf 136905641074869) (lf 136905641074869)) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 900822184887869498) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416524441) (lf 9150566947541339553850) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 7748515291257270468616) (lf 5973401673) (lf 5973401673)) (node (lf 14093889002893308837950) (lf 13153894426) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1252047979033116695) (lf 8043492068447412797464) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1515697) (lf 1125988426924900364) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 882782500026875916) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 1098986069003108402) (lf 3440925) (lf 3440925))) (node (node (lf 52231030431771) (lf 7379517370382741323804) (lf 52231030431771) (lf 52231030431771)) (node (lf 119310502125705) (lf 115459526115354) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835670185) (lf 891790798793261070) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408225) (lf 1044950569519480914) (lf 3408225) (lf 3408225))) (node (node (lf 12617883788) (lf 8043618178033072422952) (lf 12617883788) (lf 12617883788)) (node (lf 1522266157712302146) (lf 115459526328402) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1684415537855774774) (lf 1126015363751493652) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 1116971880478695440))) (node (node (node (lf 1171471) (lf 1135039055815114819) (lf 1171471) (lf 1171471)) (node (lf 16778772667) (lf 9372063014101892137072) (lf 16778772667) (lf 16778772667)) (node (lf 16711885001) (lf 9076842994153359736840) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 15570108442) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 7379517368183718068248) (lf 13745439023113) (lf 13745439023113)) (node (lf 1459212463857246274) (lf 9530515470) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1827025) (lf 1098955282677858316) (lf 1827025) (lf 1827025)) (node (lf 3309867) (lf 884786) (lf 3309867) (lf 3309867))) (node (node (lf 270361) (lf 9371909845535072895004) (lf 270361) (lf 270361)) (node (lf 14631420108) (lf 108862456250404) (lf 14631420108) (lf 14631420108)) (node (lf 59930564993069) (lf 82465788182548) (lf 59930564993069) (lf 59930564993069)) (node (lf 3244397) (lf 1126035154961088620) (lf 3244397) (lf 3244397))) (node (node (lf 16174686383) (lf 9150485875051465343020) (lf 16174686383) (lf 16174686383)) (node (lf 46734814781461) (lf 141303753916524) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 891795194289274902) (lf 2039929) (lf 2039929)) (lf 918820090991370268)))) (node (node (node (node (lf 13221601413) (lf 1116985074618228776) (lf 13221601413) (lf 13221601413)) (node (lf 134153036562613) (lf 7600959373956556062766) (lf 134153036562613) (lf 134153036562613)) (node (lf 1761367) (lf 945830694041583624) (lf 1761367) (lf 1761367)) (node (lf 13946297033705294348346) (lf 108861718052886) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 26939175854093) (lf 7600833256674315042832) (lf 26939175854093) (lf 26939175854093)) (node (lf 8523341883) (lf 1157552656710696968) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 1107962482066096140) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 1044942872669356068) (lf 3244301) (lf 3244301))) (node (node (lf 32437673615371) (lf 8043492070646436053020) (lf 32437673615371) (lf 32437673615371)) (node (lf 1468220762355195970) (lf 141302814277652) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1990891) (lf 78072573542414) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 9003056050843736145988) (lf 3227973) (lf 3227973))) (node (node (lf 57727112224777) (lf 8043591150937750011934) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448463) (lf 134151224066098) (lf 14027448463) (lf 14027448463)) (node (lf 2007157) (lf 294932) (lf 2007157) (lf 2007157)) (lf 3424633))) (node (node (node (lf 900812294115631236) (lf 918829986596020270) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8120639543) (lf 9371873831031705026614) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 882780298319003656) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792886373586534460) (lf 108856349179930) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46732801187861) (lf 9372026932528314974224) (lf 46732801187861) (lf 46732801187861)) (node (lf 516145) (lf 882794047046451212) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 76973061996556) (lf 16980353181) (lf 16980353181)) (node (lf 3326231) (lf 884772) (lf 3326231) (lf 3326231))) (node (node (lf 85837127663781805736230924) (lf 6862972507520915324956) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729259970569) (lf 1044923634303172630) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 9529868302) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195219) (lf 9224317901636362715206) (lf 3195219) (lf 3195219))) (node (node (lf 1342130966965354506) (lf 8043699237328807100446) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 14027448525) (lf 945864784204152902) (lf 14027448525) (lf 14027448525)) (node (lf 134705544077493) (lf 1126007667169984532) (lf 134705544077493) (lf 134705544077493)) (lf 3539325))) (node (node (node (lf 9887797121270329483274) (lf 981886979388497978) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4094124059) (lf 9298113886230101524552) (lf 4094124059) (lf 4094124059)) (node (lf 8120901717) (lf 9076680864566774104072) (lf 8120901717) (lf 8120901717)) (node (lf 1153061708849987774) (lf 945864778902454298) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 100615985504407) (lf 6862963498122637312024) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105521) (lf 88520215789582) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 891789699281633292) (lf 17114587343) (lf 17114587343)) (node (lf 3178789) (lf 108858899480626) (lf 3178789) (lf 3178789))) (node (node (lf 86441664234464075638292494) (lf 7896044218846057807900) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 128107668906181) (lf 10805411866) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150634525732254580904) (lf 945833994321805326) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3514795) (lf 1126015363751706706) (lf 3514795) (lf 3514795))) (node (node (lf 4228243471) (lf 7527055302971760164908) (lf 4228243471) (lf 4228243471)) (node (lf 120410819158163) (lf 1098993768604794962) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775440055) (lf 1126027458379579412) (lf 136905775440055) (lf 136905775440055)) (lf 810731500307120152))) (node (node (node (lf 43433863553039) (lf 5829873768000938803216) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107771) (lf 141302814277665) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 1107960283043561480) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260675) (lf 134148204101658) (lf 3260675) (lf 3260675))) (node (node (lf 48929945346057) (lf 7822320290746845429784) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377215173) (lf 1107974028549603342) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810641) (lf 78067741655054) (lf 1810641) (lf 1810641)) (node (lf 3227955) (lf 16509747250) (lf 3227955) (lf 3227955))) (node (node (lf 1319065) (lf 9371927859933582409756) (lf 1319065) (lf 1319065)) (node (lf 1679437) (lf 17247862820) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 3355656212) (lf 68726792233005) (lf 68726792233005)) (lf 3441009)) (node (node (lf 11879653521) (lf 9150503889449974857772) (lf 11879653521) (lf 11879653521)) (node (lf 102762089264516544363790356) (lf 17248993398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643749955257345633878072) (lf 882787994900398102) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1134992876326379548)))) (node (node (node (node (lf 40133852274697) (lf 900814488306475052) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 8043618184630142189620) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 1098953083653881864) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372081034555501134042) (lf 1125982378402873366) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 82209907429036952849072136) (lf 7379517363785671557136) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8523341855) (lf 1098966828892192776) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 882782497342177292) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 1107993268392067108) (lf 3244303) (lf 3244303))) (node (node (lf 10404368998033204142090) (lf 9371657643955939688476) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 127008023060679) (lf 2105364) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 78068681310222) (lf 16443547845) (lf 16443547845)) (node (lf 3162439) (lf 1107993268392394820) (lf 3162439) (lf 3162439))) (node (node (lf 15637881001) (lf 7379535385880762466334) (lf 15637881001) (lf 15637881001)) (node (lf 14966972559) (lf 141304022384690) (lf 14966972559) (lf 14966972559)) (node (lf 68727329169461) (lf 115454224252948) (lf 68727329169461) (lf 68727329169461)) (lf 3539321))) (node (node (node (lf 1812045835) (lf 1116988373153112110) (lf 1812045835) (lf 1812045835)) (node (lf 8120639529) (lf 9372062982216054931510) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 1098953083654012936) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153060609606975676) (lf 409626) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1237015) (lf 6641530511643681980440) (lf 1237015) (lf 1237015)) (node (lf 1564857) (lf 1044923633632083980) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 945832893065084940) (lf 6376087583) (lf 6376087583)) (node (lf 3473689) (lf 16509747236) (lf 3473689) (lf 3473689))) (node (node (lf 120958896832669) (lf 6715425576528734748700) (lf 120958896832669) (lf 120958896832669)) (node (lf 99135754527527676485861384) (lf 1157559254720086038) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 7748515294555805351950) (lf 128108608430249) (lf 128108608430249)) (node (lf 3342675) (lf 9224416980828165046342) (lf 3342675) (lf 3342675))) (node (node (lf 7315234853) (lf 9150566932148176764958) (lf 7315234853) (lf 7315234853)) (node (lf 14027432137) (lf 108862456561734) (lf 14027432137) (lf 14027432137)) (node (lf 9150688575524852891828) (lf 13288128532) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3506559))) (node (node (node (lf 112711552868493) (lf 1144016568389754938) (lf 112711552868493) (lf 112711552868493)) (node (lf 8254873651) (lf 9372081008709192351820) (lf 8254873651) (lf 8254873651)) (node (lf 8120901657) (lf 108860778528776) (lf 8120901657) (lf 8120901657)) (node (lf 1056889) (lf 1098987168514752538) (lf 1056889) (lf 1056889))) (node (node (lf 118208171532435) (lf 6862999526919656341528) (lf 118208171532435) (lf 118208171532435)) (node (lf 581699) (lf 1157532865903755278) (lf 581699) (lf 581699)) (node (lf 761945) (lf 8560235083095773691916) (lf 761945) (lf 761945)) (node (lf 3309861) (lf 1044950569250865202) (lf 3309861) (lf 3309861))) (node (node (lf 855771900802154638) (lf 9297996768450533867548) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 7969930299079227113608) (lf 141303619682330) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8255283307) (lf 9224416950041839468558) (lf 8255283307) (lf 8255283307)) (node (lf 3228003) (lf 15570141288) (lf 3228003) (lf 3228003))) (node (node (lf 3288702993) (lf 9297969755648862617644) (lf 3288702993) (lf 3288702993)) (node (lf 133605092909203) (lf 141302814310504) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204310323383) (lf 137447141638164) (lf 140204310323383) (lf 140204310323383)) (lf 981868287690825752))) (node (node (node (lf 9961593097067841052682) (lf 6862891436130552741904) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8389107757) (lf 1157502079175065608) (lf 8389107757) (lf 8389107757)) (node (lf 14832853203) (lf 639588120148426764) (lf 14832853203) (lf 14832853203)) (node (lf 3326211) (lf 16509747226) (lf 3326211) (lf 3326211))) (node (node (lf 119307280507017) (lf 7822338305145354944536) (lf 119307280507017) (lf 119307280507017)) (node (lf 125907840311429) (lf 10804740116) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105561) (lf 945833992576466958) (lf 2105561) (lf 2105561)) (node (lf 3359031) (lf 7748524331441874059332) (lf 3359031) (lf 3359031))) (node (node (lf 160531650773029) (lf 6862945487022662680606) (lf 160531650773029) (lf 160531650773029)) (node (lf 12249052440094493409292) (lf 141303619682340) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 62129722695729) (lf 127550328356884) (lf 62129722695729) (lf 62129722695729)) (lf 3539313)) (node (node (lf 1378133375436881971) (lf 8855401020266358947884) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134704738771155) (lf 1126034058066739316) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641107641) (lf 1098960780235407382) (lf 136905641107641) (lf 136905641107641)) (lf 810734798842003486)))) (node (node (node (node (lf 92919001325701) (lf 963864884029186092) (lf 92919001325701) (lf 92919001325701)) (node (lf 11437512784544570728470) (lf 9371864822732938641460) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 119311441748167) (lf 74770146344968) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298289549712696230074) (lf 108856349065242) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7674638256168252850316) (lf 7600959357463881646096) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325179) (lf 88520081440780) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 9395453964) (lf 14832853197) (lf 14832853197)) (node (lf 3490065) (lf 13288128548) (lf 3490065) (lf 3490065))) (node (node (lf 15944730714125) (lf 7379454319987958022172) (lf 15944730714125) (lf 15944730714125)) (node (lf 126458200129735) (lf 141303753916436) (lf 126458200129735) (lf 126458200129735)) (node (lf 1908967) (lf 78072573624334) (lf 1908967) (lf 1908967)) (node (lf 3342663) (lf 137452107808836) (lf 3342663) (lf 3342663))) (node (node (lf 3959791627) (lf 8043618172535514284062) (lf 3959791627) (lf 3959791627)) (node (lf 7583965263) (lf 107762944933956) (lf 7583965263) (lf 7583965263)) (node (lf 1675407238955171892) (lf 134148203626516) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3277179))) (node (node (node (lf 221195) (lf 900818886352986164) (lf 221195) (lf 221195)) (node (lf 12416639129) (lf 8043708259921224646714) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 74774038855688) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 891820483057057818) (lf 2089087) (lf 2089087))) (node (node (lf 47832447049751) (lf 6641539518842936737816) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548473) (lf 10805673996) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 1098955282677383180) (lf 8523603999) (lf 8523603999)) (node (lf 3277083) (lf 945863679390810162) (lf 3277083) (lf 3277083))) (node (node (lf 34636696870935) (lf 8043591149838238384156) (lf 34636696870935) (lf 34636696870935)) (node (lf 110514274869385) (lf 10804936730) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474212521) (lf 9002893891570336563214) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424599) (lf 1126008766681940038) (lf 3424599) (lf 3424599))) (node (node (lf 103365905588364) (lf 9372080983420424912926) (lf 103365905588364) (lf 103365905588364)) (node (lf 16174948497) (lf 1098987171535028294) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 1044950569250865172) (lf 69827109511255) (lf 69827109511255)) (lf 774698305241579536))) (node (node (node (lf 918828891648401540) (lf 1117004865827602499) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 137451705696443) (lf 9372026971011221946454) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384921) (lf 115457848393736) (lf 14564384921) (lf 14564384921)) (node (lf 2105593) (lf 14093533210) (lf 2105593) (lf 2105593))) (node (node (lf 963857191877664914) (lf 7896017195049270280216) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11953868503918762827842) (lf 1157552657113350158) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 729121) (lf 9076743917160580661260) (lf 729121) (lf 729121)) (node (lf 3522857) (lf 1126015363751493682) (lf 3522857) (lf 3522857))) (node (node (lf 8191210140627843072142) (lf 7822338307344378200092) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15772278989) (lf 141304022384666) (lf 15772278989) (lf 15772278989)) (node (lf 68727060930667) (lf 134149948997646) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178857) (lf 134155988795496) (lf 3178857) (lf 3178857))) (node (node (lf 7583703057) (lf 8043618180232095678508) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970819895442) (lf 1126027460996972648) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9372063017957968232630) (lf 1126034055449444372) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1143997876692082712))) (node (node (node (lf 113811198828687) (lf 6346391609265000529936) (lf 113811198828687) (lf 113811198828687)) (node (lf 16980091067) (lf 725162012505718792) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356819) (lf 76969169551372) (lf 138003676356819) (lf 138003676356819)) (node (lf 3482023) (lf 115454224252964) (lf 3482023) (lf 3482023))) (node (node (lf 7969822190145161576584) (lf 6641539521041959993372) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1026932878649892996) (lf 10804936724) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9445732885817342951584) (lf 1098956382188765198) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408193) (lf 9076689904751377694788) (lf 3408193) (lf 3408193))) (node (node (lf 15503646889) (lf 7527046288075924013086) (lf 15503646889) (lf 15503646889)) (node (lf 14832738501) (lf 107762944606258) (lf 14832738501) (lf 14832738501)) (node (lf 140753663295664) (lf 135247849275412) (lf 140753663295664) (lf 140753663295664)) (lf 3342709)) (node (node (lf 1482805) (lf 9371927868729675431980) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 639585915622244360) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854496202495295672) (lf 82470620250134) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1116979577060089886))))) (node (node (node (node (node (lf 1196164) (lf 900812289283219496) (lf 1196164) (lf 1196164)) (node (lf 64324987297813) (lf 7379508373079091216430) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098997070630109380) (lf 74770146295816) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727731871803) (lf 107762206408726) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 113261375897743) (lf 8043492064049366286352) (lf 113261375897743) (lf 113261375897743)) (node (lf 16980091037) (lf 891801246032773128) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 76973061865484) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 137447141163044) (lf 3211529) (lf 3211529))) (node (node (lf 32437539397643) (lf 7600770212876601507868) (lf 32437539397643) (lf 32437539397643)) (node (lf 12027664488512367419458) (lf 108862456250388) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1990885) (lf 882783596853805070) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 9224317900536851087428) (lf 3547567) (lf 3547567))) (node (node (lf 15436529838) (lf 7379508364282998194206) (lf 15436529838) (lf 15436529838)) (node (lf 990906280989720716) (lf 17247862834) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16846348531) (lf 115454224138260) (lf 16846348531) (lf 16846348531)) (lf 3342711))) (node (node (node (lf 110512261243017) (lf 1144008871808360492) (lf 110512261243017) (lf 110512261243017)) (node (lf 16577388695) (lf 8043618185729653817398) (lf 16577388695) (lf 16577388695)) (node (lf 122609976631495) (lf 1098953083653931016) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672658419772) (lf 135247849357338) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29139004497941) (lf 9298059812248247402512) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325167) (lf 88520081571852) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 891789696731217932) (lf 14832803997) (lf 14832803997)) (node (lf 3326229) (lf 1098993765584617508) (lf 3326229) (lf 3326229))) (node (node (lf 85837127537679366701088780) (lf 7822194192156302082076) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57729259987013) (lf 141297310793750) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 945833992576712718) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391821) (lf 115462009143366) (lf 3391821) (lf 3391821))) (node (node (lf 1342104577880981514) (lf 7600959365160463040542) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 7583965257) (lf 1107993271278157892) (lf 7583965257) (lf 7583965257)) (node (lf 139104664461525) (lf 107759387836436) (lf 139104664461525) (lf 139104664461525)) (lf 3441021))) (node (node (node (lf 42334217707533) (lf 918836583665786938) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622825) (lf 9298140900131284402234) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 882780301003620360) (lf 8120901719) (lf 8120901719)) (node (lf 1153061709118619870) (lf 1098986069003108378) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 87421443301523) (lf 6641584554839210524696) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515681) (lf 88520215658510) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 107761535320076) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 1126007667169984562) (lf 3490077) (lf 3490077))) (node (node (lf 52228882882575) (lf 8043600157037493141532) (lf 52228882882575) (lf 52228882882575)) (node (lf 128106595147913) (lf 141301337702426) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 108861181181966) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440993) (lf 127557442535506) (lf 3440993) (lf 3440993))) (node (node (lf 103365905588364) (lf 9371846801737359360040) (lf 103365905588364) (lf 103365905588364)) (node (lf 1522266157846519874) (lf 141301337915474) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204444672215) (lf 127550597431316) (lf 140204444672215) (lf 140204444672215)) (lf 702645109250031640))) (node (node (node (lf 17043571204107) (lf 1144052852273938499) (lf 17043571204107) (lf 17043571204107)) (node (lf 4094124085) (lf 9372081028500401651824) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 9224416946743304585224) (lf 14564270233) (lf 14564270233)) (node (lf 3219847) (lf 1108013059601661978) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301653) (lf 9371765728147973521432) (lf 31337759301653) (lf 31337759301653)) (node (lf 117111747322053) (lf 17248141326) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 1107962482066817036) (lf 2105567) (lf 2105567)) (node (lf 3326251) (lf 134148204101682) (lf 3326251) (lf 3326251))) (node (node (lf 270353) (lf 8855419025868775440412) (lf 270353) (lf 270353)) (node (lf 15705161932) (lf 141300532297764) (lf 15705161932) (lf 15705161932)) (node (lf 68727060930637) (lf 82466727706644) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342701) (lf 137455463252086) (lf 3342701) (lf 3342701))) (node (node (lf 11879686313) (lf 9298059827641410191404) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158293) (lf 137449758998636) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440393833) (lf 82470620053526) (lf 66528440393833) (lf 66528440393833)) (lf 963856087936163868)))) (node (node (node (node (lf 107761535877253) (lf 783720897659125804) (lf 107761535877253) (lf 107761535877253)) (node (lf 16376070325) (lf 7822239241346715402292) (lf 16376070325) (lf 16376070325)) (node (lf 52232641470535) (lf 1044909887320129544) (lf 52232641470535) (lf 52232641470535)) (node (lf 13946306040904549089338) (lf 9224263832052555104278) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 44531361898509) (lf 7379481334988652527632) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228309023) (lf 88519813726216) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 1125976880844013580) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 107759387836452) (lf 3293453) (lf 3293453))) (node (node (lf 50029859659787) (lf 8855148809891132719132) (lf 50029859659787) (lf 50029859659787)) (node (lf 1468220762757849154) (lf 10805411860) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 133056612319460) (lf 9529671694) (lf 133056612319460) (lf 133056612319460)) (node (lf 3260741) (lf 9076843027138708570180) (lf 3260741) (lf 3260741))) (node (node (lf 10920724719606218129416) (lf 6863008537417445982238) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 114912858267791) (lf 141303619682354) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867093) (lf 134148203511828) (lf 68727597867093) (lf 68727597867093)) (lf 3449251))) (node (node (node (lf 900812294652502148) (lf 927837185984978990) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825639449) (lf 9371900852629469298742) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 945830694041714696) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245789) (lf 115454224252954) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1243039678521868309) (lf 9372080975723843518480) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 499761) (lf 891801246301208588) (lf 499761) (lf 499761)) (node (lf 1826911) (lf 9395535884) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 134148204101668) (lf 3375385) (lf 3375385))) (node (node (lf 121508719730829) (lf 7379481341585722294300) (lf 121508719730829) (lf 121508719730829)) (node (lf 99135754527527676485877828) (lf 1157552657650221078) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621357445551554600) (lf 1098956382189010958) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3227987) (lf 1044943972449714246) (lf 3227987) (lf 3227987))) (node (node (lf 1342130966965370890) (lf 8043735266125826129950) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 14027448521) (lf 945864782056669254) (lf 14027448521) (lf 14027448521)) (node (lf 9298276040563618513108) (lf 945864778902454292) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3359103))) (node (node (node (lf 9887797121271134789642) (lf 1080966172667043898) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 34638576115739) (lf 9372026963314640552008) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973385241) (lf 9224254817156718952456) (lf 5973385241) (lf 5973385241)) (node (lf 2105473) (lf 1044943972181000218) (lf 2105473) (lf 2105473))) (node (node (lf 118208171548823) (lf 7822194189957278826520) (lf 118208171548823) (lf 118208171548823)) (node (lf 2105505) (lf 141296773922830) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 108861046964236) (lf 14966972575) (lf 14966972575)) (node (lf 3195173) (lf 13288128562) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614550798358) (lf 8043618171436002656284) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 119310502109321) (lf 1318938) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579047833768) (lf 115458251046926) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3539297) (lf 134154512400466) (lf 3539297) (lf 3539297))) (node (node (lf 12819226767) (lf 6862999537914772619308) (lf 12819226767) (lf 12819226767)) (node (lf 133604958691475) (lf 1108000967859552338) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905775308983) (lf 884756) (lf 136905775308983) (lf 136905775308983)) (lf 819738699561877528))) (node (node (node (lf 25840603750411) (lf 6346382602065745772560) (lf 25840603750411) (lf 25840603750411)) (node (lf 4094074909) (lf 17247862817) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 134149546344456) (lf 67626072694811) (lf 67626072694811)) (node (lf 3285391) (lf 135247849947162) (lf 3285391) (lf 3285391))) (node (node (lf 84628054252200188107210772) (lf 7896107267041817853976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 117111478853765) (lf 1125988427059118094) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105565) (lf 78068681179150) (lf 2105565) (lf 2105565)) (node (lf 3277107) (lf 16778215474) (lf 3277107) (lf 3277107))) (node (node (lf 1319057) (lf 9372026939125384740892) (lf 1319057) (lf 1319057)) (node (lf 44535388872717) (lf 1318948) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429734148749316948012) (lf 107756703137812) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3457393)) (node (node (lf 16174686377) (lf 9371864818334892130348) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632852) (lf 16778535034) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554793) (lf 891795194289356822) (lf 136905775554793) (lf 136905775554793)) (lf 1144000075715338268)))) (node (node (node (node (lf 40134926082057) (lf 918828887084392492) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424767508503) (lf 7822320306140008218676) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232641372183) (lf 1125974681820758024) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372081034555501134010) (lf 137449020801046) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 82209907429036952849055752) (lf 9371765723749927010320) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325111) (lf 1157559253780561928) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 891789696731136012) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 945864778902454308) (lf 3408145) (lf 3408145))) (node (node (lf 10404369013426366930954) (lf 6346436651858344083484) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 127008023109831) (lf 134151224066068) (lf 127008023109831) (lf 127008023109831)) (node (lf 134155989721284) (lf 882783596853886990) (lf 134155989721284) (lf 134155989721284)) (node (lf 3211591) (lf 1126007667170312260) (lf 3211591) (lf 3211591))) (node (node (lf 15637749897) (lf 7527109338470707314718) (lf 15637749897) (lf 15637749897)) (node (lf 122609439662223) (lf 891820489163980868) (lf 122609439662223) (lf 122609439662223)) (node (lf 1675407239156768852) (lf 127550328553492) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3187075))) (node (node (node (lf 106507) (lf 1135002771931029550) (lf 106507) (lf 106507)) (node (lf 8120639513) (lf 9372080996614564446262) (lf 8120639513) (lf 8120639513)) (node (lf 135804116066455) (lf 882780298319118344) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 134148203626522) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30238650343447) (lf 6862891440528599253016) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564849) (lf 1157552656979132428) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 1044912086343630860) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 16778215460) (lf 3490073) (lf 3490073))) (node (node (lf 990895282853224588) (lf 6862999529118679597084) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 114912455614661) (lf 1157560354231730198) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 8560172033800502018062) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391829) (lf 13288439878) (lf 3391829) (lf 3391829))) (node (node (lf 7315234829) (lf 9298140884738121613342) (lf 7315234829) (lf 7315234829)) (node (lf 14027432081) (lf 141300532609094) (lf 14027432081) (lf 14027432081)) (node (lf 9298262528114529304756) (lf 1098987168514752532) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3539327))) (node (node (node (lf 112711552966797) (lf 1080973869248479299) (lf 112711552966797) (lf 112711552966797)) (node (lf 67623924949019) (lf 9372026966613175435342) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 9002902895471056437256) (lf 14564384981) (lf 14564384981)) (node (lf 1056881) (lf 1126008766681628698) (lf 1056881) (lf 1056881))) (node (node (lf 118209782145171) (lf 7379508360984463310872) (lf 118209782145171) (lf 118209782145171)) (node (lf 680003) (lf 891801246435426318) (lf 680003) (lf 680003)) (node (lf 761937) (lf 945832894810177548) (lf 761937) (lf 761937)) (node (lf 3326245) (lf 115455969345586) (lf 3326245) (lf 3326245))) (node (node (lf 999887088878010510) (lf 9371783744745506291740) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8560262142083443769480) (lf 135250735710234) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 893035) (lf 9530343438) (lf 893035) (lf 893035)) (node (lf 3260771) (lf 1099005860212736104) (lf 3260771) (lf 3260771))) (node (node (lf 7583703085) (lf 9371765739143089799212) (lf 7583703085) (lf 7583703085)) (node (lf 1089990970954121427) (lf 17248878696) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204310192311) (lf 16375513108) (lf 140204310192311) (lf 140204310192311)) (lf 1080947480969371672))) (node (node (node (lf 9961593105864873598986) (lf 7379400270195359711248) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389107741) (lf 725157614459142152) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139091) (lf 78074720927756) (lf 138003542139091) (lf 138003542139091)) (node (lf 3350935) (lf 16778215450) (lf 3350935) (lf 3350935))) (node (node (lf 828750302635278472) (lf 9372026936926361485336) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 125908377182341) (lf 17247191060) (lf 125908377182341) (lf 125908377182341)) (node (lf 1777825) (lf 1044913185855012878) (lf 1777825) (lf 1777825)) (node (lf 3522871) (lf 891820485607211076) (lf 3522871) (lf 3522871))) (node (node (lf 160532187643941) (lf 8043537107742221467678) (lf 160532187643941) (lf 160532187643941)) (node (lf 100344827939109294114897932) (lf 141303753916452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577380161131920359472) (lf 7247970324) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3178869)) (node (node (lf 168228903354419) (lf 9150548925446248644652) (lf 168228903354419) (lf 168228903354419)) (node (lf 121510330785989) (lf 1126035157578367094) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445854497302812360920) (lf 882787994900512790) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 837756396606275614)))) (node (node (node (node (lf 110511187370117) (lf 981879282807103532) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416639127) (lf 8043735278220454035508) (lf 12416639127) (lf 12416639127)) (node (lf 135804250415315) (lf 882780298318921736) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372076526007534436538) (lf 127550328438810) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 7674638256168252850312) (lf 7822320286348798918672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292335) (lf 141296639574028) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 1098955282677186572) (lf 16980353243) (lf 16980353243)) (node (lf 3522833) (lf 1098987168514752548) (lf 3522833) (lf 3522833))) (node (node (lf 33537051025429) (lf 8043537106642709839900) (lf 33537051025429) (lf 33537051025429)) (node (lf 126458200178887) (lf 137449758998548) (lf 126458200178887) (lf 126458200178887)) (node (lf 16577781959) (lf 9529753614) (lf 16577781959) (lf 16577781959)) (node (lf 3424585) (lf 9076897070334237114436) (lf 3424585) (lf 3424585))) (node (node (lf 7181131821) (lf 8855274911780210950174) (lf 7181131821) (lf 7181131821)) (node (lf 5436465169) (lf 141300398391364) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576213) (lf 137447141163028) (lf 139104664576213) (lf 139104664576213)) (lf 3309947))) (node (node (node (lf 1155085) (lf 837769590745808950) (lf 1155085) (lf 1155085)) (node (lf 16711622839) (lf 8043735281518988918842) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 9127215112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093889002893577470014) (lf 945863679390810138) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1252030385236410391) (lf 6862900447727854010392) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1548465) (lf 1098966829160628236) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 1125976880844259340) (lf 14967070935) (lf 14967070935)) (node (lf 3293467) (lf 1044942872669356082) (lf 3293467) (lf 3293467))) (node (node (lf 52228882915351) (lf 9150395794262824747036) (lf 52228882915351) (lf 52228882915351)) (node (lf 128107132035271) (lf 17247387674) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 9076680867865308987406) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359067) (lf 134153707094086) (lf 3359067) (lf 3359067))) (node (node (lf 12617908397) (lf 7379508369780556333096) (lf 12617908397) (lf 12617908397)) (node (lf 1728595) (lf 1107994370789785670) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 115455969345556) (lf 66528440148023) (lf 66528440148023)) (lf 783705504496336912))) (node (node (node (lf 918828892453732493) (lf 1135019264605519939) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 137451705696443) (lf 9372081014206750490710) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368585) (lf 9002956938666584981512) (lf 14564368585) (lf 14564368585)) (node (lf 2105585) (lf 1098993765584617498) (lf 2105585) (lf 2105585))) (node (node (lf 963870386017198226) (lf 8855247886883911794712) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11953868503918762827842) (lf 88520216379406) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 106390194915959185433296928) (lf 1044912086612508684) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3162411) (lf 127550597431346) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 8043699236229295472668) (lf 1318945) (lf 1318945)) (node (lf 15772377293) (lf 10804936740) (lf 15772377293) (lf 15772377293)) (node (lf 62129722712109) (lf 135249460641806) (lf 62129722712109) (lf 62129722712109)) (node (lf 3211625) (lf 16375513196) (lf 3211625) (lf 3211625))) (node (node (lf 11879702701) (lf 9297996777246626889772) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970954113170) (lf 2105452) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9150697582724241866934) (lf 82465788215318) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 711654507528044572))) (node (node (node (lf 95668115996815) (lf 6862900443329807499280) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685058221) (lf 88519813054472) (lf 12685058221) (lf 12685058221)) (node (lf 16846151899) (lf 882782497342128140) (lf 16846151899) (lf 16846151899)) (node (lf 3514795) (lf 127550328553508) (lf 3514795) (lf 3514795))) (node (node (lf 972878685320454280) (lf 6715326497336932417564) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1026937276696404100) (lf 17247387668) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 876611) (lf 7231799294908138962958) (lf 876611) (lf 876611)) (node (lf 3440961) (lf 9224263857341322543172) (lf 3440961) (lf 3440961))) (node (node (lf 15503646895) (lf 7895981169550786134046) (lf 15503646895) (lf 15503646895)) (node (lf 13758931085) (lf 108862456250418) (lf 13758931085) (lf 13758931085)) (node (lf 1153054011328954544) (lf 137447140966420) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3162487)) (node (node (lf 29140480991253) (lf 9150666019036560490540) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206597) (lf 7231763262812585050120) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056315) (lf 10066739222) (lf 2056315) (lf 2056315)) (lf 1134993975838007326))))))
set_option maxRecDepth 524288 in
private def p26857 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196c51b856913ae40ec0a480110cba28d432784f509de0b3c16482c305b20b9c517858f089a12441ce85250bda1e2c33c873707e203fc47380a9026d0e760a48011059a0b240cc41498cb2197451a865f14660b34164839d0a4a14a44e1814903311c0632c865f1466196c51b8567157601147ee41498cb2197c519865d146a0e7429489c3004a225c01388e7208e410c0a487011522275c0218fdda03a2522548c2cd0586071a380c65b0cb228dc32f8a33059a0b0c55d8569037a275a0a4c6590cbe28cc1d5865d146a11540b284ef059e0b0c01f80970d321a6c33d867d0d661c043a480f102921db609a8948829302d432d8659146e193c27382cf0576126413b84df056205240ac8992873b196432e8a350cbe28cc32d8a3709f213d4277839d0ad2159c4eb8a2b20762a4481f8387007e015402b88971292059c0ee849904ee1db434b86790d8604ac096903d0806111c22a8a3111ce0f2c7ee9040a077196432e8a3509ea0b3c1648237208e40ba548c6590cba28d4517844d0cb628dc2c7865f14660e742b38a2b0ad2275c32782cd058617b43c6867b0d3240ec816889703ba2a4281dc6590cba28d4517844d0cb628dc2c7864f0bda1e3433d86990cbe28cc1ce8567145615a44eb82cd0586410c548c1c70edb00fc02a889702ce40ea1cec6590cba28d432f8a330cb628dc3278a9117aa0d1c1a89043073a1db433d878d208e4114517858f089a17b2822c6590cba28d4548904717aa0d1c1a88b9f176e0c8442183e1208a111c18682e320933e4438a5047846a08dc4e1802711cd41165488bd5068e0d4432c865f1466410c1ce876d0cf61e3432e8a350c9e13d427785ed145b1634205439d8cb2197c519864f09f213bc273857907460e741d58a2b145a225c1c380990731410e0ed81dd1386009444b504189ea0b3c16480fea07f196432f8a330cb628dc1738a2b0ace2a441a88bd4a07b196432e8a350cbe28cc32d8a370c9e13e427a84ef059e0b0c20581350b1a25242f69037023a1e342b485670cf6275c5158699070e015444b81dd20770eac04b503984e218b209bc137129140de13b84990bda18b481ac78b20671e943d15031a05a225c009902f81fe239a816c4f9059e0b3402a80a087df0fbc7ff878a85bb0b7438986d702f140ae36a87118e821c4280dc21314212e3e5c7901b16e940a603281d0a04f1a0435c5025963a179c58644bb945a12ec4c9502385c240862808709203f1e5c3a84b55957606cc5b64ac19582196480e8b551291407627782cf058604e25aacb55023a2c6280dc1ff16311cc61e3866d80061cc43b4866ca0333dd4397501789f213d4006800906b11986001801b0cc21a163cb8684a02b10bc18f5013840e05e2495c659099a13f2491c92304da09a44954923924609d44aa50118caa111c25884dea0170ed4805500f8576139c0ad47af89be19043d78742a01b05ac09a500982d61284804500b85ce0d52804c4c109f9401e1d784c11ffa13f41ad845f060140162c382288aff197c2bf4ffd893612741804a0d95f62be416849a78dfa0ac24c1c9a700da01ac4c149a7934e01a450645e19ffa0ac22eec5dd0a1617827d8c6810e9d1aa67d886a8a00719ec3c6500182d612ac09bc057026d3ffe3d287368e9719fc3a584de9ffb1bec3d7c7b10f5d3fee3cc86a89ff311942fd46bb8f0a1aea7fbc51305fd3fd61df80a4955315142fe4aa795522a9c168427f83ce09fc0de4b7b96f22dec1684ff38a8a16ba7f8c5870a1d3fbe13f820a81ef05b407b415582d205527f6c4a90c753fae35e8fe98ed21b8a07ec16d08ce03f27f3c16d01f90a6e0b4829b02a93f963c286948c8b19443224fe38ca61264158812d0dfa3f863d286c29fbf1e143cd47638f2e1d8a3a9c7530a011aae3b486aa9fbb13e4277800700163f6e00483869fb30b34161800d038d1c6e3a0871a8dcf19a435d46778cee1b9a7ebc6710dc91cb616b872c8d271e64349466f8dde19bc7eac66d00051cb618783c70e2f1c5c3cc872c9fa70b947e8c7090cc63f3e33080028dc31c243cb86e88cd71b840ba866b0da11b5e33b86d69f0300f47b78f809f9b00341bf83009f970b34161800d06fe06fc03043c585ae0f127e4cf910e553f1e16482c304193ede2ad8fb69f0b000c7c281789f6f142c7db46a18f2e1a827e2c035023a045a7e1c2d70b22163c0fc8fb307893f063a087328eaf1d5c2804fbf8a020f143abc7571f7b1da43984fbb8676151a7dcc55b1f6f196c32c82c30576096c30b4fb585ae0f1c0fd8fb38e661d043784fb18f321baa7cdc5011f3607ea7d7c00d000d3eb60558b189f57140c32f865d09f213d428d83550aa13ea608e80b29f4f1d5c2804fa58dd23e8e3cb86cc9f433e7c7cd85009f3f08040fc468b8f2e1a2a7cec50103f23e6e3ab8f998ed21bba334c7850cd13e5e0d88f959ede06b27c9c66900053e463cb87089f1f197432c842d0bb13e3604c80829f17154c339c5010eb219c6339867100053e260bb8f8780063e1636687970cc13e0e08e804e9f0306b47bfc1b516e13df601e81ae9ef70c3c333c7170cce199633280029ef31d4c7bbc7990e2d3db62808f6d035d3dd63c286e09ee71d542804f71885e0f7a7b7c5011edb1b843c2875487830b5c1e04f6b874e076c29585769ed313e427a831106a5) (q (ReplayFast.packedGroup 6 0x288a0a4c0b50cb2197432f8a650d0223dc11b84550cb6299c32784ef059e0b0c15d8149026a16344b785e9093209dc3c4878b0d0619e437a87a3043a18a414485ff16b3097c52541498cb6196432f8a670cba299427a84ef059e0b2416180a3041a101409a8a2314b205242c88b18929329644a48a2296ab144c2a34b3182ca03cc04b86f78d661e3c34c468194de2cc405a865f0cb2196c533865d14ca193c06387010196032405189bb12de297403c85dd088e16fc116828f16b22f445c8810502063f0c2f48795043a1a0437b4b31951a001a560c7b10de92a3627a82cf0592002407f4a6f859e0b2427a80fa94a71e4c51ac74d0d6d28ce0688fe6946309dc0964a2f8b2240e250ec2310bd9271e32f8659138e149c50e49c78cbe19644e38a4e8d931ec43644a2d81e616cc0964a2b8b8a1bac3c0c7990f0128a67d981f693df2cc45c382c9057608a45f2821900f1264e32f865b0cb2264c4f78a66943b14b44e449c39396149c4e149c78a52271a508c65d0cb6196453485bf14bd27be2b58a049327197c32c899293af197c32e84950cb2299447b89c9149e14b44e1c0171519264e2b3856d140125262c88fac9283196432f8a530cb629544a08569055e27ba4a0cb8716da19644738a1d03fe2c42473c2c90586082244bc2e5108740ac0bb476d8cbe197428e81970a911dae340869e8e6f0b3432c865b14aa197c52982c3038e27bc2b48b54860f0c1c394cf790a011c2632e865b09ea13bc2d881d70b0a100a380c2cf09de0b0c09a467d89f20b3c16680250141198e81082e48b731d4428045b38d861e9435845798cfa1dba2a8c2c90586153e2c68212897700240e344958aa2140c2a743778bda0cd43c882758ee21c820ebc5b90a0e16ca0a4c0ab0152250209bc009000d01e632c865f1466197451a865b146e01e44eb856903ae0ddc5f040798cb2075c32e8a350cb628dc16482c30976196432e8a35026e239c11b81d70cbe28cc03c8a290a4e11441d3865b146e193c27c84ef17c217b42b38791145619f43908275066a052416c838684eb196409b88e700f228a40088015205a225a09bc1d704ea04dc27a84ef059e0b24205840501f63f641cec0a3000d0dde16482c3097509d60eb86590cbe28cc32e8a350cb628dc16482c313ae15a425d8be083af196432f8a330cba28d403c8a290a4e0e9c32d8a370c9e13bc16782c30b1a0abc4eb81d70ad209d42bc876b0cf21e8c31684990ed90abe16682c3037d052601f86590cbe28cc32e8a3500f228a42938451074e193c11b85ed0f1a19ec0a481650d322524028889703ba025a0a4c03f0cb2197c519865d146a01e4514852708a2196c51b864f206e0e742b3889700aa28aa09bc6590cbe28cc32e8a3500f228a4293865b146e28bc2c78137055e00347ec8ac113ae05242b48bd4855f0bfc7fb851517b104de32d8659146e197451a8a2f0b1e197c51980791452149c27c84ef05920b0c09b8a2b070e00fc157814917c215a44eb805500ae225c4a487370462406a157c4ef09f2196432d8a370cbe28cc03c8a29026e28ac1c3803f0cba28d429382c905862f542b489d700aa015c44b89490e6e08c41048a108293197c32e865b0a2216bc2858546826f159c16d8b9e80f3196432e8a350cbe28cc32d8a3709f213d40a48011026e28ac2b38079145e163c5f082af06b22e7c28885af0b0a2f1c1f28b10855f197432d82c90586145410485b880f313e40a4801109ea01e41ab85250cc60b6432c865f146604dc51583a30cb628dc2b384950cba28d432782c905861c0401f83770e4e1ca433c867d0ed61ea42bc82af0c5a163425dc591203501e633182d90cb2197c519865b146e04dc515856714de0e8c24a81490022193c16682bb0a46061c380803f06ee264c39386790d2e1d1426f8079112e0774814809280f3196427c82cf059a027c03d807909751c0632c81371456052400884f9059e0b340508701112d198e0a4801109ea13e41aa86590cbe28cc32d8a37026e28ac2b384ef059e0b2458880ff0806239c0728b31014610bc06f41378292004432f865d09f213d427781370cc60b9c1ac8fab0a92144420546638cb2197c519813713860524008865b146e13d416782c90cc615a481889d68cc7196c32c8a370cba28d4517858f0cbe28cc09b89c30a520db45ea8be10a22198a09bc1490022196427c84f509de0b3c16482c3026e1c24292835905ce28bc58880ff11ce02a43b64709826e28b45f0836d17aa14f47ee866386421964421865d0cb613d427385b90b5e07f42c0858517ca2f1c5c381f70dd2198c38482e1173e0cec5db8439082228c27eec13717aa14f429a8a2d17c20524008865909ea13bc16782c905ce402c58880ff0806239c2c280e50a1e2cc41ae9014945b196432e8a350cb628dc27a84ef0b1a163c51782e7081504de0a480110cb2197c519865b146e13e427a84ef0ad240ec4eb902d112e04dc1c38359007e015c29289490e6e28bc4c98a2d0739264e0a480110cb2197451a84f5059e0b2422a902e873b196c32c8a3704ee126432f8a33075607740b3865d146a193c167839c8e6f196c32c8a3704ee126432f8a33075607740b3865d146a193c167858f089a0e762f6878b0f1a19e433d86c30d321d1c095809309be050c032900f132504de32c865f1466) (ReplayFast.packedGroup 6 0x19644b885dd0b5a289432e8a69003e1b0c528852716d62c340b880a71396008447c46c38a22196c32c865d14d2007c01285dd139616b42948a250d6305c45b5462d8a2a196c32c82cf09de0b0c548862d0272281452a8091009225c234bc65b0cb21974534801f059a0b2480b8a8d0012294447c81991385177616182c90cb6197410481d685bb02a409a8970811f197432d865909ea139c21d808f146e177416e468385ba28da33fc5810a221464287467d8a6a143a33dc42f01b9024604889408cf3002c19e82fc8c5b13e427783868b7f145434142dd8cb6196450882dd14bd15460b2823708aa03bc52985ec888f1d34363436f863e0c6428d835880f3007c32d865909ea139c16782c9057610f44f780fb0452159c03c8a1114be23e416ec0bb166d08b628a850e819f033c4b6895702222452067c0cf134a0414524414d85a60b720a5c2e7070d034e069825904a62e52069cb5d04aa2cfa068c33d0059033e08581031371033612c81ac803f197c32c84ef059e0b0c069801f027225ba065c33d005502464c98aba811f0b2415d85210451007e00f80b50cbe196c32c84e7059e0b2415d81591376023c5308105019e23dc05b807901222d742ad90050c29024632d86590cbe299c16182bb0bfe181c5ac408f803e02d432c865f09ea0b3c16480cb0cb2197c047809114b202a457b408f8cb2197c15d84e7003e02d4167815913760b0c09f81031496033452c80cf11ee02a404785ff04c1033e00f80b514dd033632c865f003e02d416784f505920244065c0fb11ed024632c865f0576139c00f80b5059e05644dd865b14ce1974532864f09ea13bc22a8237017229741e4843d090616ec2ff80910b22239c511409184ee126431490350bd1023e32d86590cbe299c13b849902c6034c32e8a650c9e13e416782cd0b1e113431487a30f4e1eac33c867b0cfe1ac43a287390d8e137c1f88a3106de1cdc1ad8a57073e0e6c4568a4f014219f40118011139223dc11a80f2811b0f24201401f81a6197c32c82cd05920b0c15d81c71402007c04681b5154d023600f86590cbe034c16182cd038e023200fc6590cbe007c33c87a30cb6299c13b84990cba29943278a2f0c5a1544511408d836e280200fc6590cbe058c069865d14ca13e416782cd0d621e2c0468a23003e23dc22a823701e2004405088ad0026272432782cd05920b0c10981990b1a14942f6401f89ea0b3c16480fb0f16034c32c865d0cbe299432784f9059e0b340488a5d088e007c45680a1019a008401189c9092a08d455b8b0d0bd60474047401f8cb2197432f8a65012229740468a23029a007c11a80cf1391007e32c865f011a288c0488a5d0cb2197c327878b0cba299422384f5059e0b2416180ff0196007c109858d0bd9032e16486590cba197c53284470c9e0b0c00380cb041a16342f440cf859e0b2427a80ff0022196432e865f14ca111c3a286970cb6299c24c81630c9e009c52783a909be025425c8065201e26ea048c6590cbe1bf432d8a6704ee058c32e8a650c9e033c06889bb00f208b414782b10cb2197c0468a230d96058c069865d14ca13e427a82cf059a0b2407f8091029a22b4010809d019a12540328b0d156e04740a5414d81a6197c32c81d903aa272413f8a008123197c32c8023004e22b40ec89c8811b1bf436586b10cb6196432f8a6704ee058c069865d14ca193c27c82cf059a08c434088f7029a1344223845114ba293c53780cf01a226ec03c828f0562054c032809d115a024432f865909ea0b2415681d9011a27240a980271376033c7f340918cb2197c32e8a65029a1144527844714ba1344358868111ee08c437e86cb0cb6299c13b816301a6193c55180cf01a226ec03c828f0562054c0ec80911392009c53a414d8cb2197c32e8a650d621a0447b82310cb6299c2c8878b0c9e13d416782c90bd217b407f80fb003e032c00340cd8042008c4e3408f8e8a1b2c32d86590cbe299c24c816301a61974532864f09f20b3c16685bf00f203344dd84b909be0534032808f013a22b2065c6590cba197c53280cb019229742df8078803f007c00e89c68d0308c40b18455014e03ba069c65b0cb2197c533865d14ca00fc34088f702ca115411b88e71446034c38086fe81a7196c32c865f14ce197453288e71446164406989bb0d0223dc11b8455007e193c16482bb016a02dc03c82290b7617a43c586790d8628b4380896e945b059424c80a71461275e8128b189293059451646838cba196c1fd85850b5d08763c786b28293082438440d38d02197c32c865b14ce197453282cd05920b0c15d8149043a08a40698007001200341048a230b222e3c3848511202e06644eb421d8576139c1678149044e05620a4c6590cbe1a0447b865d029214842ed85810b12196c32c865f14ce197453284f509de0b24161820d080a25220a4c0790cb2197432f8a650d0223dc11b845502ca00fc32d8a6709de0b3c16482c30292001c004800d043a08242df8a2314ba164434180b5026a1bfe4b78499014e28c42d980ee8deb1bfc158468389ea139c16782cd05920aec0ae843f0a4606140c3819900fa0c6c29e8709166a2a5c0728b188293196432e865f14ca139c16782bb029216fc52e80d502b1052627382cf057605240ac421d9722197c32c82c9058608245bb8b1d03fe))) (q (ReplayFast.packedGroup 6 0x7c16682c9004201440a3833515ba149c2948a5113960cf40cc43358cbe197428d833b16a9051e0318051028e2baa028c02100a20dd41a3833b00c6196c32c82cf09ea13bc16482c3042603fc0a3840b144a23e419a8b1886eb014401080630cb6196432e8a69003e13d427782cd05920b0c1098149144a14a44e58199067a009c047840b11f20cd60558a5a80a3196c32c865d14d2007c528852700a20cd40a4c06317b22dac32d865905920b0c0a44335803e196c32c8a51074e1974534845100420c0c29383330e461d343c980630cbe193c16482c30a36151c2898213028e287451240518cb6196452882cf09f20b34008809f115e022c028419385920b0c0c9427f94b6064e2c9819080ab018c58c865b0cb2197453484f509de0b2416189d70a3e0834512859314b610142c48f8e80a3196432d82cf059213d407f88f900c61974534801f002a064c54b827f14f5008632d8659059e13e427a82cd0592008404f88af00a203fc47c8055153e29ec0458ac883b70dfc02d40518cb61964380897109f20b341678021013e22bc7e58050832711541d581dd02ce149c00a8097066a1a7c049c7070e49014632c865b059e0b2427a80ff11f2018c27c84ef06aa102c5288a5b002a02a453d40218cb6196432e8a69003e0b3c27782c300220084293852914a2272c0948027004a23e4457823708aa0eac0498b31026a018c32d865905920b0c028419184262892049c03f003e196432d865d14d200842938a510a52272c01388f900aa023e031865b0cb20b241618b1904262bec512820115fd0156031865b0cb20b3c27782c9058604e4028c213004725c40538a2480430084094808f06a2064c32c865b004622bc0b3801100a21d3434e8097007e196c32c84f909de0b341618387038e29540238a0480a3196432d8021011e04a4008865d14d21b6c0cb89cb046a0642011c021011e0d4400880630cb6196432e8a69059e13e4166809d004a008c01f89cb11f208d422a80550126296c1ba8a0500a225c40ed826f1f8e28921bac6590cb62954031801f0ad62f845cf827f1621024e03184f509de102a02ac65b0cb219745348455007e018c27a84ef00aa014c502897104e6024c0edc0a9092625220c9c01100c6196c32c865d14d2007c16784f909ea13bc16684d909ae0eac1d188af14aa0274012802300aa014c01f89cb11f228144b8823504e625240548092811f0084094801f0cb6196432782cf09f213d41668353011e15dc1d583a3115e29541bf809c811f00840318bd90252004432d86590cba29a416482c30ede1dd43b887070dba023c47c8027139608d40c98149961a084c1038a24811f1ad43c88a6d1766196c32c865d14d2193c27a84e7046e11542f580f10b76106405a808e8253007c32d865903b607744e58025115d008600880630cb6196432e8a69003e193c52883a708a204a447c814917b22c3413f83350e461d343b985771ed607744e58021115d09fe031865b0cb213d427782d907d6024a0a4c65d0cbe065c24a4129825202d432d86590cba29a45288451003e0e9c008864f02ca08dc07886b70d721d3438387930e4a17b419a82d9028f018c32d86590cba29a427a84ef05920b0c109840b144a164c52d41298cb2196c53788f914a200440a3865b0cb21974534823700c6007c32784f509de0b241618213144a05240948b1905b202ac04941478cb2196c53788f909ce0aec167815d137a2944008806316ea2c9c0a38ace8293196c32c84e705760b3c0ae89bd040e2bcc5648147828e058432d86590cba29a4228801f0a4e0e9c031864f09ea13bc27382370172297c21f85bb0bd61e343c887930f1e1dc43a687470e421adc26f833501e60fa416c80938816296a048c74d0d3901e60ee83ab0125018e03185dd0eda01e2047c43f14bd01e62ee82c90586052432d86590cba29a416782c909ea03fc47c8455046e163403185250c9e17b43c9874d0d6e059404780b501e201e43c587a50e4e13e427782cd05860b641bb82e714aa0dd409c80a112e222bc3408013008a28944e5827f01210dd600f83a30cb6196416784ef058600fc09a8971092e0dd21bbc65b0cb2193c2c680630a4a0b3c16484f501fe23e432e8a69011e02d42a884ef05860b7452d408f80f2018c047833b0bba239c384408f80f2196c32c82cf059213d407f88f909f20d542df808e849f197432c85190bb1023e27a84e70876197432c808f03ae16042ec41d78cb6196416482bb0c5901e632e80630bba197c28e854680c70b3c27782c3026a196432d806311ce2892031c65b0cb225c42ee858d0cba29a400f864f059e13d416481fd04621c2416c807911f203fc008812900c62942094c3a70a4e11441bb40638bba1c2416782c909ea03fc005865b0cba075c32c897105ce008c52a88af008a0abc031809080f3177432e865b03fa16c42c085830e1216fc0eb826f0cb229a4118816310ce007c3278455014e2c3457f8b210a4e29441738a55092e01e458880b50aea155407785010d6e1acc3aa874d0f1e1e1438186c50f360ac4094824f0c15177632d86590bba0abc502462d84521a0a2eec6590cb617742d68a250a22145416784ef05861a5c09a862c8d2f196c32c865d14d213e427a82cd059206641ac89cb138e1ac2316c62d0a221a5c0d880590cb6) (q (ReplayFast.packedGroup 6 0x65210fcfd105c106560ca821f030924561d8857c91f33e640fd48f787ce0f0a473c5830a22143a457c2190f3522b6005833d05fd22ae19b831a8c37146c19d831a8c33186c2868618913b002c7fb48918a360cec18e47b18e520c323d3c45b0bf11e9623583c68f4708040bc479d8a26143a3cdc20103ed1e6619083e105fd1e5e0da81788f230cac186478f842a06240c2478d865a30823c5c5e70b351c0e38185008f0b0bf418083210ef30f8418687778e2e0f0a3b8c0c30d563f523b7c6710de207da3b6c3e305c91da610181f68ecb1b0c3744385870a0c023afc08b00991d760da87508eb707f42da475986520c323abc3e307ce360a3aace9307ca363a3a8c18d02e91d3e10a81868e9b06240ba4749881a0e2418f47479f821b523a2c1ff0e651d0e1f3820314520f0a3a0c187030a07240c4866b03551bfe1f286fe8e7f022c7c9868d00991cf633887398daa1b94391473784021cce0fb87279f4a05e2392c2530d2d1c8e0ba81ab0e4306240e48182845b160c116471f83fe3e12384c5e70e0f1d4c3c085c284f309e40e147058e961ed2381cfc107851c063328f7706191bfe1e186fd9f920b9237dc1f70d531aa406145c58b8a0f1c31e846b0c3d024e229809284ff0ea413f46f982c63f8a167c44f059d034600580d0811f059404741358ca604d2379c16314611bbe32e8aa885cb0b4c17245ed8caa17b22f5c6550bd504ae0b1812a824f058c093412d82c604b2320c6510c81190e32886428c7f194431f42df85a60b7a171c2d305c50b8616982e08bd319542f446278ca6189a184c2d506110c3616a830c812f059c04b40f382ca03ca077c16501dd03c60b280f08c53194c31440038df2000a373c6f90de51ab637c86ac8d4f1be435346918df21a42344c6f90d111afe3a086be8d4b1d04352468f8e821a3a36ec78f0e791b6e3c7871e8db31ec439f46cd8ed21de235ec7690d791a8e3b486a28d971e143b2468d8f0a1a32363c7990ebd1a1e3cc86868d871e5c3bb46b98f2e1d72280c7590a01137e3a784de8d6f1d2426f46b58e8e137a359c74509bd19d63a184de85631c0c15840038cea000a1e1c2d707850f1e16b83c6829f05840a7415182c2054204ac16701290c3e16a830e82a705840a941938cb2064a358c65d1ff1075e0b781d683b700340ed407982ce01e234fc65b1fd909061208fee814305bc050409b82de026a04fc16f013d02760b7809c826705ac099413182d604c20aec16902b905660b481588afb197c2be457b8cbe15ea07fc16d01fd03e60b680f881f705b407d463b8cb618ea2fec65d0bf9193632c864c8bf719742fd45f98cba17e22fbc65d0bed055e0b4815682b705a40ad464b8cb2192a324c6590c91191e32c86468c73196c31c46378cb618da31ac65b0c6918ce32d86328d3b0a0c800469b8f1e1b6234bc1fb0cce06b234ac2b109be3ec438244d98a0213643a846838df60ac2340c2b10e0e1c12334c1fb035e199e7f486ee8c9f026402e462d9eee1b3a315c21503f50fa626b865d0cb2176c10a85010eb23e6c3a083a707d1008e32d86590045185e7bb86ea8617199c1854173840205ca305c419061d13e627c84f505d20d4a16ec03905b917762f385c28987196c32c84c28b7f1da43ce459f97da2eec2088bca8aef0b54185457582f21546280901f0d9913663cb86cd02e9135e7db84968987120430a44979716034c16182bb04c20b341648bdf16e208240df8b15036a07fc4e74451842a3e6a226c2d51ef510ee16a84110eae0f1a1f4c733078d0f3e3ad8500874f1824303802086ef140c00682fc86eb277430289fa866b2244455807111050cce2808f7906150bbe4c1889c85bb04ec03b80030cd21a52167c163015208cc079409381e60ccc04986b884ff00540ea80431661093e2cf85a70a1d075e0f4809c8327130c3264191876a127427e41498cae15da0a3c65b0486168c2fc413982d604e209ac2770c5504a622c84c7075e13f2047c449017203ba031c167008a125c096405582c609cc021812c80a3000c37381128043196c32c8701004225c2011c5870c2d008601080630cb6196427a84ef05920b0c2058a5b011e02b40c840218042018c32d86590cba29a416784f909ea13bc16682c90586002c00681390142084c07f8971115e289447c80a7163229ec2c9801514b60bbc5284021800e015401080630cb6196432e8a69059e13d416482c300462c641a880ff11f2014413f40558042196c32c82cf09ea0b24011835101fe23e40288a5b01521c044b8405180c613d42778405079e0f2c051824f03ad008e010851300c6196c32c865f0cba0b3c27a84ef05920bfc2a384050a320f2c05181d701f623e2010c02100ca196c32c865d14d2007c16784f909ea13bc161802300a2296c22680550a4e14a452889cb06ae00940138011025222bc47c81670756025411b869b0ee21ad416e80f280ab196432d805114b61974534806303262f62028c1490046008403280630cb6196432e8a69003e13e427a84ef0a4e14a452889cb06ae0b9c1778025002204a452a8007115e0e8c0b380950d3e1c1c3a7840507960f3452f8a6309124042011c023003e196c32c865d14d22944293814880470cf4031865b0cb20b3c27a84ef05920b0c07f8055026a083401188f88043196c32c865d14d2) (ReplayFast.packedGroup 6 0x13f2132c01f05a1098e12a82591ad9084613182b304c9083e10882bd041d05ce00480f50ed9008e2088308803f125c4fa858317d62dc45c58023003e179c164849713ea160c161820b059a06fc5ef865d036a08044e9401f89860b5c5ef85570b723e8c00f84d70cbe19740b98b61170606d43a6854882e7130c16b8bdf0aae16e47d1801f09ae197c32e89ad0a9206240b982bb1f36094c59d42bb97be130c16b85570b723e8c32e865f09ae007c2a4818902e6151c19080230a023f043a98f77042a0aec5118b66935b130c16b8bdf0aae16e47d18b6b135a05cc10a8189161926b65ef855709860b5c5c18f9b04a62d2a011c4970ab6008c5f642bb8986125c2ad84d7059a0aec0c381d1072626b2261c4970ab6130c5e54173836a05ca4fbcfd105c527d67dc849693db0e241b549eb86da27a61c4836693cf13d44db49e5820a25523bdc59d078a3f043bd47478e8e0f124f1c35f0a1d278637381f89087210c17149df87260daa4e7c2d30ce526b61b5831f08d62c723d7c4bd052a1eba4c0c40d0e85257e4af89ad020628ea4a0c8fb1302042c4bc476d813200aa315c1c90c551c367ef8f75035a15b4306466984b206ba32dc1b502e9196619085768c9f19dc0d6459f836a1d0227cc2d3079d13d6523810312d5139e12a866889b3002432743e99f4605da1d3d0030d690abe7d380d39f3207da010c71105c5007e15783a717da034c00f85130a2a2b3c5eb401f804214141f4801f167e2f7c2ab82d70cbe2e8c27384d913d627d47d38fbd06ce0da4188846b13c60b6c1e044d98cb614141f48bdf003e2cfc27384f5174600842ab836706d211ac18884d905ae196c2b389e71f4e0b6c7de83c089eb27e42b389e889cf2e8c010801f06da1362069c021003e2cfc5ef865f0cba196c50189ff0ace139c0108bdf0aae0b5c06985b91f462cfc32e865f13fe196c501856713da2f5c1748b7113ca13be2958174874f2cfc5ef855700420b5c32f865d0cb60e9c50189ff0ace27b4277851505e22dc45f58af313e113be5ef83a70042007c59f865d0cbe27fc32d8a030ace139e5d184d98dfe2c52069cb3f0042034c32e84f509de144c2888ba308022fac1f189f0874f008400f8b3f01a6196c27a84ef074e2f5c2898511174610045f58b7107c60f0c4f9872b0b222cd21d3c021003e2cfc5ef855705ae0e9c28a8beb0e06196c16482c30b1e164c10589d4874f00845d18ab3174600845ef8557167e2dc429282d7074e139c29684d889cf14145d180210a0e135c32c865d0bb2007c59f8bdf0aae197c4f182e31ed21c3438786cb1f7a15bc1e0836d08d60d8a1d3c5270a52273c171401f97be3dfc28283e9081a135c01085070cb219742ec8bed063e0e4c573803b17be155c16b865b09ce16f400f89411ee60d6c7ba861513fa06b41d38bf289cf0fa416682bb081a135c010831f0726074418e832117be155c16b85b903061ae40c4853d0a622f5a1f4c02105ae141c28284d70cba19645ef855709ce1764011840d17160fa45f944e78cbe2f7c2ab80d313be008416b84f509ce10e42cf85b91f222cfc4fa856713d213e4289851117461db45f544f98cba27dc32f89f517ae13e429389e093bf034c2828b3f0cb60b0c15d8b4700462e2c12e8bf304aa277a5a3c65b09ea139c21c859f13f12cfe7bf8bde8043034c5e5401f803e159c0104b3785aa19ca59acfa302f1034e28284c30cb60b3416182bb04c22f7c5f980d3166a14540df8b7117d606d431189de966b2fcc5a88ba305a62f7c2aa8f80965f0dfc1b34b2d805214f40154b27837e0162183c5bd060d2c8612a8f9a8e0f08643834b1d881a0f1a4c9c9930ae12c66103817696233dd40d44aa3954607e2586c4d703092bfe7c882e295f71ddc187402385860aec12d802295ef0c9c19945c18bce1702261c58b09852bce2ca857495d700e43384adda0420b8a335c66b03592b5681986b2959f179c5f54ac98e220b823afc0330ebd1cfe019873e9577095455bc0370d2d2ace1f28b14955315642804aa39f660f12344c0190aee1a2438e4a9f806e19c254bcf751ef92a4601b81aa951b06cc26c4a7b864e252253ad0490aed25262bb89490e2929be193902284f708fc2fd4139894e09ec09c4a6d83ca15f2534c1d103c20612533c2a502b5009e013824501fd29965698ad509f9298e04380810e9f078c050445183921d3a0cdc1c90336114211cc239045129865978b2d05a1297e3149033134d297610a818494b7047407288b294b3072410a866894af028c6ff445188a2061a52ac40d14a70f841ed4a51843207ea08acfd50d7a0452527c159010d292e5598ab105a129265a38b4505a128de1f1859c8b33179c2cc4a3188720372517c1eb0af928a61948c22944b37ec1938df69447104418646438996035421e45e18bc2190a50ec46b078928460db804c940b0f0c190840d063928061b683008c5718ac0c349fb8a060c6a44ec35111391b8637081f893df187c30a827d0c75275e11f85f8939f40ac0ba49cb842a1cda4e4c6d11eea06b24e3c66703f1270e19382e0937b016c0ef8283037d26ee1f08fd28d6f14541fd830084eb09d435b49b992da0f7223ec47708fa13f24d2c61d0c760acc32649938ec616e24b8c3fb12df0f6c4b6c0050601255e2c583de92933e4417041958a3a)))) (q (q (ReplayFast.packedGroup 6 0x9dc314401b804223240b4816b02da019c45c88c1003604045a0816d02d2019c460816b11722324010801b02022ce40b6816900ce23040b588b91192008400d810102da05ac45c82c705820c2417187130d4e02c40ff8b3c8037002400d816d02d622e43e981c5015a27da0e2c2c7058205b40e2476f9f9e3e8c0b7816b043e05e41b6810d8362017a00dc16d0fa62a145b1810d049619c43788fcf0d0a006c0c4818d173614740c2821516fa07fc0fa4309815a071610488d6821b05b40b488c102d622e447481031681019e01080091192001408681c5150a03945958067061207fc5be430982da05a406d8215058e0b045be8209107a1dba033c00502da05a40e288c90042002454280e51656036c009810d09ee13a4163816f058213ec2788b7d041207fc4c389bf00ce05ec03f8a64838b00140108009038a004c0868309007a29fa184c2d302de05ac0018fcf043e1c4c7d1836d05c6017c05581b102f1071608682c702d205ac160816d188a240c48e81c502f6036c4a280b7041205ac49c81ff165107160b5816912060434163816f058201fc497806915a208240ff8938821b05bc0b4816b02da2a040728013164a036c0868903123a05ec03f81c5125d04360b681691502039459280db002605bc053810d137e261c0bd807f140e07160348acc821b0b1c160820880432324163816f02d205ac16082cb05722ab418480211102240c4688bed1539008618488c9155a0b4c163816f02d60b0416582b9153a00844768877154a234408688ef1f9d008654e830911922ab40b7816b11f221dc0e280a91556239401086f091f30c244688a9d11922ab4163816f05820b2c15c816d11f229cc0188aa7188a2f9247cca9d15360c244648aad05a600140b4816d17d603940e28aa111f20374378840d18b52a6e184816f02d61c647cc8a9b11a221dc0e288ed11f22a7254dc7150612232455682c705820b2c15c8a9d11df23bc55348f991ca2aaa477cf911f460b8c055817691cb029c0fa48d182de05b40c48013006229ca184c8c9155a0b4c002816f02d205ac0b68869117223040e28bf311ca23440bf88ef044e2a84184840d063a2abc2098ab10b120f6c1f088f915fe1c5247cc57702de05a41c4806b01022a6a3b8c38901010c263b880c300ce1aac54d8719061123be0b6816b117205a446088ed038a23945558c2108d6001416382b9045203742068fb5156210bc557830d11f21c62476c1031549071600284f709d205bc0b4816d042a036c55088ed031200c40c28a730a42148c561843f155e10640e2801311dd23b6002816d02d2085406d8aa111922ab416982c702de0b0416582b9154e2a7462288691182308405e88ef011a23b405681770d9e1b547bb8c5b8ce2019c1848a9a988b02a40538842861305bc0b4808107120c241c98aae97e705bc0b48bf2811b13dc278808c984305b40b488c111e204145524bf3839201a403f8a9a97db02a40538843154d2fae0b7816b02da21dc45c8013123a2f965f2817b02da05ac45c81691206001406d8945016e2a825f2c16b02d2240c0b78be510ed2326002816f02d205ac0b6800b001a2a7453988c910ee240c45c80e500262a8448e80db02f62f9603f8beb125d2326005800d14e62f940c488c897cb002c0068a73153a0014163816f02d20b040b68be501ca029c55080db0412224c4c389bf02f601fc5038beb80d22a6a5f2c00b001a29cc0b4816d0fa6230400d868717ca1992464c00d05720b2c16382c1154e13ec464818d156a1474289857d0a95232654e82c7058205b446480a7041226fa5f2c10115492f861968327150d2f7e11e818497b3311462d832718a12f5e169867097ab11bc1e3486b868e0c6a37bcced027635aa0e2c885016e21aa0e0c1c1057e0712078c1dd0756052204ac23708aa03c437b809497a3116421c415380d20a4c0a94bcb846e17a25e3c46f07890dde1bf83769777117c22b831c976f0f0c7e482e297670e4c1b34ba38a4627fc18f845906b12e7e2908ff0972b116c2fb42238446061a5c8c3eb05c602c45c7c6a70e252e2e2608398970f0ec42bd4b83893e18e25bbc32912912dd631c85b696e3186430f85830c752db626682a30c912dae18d831f164312fc5904b678996299a56acad50c512d8661d8ecb06523afa5aec4a305752d66266864a96ab0ca41704b518a46061a5a5c0e50035009e2338026968f15140cc4b3f8982131c1ef4b3b8902255a0c9c5d703252c8622c8190963b0df419c82ba962b0fac1714b0d8a3a1532579c3c50d4e1cd2573ca5f05c913f628f84fc959f0db41724ab38076000a52fcfc907891cb6209872c94770ec40f2857e8ec31c6c3b049ff8a460c6a4fec3b90af527e6265815693eb115c4e0c4c7057526b62ac8b208e9b026400484d90e93016c141900c8ddf156c1b4467d8b9e275a32fc45b0bf5137626a84db09ba18141468a5e8cbb091c3774231846216442f445b3899216ca06cc4cb01b20a840ac45b38546175c32442858aae2a42124c2850c7103fe234824901fd152629e867c89fb10dc18f44d78b6603ba261c8c7138202a448c4497869a153223ec48106d10b4624e84a307b90b36030805b03d2027a03bc6931ff601dc3a480c4803f007c23e4191803e0642094c01f02510b2600f90068587007c80442bb803e) (q (ReplayFast.packedGroup 6 0x16440a1813f079e01e407786a71f51178622a84e90572189425dcbcb092316ec32642318ca605ac0b7887b02d2243418384e902be13ec16582b917ce08c432480cf097a1244292857f12ce07742f0449182d205ac48684bd0ca605bc43d815f0482259c0ee83ab0d021a543ca86250bd9090627d82cb0af908c6329816b02de21ec0af84fb0b7608c429285eb0f2a1a040eac1d503ba24a45178966846316ec1838be70ca605ac0b7887b02be13ec165857f17ba259c0ee85290ad21a0448f89290f2a17a4118858d048224f210dc26d0ca618840b4816b121a0a2c0b7887b073e0c1c27b82c702be13ec165821b0c32033c25d857f0bf617f44b385bb0b1a077431f87b30f6e40cc3408629045e124449e85a512c112ee1838be702d605bc43d81690d6a259c2b3856912be24a425d8a99002a004c4ad8545123d12ee0b784fb09e205b425d854506a23f6c01444bb82de0b04165816d097600aa35ac16b02de21ec0b685410a7e247c01880131531086e27482b90c9a09b4329816902d62434145816f10f60e7c0af84fb059616ec2e48947016e08ac2be896703ba094c3418ac10435106e35a86dd08351dd60b7816910fe07744cf470582d205ac4d0810512a519160b4816b11f118060b4816b02da22dc08288be860f17fc27482b90c960c1a221c079023a03ba1d3c103093226da1cfc16902d605b4462810311750dd632a823708aa0e9c2f5430789e20b042ff863902de05a40b584fb019e2474481889b060e07540ee8375145e290a183c16b129e13c416085ff0c72291c24c827702d2267425e829502da23ac0b7889b0ca2057c27d82cb08860ac434087b70f2a19142dd8705148615fc2928307148a14fc51c83a908a61a52183c16b129e13c416085ff0c72291c24c860102d2267425e816d11d605bc44d884d0ca2057c2de845514821d2c2f683a9073e188c51c8307147a0c445da470582be1a043ba816d11d605bc44d84f7058e0eac07886950a4a11542fd8a44888705a44ce84bd052a05b4475816f1136194427b82c702be08cc1158237045e27145138a45142a150452183ab125e17ec46485bb0b9e28fc3228a4108861c12497c5250a8a052451c877308a61d2a2a0c4fb059615042bf491d82d205ac304860513cd240e0b4816b0c0623e64f289a291ef0b0416581be91e70dfc0068b2f06d20b2417e48f1882223da477c55b090211f41eb84a311db2eec15d48e9815a0b923abc2a70a42193237bc6f71ac91d563ab875491af19b41e248d1836605d23d8c2d5064e1ec2464c2430b4a17f20f4c1e90141230601c800291730ff41ff82ba915306d409548a7807a000a452c55b07160daa451c31d075e0c7a450c5630b39227e22e846307ad22561b483ad06d5224e00582fa91133f543518f990166042c0fc4877867a0c72434c3e505c61c3c7de87c0870b00341c2483d86fe0d921b7c4e309ca0dba3e9c55b13dd0b461d6858b05a2162c4ab89f507b91f061f283c48edf06cc7d481790d461b4a331c2d30cc51c9e16b8fbe8a97146c19d85130a951c5e002805a8d8b0c3c38b83c08d8305bc0b68009005519ee0b7816b05820b2c593463797822ed42d6c5550a010cce194833289af05bc0b4808086132a241958bc2855313dc0b784fb02da00a4018800b06a507160b7816903170e4c04041518076054401e8037154a0b0416581bf0315064e5a1832914fd062e0b7816902d6017c1ad808082a300f4565412b8e4e07e2093c329003504360ff81f8811b05a40b680a30cf501be2f785b0804313dc27484fb09e229941f28ad8803713dc0b7816902d613c40b6800511920084004801b10ee21a4440806f0152029c44f8893081616942d585ad0b1a2294453823708aa09dc24c810d011a228c082812b168229fc59c86c5188a400c0c685ec821b05bc0b4888102da21a40b58877058e0b0416582b901ba228405c8b2514fa2cac6228189031a2c34530406f82de006c0b6886902d621dc01080091192001416382c105960ae453c8a6b160628340e28127011a01bc44f8493089e054457a816f0f8205a4440816d10d205ac43b815f020204343b78233031609bc0778171843a1bd20a8c2a90556135c096412782de05a4440816b10ee228c0828af480df0b1c01082c105720b2c506800914f2006c4648b0300de06240c68b0b0a3a060c0e4818b02de05a4440816d10d203ac00281c514d61f040b5887702be023444f8493024e3e4c3b78f7504de05c4096844705620a2c0d3412782d605bc00d8877119200140e2808d113e124c15c8169110205b443480b7112a040409386c10d9200ec0c988a9097a0a540a8406f82de05a4440816d10d202dc44a82c1058e0b2c15c8a0d111204340bd807f111e01bc56341c582de05a4440816d10d2037445080b915e1006e0108009003629e40e2801305820b1c16582b9141a2324581810d007a2bd2086c2d302de05ac7e7821f1f460db40868174838b232400d816902d605b445c88c10612040431b8493038918de58182d313ed071600d88c916060c240b68169118205ac45c8105020623a447886370fa6184c0e288f30f56111c37947d382da05ac45c816911820c2408188e905820ae41304637858e0b04278816d0b1a0f8c1098b0911ae12042ca863711e50c2600d8af4838b17fc30988f300cf) (ReplayFast.packedGroup 6 0x13c403389a30c7616842d18999130a08bc137826900c501e616084f100f2178407740f18ab62dc2077c079060e025630c8bee80f305ac02a810509f60b2c03c857d12a101e602a810502d603c4496816f10ea12d430084e9058213c415c864d0c9603bc2dd870508aa01e424589550c7618442c680951796174c2ea8789129a250c36480bd02a503c602a810509d205ac15c864d0c9616ec077870500f2122c4aa86110eae025203cc0550c02115411b816f02d6041443a83ab03ba195c03c84b502be0b0427882cb0d2a1d2c3c985e90b1a18ec0df892281df05ac082860102d205b4083812d1286038405b8b32812b05ac16084f10916121c4aa894b049e18ea03cc16f02d6015408288750c0205a41568295028204f4149828f019e24b44a18241020e254438283ab012a004c0bd891a80ab015427d82cb01e605b402a88eb01e2291422a823702e205ac4a7816f113605a44ce815f05820b2c0ee83ab01de01e413981bf13b903be0b688eb02de226c0b4899d028204f4149828f012a282c513801302f6271203cc13f0756077434a82b10242048c0488a3500f204ec077413f83ba05140a1813f0562024451a844281e305c402a816d11d605ac4a7816f113605a44ce830709ee0b1c0af82c109e2051c0788233045608bc4e28a27142a15040838a43019e0eac25e81d50c7617e432e84f50b7628e424c84530f5d07560b688eb02d6253c0b4899d02be16342d285a3147e13d4249844f15a905c602a84fb0596195c079c57d148503c602a821d028e03c40b688eb02d6253c0b7889b02d2267418384f7058e057c16084f105960ac44d38091146a05c48198a3903aa271400982cf147e03cc31d85fd09ea14fc24c813514860eac2b4809713ba071e01f81c683ab015410e814701e205bc44d83070a8207541d58a42843b05a44ce816b052a0a3c0678107144d051e0b58055129e05a44ce82c109e209bc13b8a15028e13d20eac16d11d605ac4a7816f113605a44ce84f702be0ac44d38a35206605c451c865d01e628fc249844f01521a5409f80ee82e328d4048845304d103ce2c685a109ea126431440f182de226c0ec81dd138a15045214055860e05bc0b4815f02d60e7c0ea810304d6221c02a84d109b61354227844908a611544d789b1135226d4078812d019e03cc0b8868103b207744bb8401136505c627b8169046608bc4bb898d0b4a1972079c4f7058e05a43db87ad0c8216ec2fc858d0b4203ca096c4e90572171c32640f182d205ac144828d1322041c067405582d20754081816f110e09ac1cf82c702be05ac160805512ee004c0ec823301e2033c12089b30cae0eac09682891322041c4da852902e22cc404b80a70d322634801854f0bd905c60b4816b05820b2c01f8043038e2502096c23303b2004c15881710122099a078c39f046605bc0b48103110e0764009826b02be13ec1658651051a05c4158811d0122025c1d5812c80ab05a40ea810302de221c1cf830702be05ac16084f104620154155822b046e08bc4c889b5131a15044d983ab020e033c07885bb0b9e26c425b86410f6a1d2c1d381478b4618ea078c169020605bc443826b09ee0b1c0a385fb13ae0e9c4db85250b1a18a43d4857901e1041e27482b90b92193202ac25103aa040c0b78169110e13ec165805503ba04b2079c629136d01560ea810302d201544c6839f02de221c0af823104d61bd410e82b1012209a44d484011366111c340873b0f5a1fec08382c109e212ec31d858d0b5626bc249806280ab057c0ea8103046209ac37a821d073e029c02a80f280c702a4031821f07e112ee0ea8103060e05a40b582c105960e9c4db81350ad206fc4a0440189f60b2c2a1857e84d300541d480f304cf047404b423182d2195c32a89b30a8226d202ac16903aa040c27d82cb00aa195c096c57d136501560ea816902061fec1cf816f110e041c00187130e6a00544d48011014e09ac18384f702be05ac27d84f10d021bd4158873b043a111c077806312be01544d782df05ce2ea41ac853d0a6a156c28788e70b16100202ac06302de05a427d84f109260154096803f0e7e0e1c56382d903160fb45838413078d07561cf82c702de05a40af816b058213c4165890d10f60a2c0ea896b0c7608c42d185a1127a2584133822f0156113c5358171123e15044b381dd0dea08740798011002a2d1c4ad4171802607640b880f2846313c4160816b03aa25ac31d8169121a0a2c1cf84fb059625a411b8455046215fc4b38627097609a447b8928897705ac0b7887b03ba115411b86550b1a13a40af82b90d021e5425d462782d607544b584f10582178631c863b0b0612462ad861e846305ac4b4865509e20b0431d858d02d22434145816f10f6057c27d82cb0a4a17b42be879512ce07743408269037e24a210dc4e90572184433f864c83ab05a40b5890d051605bc43d839f09f609b410d8969046e115411885e10a4a0754310861908aa08dc32984e902be0ae4340879509211786310823708aa08c430c865302d605bc43d84e902be13ec16582b90afe259c0ee868105621e540488a350bc2124624885ea8bc31eb43108619060e178431385e717c618962c3855b0c3917860b582cb09f615fc4b387ad0f2a05bc43d83ab08aa08dc32987e902d22434183815f0aba178431484df0b1e))) (q (q (ReplayFast.packedGroup 6 0x102a2d0c4c502ad03ee33781f8817702ec4c580b711b902f611e80fa817702f405d88bc8b2f27e44c4457981f2236a2b0c1e3013d157627a8cfd03fe34ba2a7c41d068605c22a1c2531ef905360da814c81a705dc06986d28a830a9c325449f893e18ca29fc3b3073114d636b86e7088913d6100820719dd137e100844489bb297c17143718aae0dc226dc7650b3912d61298aa289631b543788445888a05da22ac7130dae1e5a222c18914ba07da20bc44f068e064c0cb838b03060614536815f09290e860cb802e86e30b4c28087110a0a12c40964205840a35741f58cfa840b12d468f84b3040a0b4c282850315c61404331871106da0b8c1b48367064211d423d838b0576107418e4205840a0a3c182c5070a0a0a4c240836b112a13341cc426f8e920172102c2d315ca2b846ae8d471f4e140433186cd0e361c44137836d05c6111418281d907420ca41938d61180211546808d57043a105c20083710c461d2c10285970f2617aa26ac32905c5114e229831c89a3104413544bb8686109418e44b59a9e0a34259c5571aad12c623582ce8933126c2518368892f2ba41f58ac689270c3c245c3890f4a0daa23eca7505c511b62ab850088ab028c09b42d189020764168836a84df141438d871104dd114e206826a889f0d1c18e4409886e0c72203c40909d6101a221c4010886111e17287130e1e1b5c36688a102f1110e2b2856102f20eae1d5859c88030b4c7d383cf0cc61b3436b859d0ada05e21f8c233079d0fbe2b2856102f228dc1d5c6cd0da50ea612a88a8874f00f4129839f8cde3e7a1bac2531f3d0c1e2ab8726859f2b3c1b442b184ae11bc7da42ad87020aea155c48300a90a56590836a852712040ec83810fa50a462ac8672851f15642ab8d5a851b1414142428986ce0dac1b6846b15cd0a16393866304ff11ac13bc36d06d109ce0599013023606c4030427187c60f9467e426f85ca27ac187426d8aae1d02135c2d70e0509a62ab870c843f0b4c10f409382ca024a0a2c4a30289099e0b2837484a30cdc58e424f85a63e4a126c03714210926229827e84830b4c44b413f875a04fa09ac585026908ce16a80028463144c24b422f80121db2115c51512e1087616a860a80cf1464033421b81463dc20eec1b7050907662ad847c83ab148c18f41938a3621aa0b8c5230639057e22d867c82a712a4124414b86da0d9a0a4ca2308221dda0a3c32d05c5051620184f3070d050e291850e828305dc10081ff19f904fe27684f3075e0bf417d8515080904d61fd83db000a0bfa096c3e70e4d048e20c830c824314841138186820f1424281837905fa03ce1d7836681e3229c38940ef9f521a847e7409782d205b400280dc812b148428740918db211ca03ccb4109ee13ec0c9801b86aa006a033c5110bde151a031c41115f501565a7816902d601540318111021605b445884e90572019c03c864d0ba61754070890b11fe02ec599407980ce142418382c109e22dc45f74067860e0b0427880670c76025427882c10c7613a415c864d0c4a192a033c06702d60154031811102de05a4085886d0482243c1d581dd0cae05b4458830702be163403c8913091609b431487ab0e96113c22484551212242c48885a5025a23f4067822f09b901e6033816b00aa018c088816f02d2042c4368241121e0eac0ee865702da22c40af82c109e218e42c180790b4616ac2d489111212143c11b8455090e18443a580cf051a0934158407989e20b0431c805500c6044408580f102d605a447e84f1058218e40b688b10c22093c48480ab1625019e02a8063022205ac0b4810b02da22c427482c109e20ae425884b31216033c326864b0bae17442e988ff0ab6143c30e863b0b4e16a448488fd015607cc57e406382de05a427d82cb00f221fc03183ab0afa267a031c16900f201540b5890100c604243fb8307058213c404a86391f162dc2031c0550c02018c3828455046e02440b4816b00f22404084848d0fee0c1c274815f058213ec27882cb0572019c3a587930f5615f4326899f0b7617a42c6863b0c8a04d42ae867280cf0154031870502d205ac03c8901091a1804258846d133611540b4816b120213a416084f10572193432585bb0ba617442ad861d0a1e18ec2d4858d0b4e26145e58999014e0fba031c09102d201e402a816b01de019c03184b10966266c09680ce812305a403c830702d60b0427d84f10596195c328865314e2267c06789a30afe086c31d406782d201e40b5890100aa180427b82c7089e112422989991336265409680cf00ce1dd407980910bf617f446485cf0b4226144c7864504e2029c11782910df10246033877502d2267c077816f10fe14942a289750026025c0488773029103ce0b4816f10fe05ac48084fb09e200fc022814b132d019e27d82cb00cd03be0b4816f10fe13ec16583ab0752267c4ca80678a7e15fa031c05502d205ac03c8901091a05bc43f860102be13ec165874b0d66137c3d58fe11ffe1dac8138063133e15fc2a0853f12ea26540ec823304d1018e02a816902d601e44808109091a05bc43f8601060e0b0427d84f103ba018c2c6863b0c8a04d42b38569132e2504033899901de26141178a2d04d200fc0a5899481df0b1c160821280cf05a40b5890105820b2c05481c70de5018e0b4816f10fe05ac48087f70582) (ReplayFast.packedGroup 6 0xda423585650ef60ca443486888ef73184193886918211596282836707120da423582d50ef60ca443485770e2a3ddc7d18f910ea60b842b287511b911dee282836908d6318c19384dd07ca304a35ac46b18660ca44348d8c8b47141425043078ade02ec282836908d60d9c1c485a30ef60c1c35a87ad0a261ebc7738f57065606346e883e98aee07fc1f447af8a0a1b14344c3670712015c6e380890656063434447ad8a0a0d9c2d1836908d60e243bd83071e2614143628da68d6b141463586c518210c1e282836707120da423585a30ef60b5435a83070f4b15dc7bb85570ea50c1e190832b0a0a0da423580050f4a144c17d8f5d1dc20f8410083068f4b3c643628da88d6b141435a46598cb20bea3cac2270bbd1dee3bd85770e323ef41e28eb307ce36323bdcc330656185e74885131d55168e282836908d6168c26e83e30c2d168e282836908d60d9c1c485a30ef61e5419482d9077e14141b4846b06ce015c107840700f630440ff83e5154628240d187268f2b1e5438684dc8f2b0ca461e477b8de61dec30bcc6f0652185a3bdc20107c60c1a386c3e507c63672379cc3f1dd60ca41f1847c8d6b31bc3628c128c2f21a46eb45e185b21d522d1ceb318660f8c19484dc8adf043c6a344f58a023dcc2dc87110d963e8c27782e0880300643798750859f17842b7410f821e145428885050c2e014c2d18d1f059e348c69b8cf117fe34d40ff818d014605dc67f870d0d9d0b3e167810e860b06341958400821f02ec282805306fe1ad427a8305021d1cae10c8a2a89eb081428280bb00a60dfc68b8d3d09ea33c469182d50f491ad610285050176014c1bf8d171a7a13d469c8d2307523502029c00506ce015c1d9809f059a0afc0294641844e061230bc0bb0a2a185c69d43e987d21c5230bc0bb059f0b3c2d1836d0a0a347c30b864113861c4c36b86e70e561dec0ff86b519e91dee28184448e57349c35ac4810c8b0dac1c48a7a8c830b542888d510cae342a30bc36d05aa185c32089c28c2f0b542888cf71a5235446aa81ff0aba342a2d1c36d0b4614141b5838905aa145430b8d171a4633c469c863f8aae07fc223461785aa144430b87110a0229ec288863e8c831c4414785008c2f270c32082e48b470d6c28a8d3b0d3233ea2cbc1ff0abb095c2aa8f9c859f14141b383690982017629f8057800a017402d828300ad09061f281ff048103d61f282ce8177141407a80bb1a32352456b8cf3040a34cc1bf826f0d8a350a07ac5070a0a026425080f50dba02943ca816d05860dac1ca889f05590b0e1ad86b48177001428280bb165e0dfc1b484c1028209bc09f839884df2cbc1bf8369098200141374141800a19ea05dc2c3021e028c05d820519e1043e1028d3481770b0c322855d041e02941028d2319fe341c5698d3d05aa141c28280bb07c2043c1b583d70712171c69f88af0c2e0872087cd391a7a0b542408d4104ae15547d040bb9a0e33fc00285070a0a1dec1c0872b021e0f2c20585a308be118c0ab802f017606240fb8fa50281043e2cb8a1f0536222408789888e5734e469e84810e551dee69c8d3d06d20764395c3cd1a82127c34ac6231441191600285051a362b341028d1706fe0da423d826f88ea0f3413782bb0ac70d3c44942c3800a14141df80a501ea0814161864519e10c1e1e287270ef61cac2b18b3485870efc05280f5040a001434a855d05aa14143d68b2f06fe04fc1b486c508d613045748d59060e0f84449834f05760b0c23c80611ac606c42aa85748f5b0efc05280f50aba0b546918d3d0f4b341c1f387a50f511eae0da87448f53000c444873507891e9601e8d0681eb141404c84a10dba1e540b680c701ea02041ca82ac8f2b001459644a1813200141b484a10e991a562828d21040a33b468b837f0d2a34723c9c18d1f111e261948b148eef0ca43bac3e505c5042633880b302120f123b9c32917211c1639487048edb026400289bd09b11dae10383eb01622e3c172470d8d0e1c323b2c03d0b911286250805a8d3f1a7c30e46b581321ad426280808eaf3e1c3ae474b8aae19ca3a4c5571e6d1cee094822e89df13bc2b7470d865606345a54707807a3912382c413061d0b3e20982ce8e07155c37cc03d07e11bce0d8808900b91b761bf85168d8b0f9c1b4846b078a1cac3508fa304e700141038272859f0c3c362871508d63e4416746b9871211f20a3cfd1028d1ad604c8f8d01021ace15281588d330f94144c50505111a561b4846b0aae04b2340c3271f463e4435c8175138615ac297467d88260c3232ec5570519195e2ab8655914e0f3a325c03d04651916597813f06fe2e2c1b4464187ca33da02bd00d00ae1902029d00d00a6190625083688c7f155c6a8462780b20174255900c8c4b10bc18e4619855a0aec1c583668c230e44156460b865a0634421460182d605bc02c45ed8de23e7a2f5c6230c1917a60bc85710bc31b2c36845d7864e17561698adc888f16e47d18796880305dc316857687df10041f784468ba300f41298f948b930ca410f437b807a094c0da8741042a1a5a156c37b055909be1bd8367076609ba2e3c3d3083e0da41c085a485330a5c14c45a98a0e140c2d445ab8bce1c1a14cc29916a1165e50983d7143e04442cb45a9883a2eec1ed45a784a607e22d2c36b112a27022d1c4e109c6)) (q (ReplayFast.packedGroup 6 0x6340da8c688a7f0b544538d78821f03c418182d5021e1c2c200cda91e223b0c383871e80af0c0c282836906ce0c1402b847b00ca14fa199c0f100ba3c0c02e840106660db44e18ed90e261b5c2b7470383923df22b7cf4907de3702200c3030e16043a10ec1ff02ed03c6288830305aa1fec381856f060a03c475f8e410d0a3c22078c0050cf60b0c1b6851105aa087461d8e3101e22d5210ec0050cf60b0c1b6851105aa087424087b50f6610043ca832915910876002867b0586028c28882d50a0e14141b58389072a0ab41fa83d7081a210c10e871b0f2a399210ec21d0eb23062161c3810146141c28282c306d60e5439d484386060194182836d0a0a0dac1c4839516ee144428385051516319415685c704cd1cee15683f507ae117439d47fb8a22017416a8e591daa1a147a247e985aa1fa44e186551c351fa616a90208f6f0b5432286d7114e38cc3ae8c1c8f6b39a46e686591eb51ece73185f11ae91c7e0da871e8f5b0624044802c8e07144416a87030d823b843cac6f10a221e543d2c1ff0b4d1c0e3818e628f2b35d43428dc68e7306d439c477b83fe1c5601d81b51f091c2e16a850515661912381c5570de700ec33946c5843e1c741b689e90aed1a9e20683d68c8b0c9c25ac71d0e260c1e2bb89eb1385099e1fa83d6827f12041b6864480bb141409f805d0a2a2cbc1bf838906d211ac13386a71d5e388474083e7040612d2133c50500ba0dfc1818307165e0da423583890a2a04fc36282671dce39b40ff86c10d131bc42d3405d827e017416a86891c863b0474781ff0c2e0f3c12989e08d1301743448e908d830b54575468980ba0b5434487031c551a2616a863f027d111e2ab8446827f0efc1818505000a1a24597837f027e0da418384c100ca0e62353c46b04cd1a2602e8d831b2235bc16a8da70d0b155c0da85d08d033c4c2888f088cfb392c1298ec68cb3094c0ff88a884cf155c13346178aae3c422f8c1ff075111b616a846c8bc307fc2d1c50309610fbe0ff879684cf0b5400287530e4e3ddc1f086588477061c11d818281eb03d46d585131b9503d628885151b49031e16a88c080bb141407a836906ce130418180c700ca0172120c253035903d607a86dd0a4a0db418180c705aa0fbc12083e50dfe1a641728fd30822103c1c487130e1e00e43538fbd0d9a38643e0847d0646389410180b30162166c246826684830c0c06380f507de178416a836d048235aa2cbc18514b2060a1f7c36d05aa0fbc1f282e515661c4a1f7c36d05aa0fbc01c80030e260b941f18dd687df35ec6b683ef1aed0a2619383e5051211f22aec0b51fe9131601c84a180060fa638e87350925090601c8fd281eb144418180c701ea15742888303018e03d41b682e10e163ddc2f8857681eb0db407a83271dc20db407a83270642168c6e4800503fe0f9412082e503121c4c01786a701c602c207ac2e1043e1c2c01c8f770aee0e2434c8d78818f0c142b7850509420fa428880f506d6131419080c70b451316235836d05aa0b84385870f0e223ddc7de85010cfa0f1c20684110aae165c23f822f8ab23d8a063c0991f1a08bc04082a5098a031c0ac40f58a220db41c480f51292168e194832718c503d6288838906da03d44a44597800a155c33d82ad0a0e140c7b085a31c2505ce2ab8ee481eb02641ca838906fe0db4002850506420c9c360802d055a06240b980f50482372207ac327144a03d46cb43e989420c1405d859707d21a646eb459786da0e245bb86f318d231bc1f7c3e304020fba250c3050b2e12822f8c3890be1165e2cb85f18d3236322cbc5110b2d168e2f887948b2f15741c4836d129115761938eaa89430c141b680bb18660ca4170870b1eee15dc2f0828987120a221f4c3e305110c1616a856f0a0a0d9c1c48307060a144428a83331d22168c78181d900ae022403d83e90d121eb21f4cc37188e307c6048597189d0cce288850506ce0e2419985a307d2076402b808900f6128419487ac894314141b3838905aa100419385770e2a3e8c61f84a10d0205dc0ff8c108943140c3d24401987631846118c0f0b2e319a1f4c50506ce0e240028c5d065215dc38a86851f463d1c0c6840086671444282836707120b542508ea503b21ebc19982d515ee30c2182c3070ade14141b3838906d20b5400280bb07d21dec30b855d060a3d3c1e68057011201ec3d6832106560bec78643058a0a0d9c1c48369000a0c141e68057011201ec3d6832106560bec78547ad8a0615dc38a86850f590c1676c8201060a3d1a2aec5130aba3b147828f1303b2391c6d585971e41157628987b303b23b0c1008f1d1e22157472247b38a263c0a30bc3e90a0a0da41b386170712001475281d9079a0b5428b82fb064215dc7bb87530f5f3ab42aa8eb68c2f149430b477b85aa1dec61943e98a0a0d9c1c482d507d21dec19485770e2a1a1428283670a06015c044807b0f5b00643d2c18903051dee62e8c6f187e31a40ec8201184a157463843e98a0a0fa41b447739d0a0fac6c046b594ae3b6234ac2070acb03943b943e99d4a3acc7418ead03b20f341078d8d1d6e127c10183eb0d290c1e2b7850506ce0e2418385110a2a15942d18e910d6a1dec7848ec1188e06341f48da68ef70b543d246b598921a261958f0a8acb0c1c2b785050a220da42d186b50a0a) (ReplayFast.packedGroup 6 0x18a4773803707e3155c1f846999bda14546fa46299966145465e444385aa32cc76080370e950dc60dd84ee851b060c144c1c903b903c61df805701e20a24288870d0c52110c1468e8506e23a02146c28d0ede155c34ac2071dcd18a632e8d988b8f06cc809411b8366046a144c0f1077e015c2e382890c511a4e08e81b706e6013a314c629077e015c32e8ede8b8f0b542e3462981e20efc02b82d507ca171e6cb8d811b3206cc2ab811b86e613d2078c3bf00ae046c28880f08237014c1df80570235169e113874081df00d410380ee8a2f0dcc7e9444387ca386471b8207088638ca078c0530d2631f46518cb901e232f2255c0350005046e63e83e5196e0c9c2e340918376404a02bc0570956046c16a86290b4e083c28b85130121145e74987550406386c1298fa903f2137635086e88123014c16a81c10a2e137410183e700ba38841298091029901761f385050aae017226ec0371c4a3abc12984dc80bb06dc02e812c8c5300dc28a8e8f0aae06dc7b98e1b1eea09022d3c0371ad6094c6c584dd8aae06dc7ca4057895600dc08d82d500ae149431485a680af12ac01b811b05b20b5402b87550b4d015e08d84ab0a0a014c16a86950d320c9c17184dd0e1e1c442358fbd0a020da42ab855906da015c6c54699806e362470f8ea9023a155c0db8373009e1a441e7469585aa0f943148d8b0aae0dcc537462985b20f943aa85111b1112ae08d805305aa12ac6528515196232b42ab850118f632441f38203012112ae0298c7b00a60b541f28c91028b00f42d3412580721ea202bc58d05b20c0c28283e50dfe1f04207846b06d222540a28387090a13ac25484ab06a62564526811d024a015c31441eb83d615fa349c3e507c6322a2e3c6b90d31169e282856f9fa6000c1b68735143a0da21bac51119550b0e64d837519c9046e16a82c3153e014c16a811b0a2215bc2ab8ce5074e326a08dc2c30e22014c08d85a70aae171a325c03d0ce1171e0298ce5190e08041f380911935169e029856e823714542b78557190e331408d8cde8adf0b542dc83cf1f46192c63c83ef19350b0e37886d50a060b0c468856f0312094c52e81fa8adf0b5428085570daa06cc0bc81ff1aed0b0e16a85010aae014c16143058bc231e2161c5e1190d09be16a8a9f193109a664583ef19c9050664283ef19bd046e193877482130dcc4e140919f821a9416a810880e700d4338405d93a211ac178836880af02443d040538a0a015c28a851306fe0504134806500ba09bc029405d80ae1454289826900ba01cc01d82d50e963b5a039c50500ae0dfc1b4846b0a2a144c134805d05aa001401d86711f261b9437886bb0586094c08b811b00c206c40d6855703f23d2c1008ea280b33a9c0398f4a80af015c02c82d51c5600f43a58ec080af016416a80571c8a00f412986710ce61bc42ab81f90406369a02bc05900ae0b5472386571e2509a618186dd0609053637881f88177080c2d3405984d20534051805900ae0c0c16a80bb060a0db42b785c707d63f4c01e8de11c321a5460e45c79c6e1d94620456f9ada1d946034269829a016402b82d500763f5435186710dca1b547c985050ade171c1f58fd306da0da40ec827308d63a1c7408e1904b209a22e3c03b0a063b9c29f8e848adf0b5401d86710dca1b542818d810a7e36620a6c56f00b2015c02e830301760c1476d8e7d1b2a30e41b6820707d60ca40a68ed68adf017402b80590ade0b5401d86710daa39f46ca9013036a3b5a2b7c5030076397c36086d50dca3a9c7a5853f836a155c39144558aae3d22200c03d05aa141445386c4860f0c9c282871b0e220c1a199c74b1aed09de2828119022611ac13b88e885870b543a58e5a833b00ec2ab8b3680b3015c1818059060a02ec1b682c301460ccc0ce845507d6080c20082e504a61b8222acd6b0eca30120cec20105aa0e9c22a83eb05ca3f4c38986d70dce404c0ce8f9e88ab300c6bb845516a90cce1998e250eca30d2199c2d5066607fc29f803d043e3e1419481b518d514fe7368c2707de40ac5aa43339af61d9460a42c380ae0c0c02c830506da02ec02e82d50a7e0b0c751855720420cca161c20105aa0b0c38986d70dce05e47cf819d000514fe7538c5f1e962d5438986d700e70fbc6e140598a7e15bc05185c705aa00ec7ea86a31f261aec33886f10dca19943498ab30e26019428180050bda094c0fd81f9042a080c0c386f70392044c0d3805900e517b60028d6b07d6080c17180b108020c8419380e30742387a2e3c2d5040200ec3388f850de23e7c0cf85008adf14fc051805705aa141c282856f16e638946fa803b04a61b0409d8f930de21aec52881191d7211ac2e3836907ae0db44dd456f80ae0b5401d86710bc2375a2b2c557035914fe02e8ea500ba015c29f82d50aca080c1f584431cb6094c36085ec8acb361c100803b1f0a06d46df453f85aa3a9c6e181ff00763e140da8f4a8803377c2b28c1a80b3022408d81b100b10cce02e8303060a02ec1b68b55185d0b0e1728b5507d63032087c6d7043903c6103844280af144407882c300ae0db40878e8d0c2e1fa2087c2c300ae0db4078810f13861c4c16a88a71c450b0e078805d1d49043e2888eaa81e30b5400280f10666015c33d810f0586100402b836d0a0a270c38987b70dae14fc0ff821d02f2))))) (q (q (q (ReplayFast.packedGroup 6 0x5660da873681e30fc4100855d005a39342d183a90e2235c472b83eb01e101de10082d30e29015e0ac807700ae08763b18d2c82b3015c0168ece80ef01dc02b8ee480ef019402b85030d25015e02b815900ee08743b18d5689eb07e42cb86e903121b8210ec21d00ad13be15d801f07f20f5a10ec5570d7107d60c6821c80ef0b4c281803902763f3c3328fa30c8a373c10e8189030a060c10a807682b3015c3c781f505a613d405a802d007a094c0da85570eae22a40d681ff0dbe33cc60584ef06da0dcc0ac8c8083eb0b4c016850300723f3c7ea8fa31f3219146d981ff043a06241298a5d03e9191601c82d30ce21b942f6c5570db9178633885e089eb00b43a581ff04a622a479785111e710cce281831f1146141c1c888ee80af015c2ae82d3005a141428185250a221a9c3518b531caa153c2f68681082e34441c58391184e0aec23a864480af399402b82d309ea00ec199474d8ec6341227ac7631a1d13663b18cea866719c419985e11c69015e2ae82d3005a39447168e4d09ea12046b88e5703fe155402b4283842a1d120acc0050eda13643a6809909c2016c03f828302b20adc0df479588de1c9a3c7c02d1e6d08161028c7284ff1cd47e9827f0f811a4e3498e828eeb0b4c460873e8ec71414281862889df3e4417087631f4613ba349c5570d2634b239ec73d08fe11e430c477384aa07ea3b2c6bd023101de0e480768e9736dc2888db08e7f140c38f473d86d618441b4462997660e4c0e286288e7707142f6471f8e6a1c4c50282e288a70f94169850308a60c3a387c70b0daa0fba386c6d50f2d1c2e3888fc1078b0b9413f83c488a70c84229470796de17b468f46ff9ede140c0cdc25303351a061b5868106cd066e120819b1ef91b760da82408d73140c1bd4693836a0b4c01d873c8d17177c1518b5889eb14141b4836d05a6155c0da84f48d030d6c4ff8b2103a919165a9836b06d20e441b682ad0c8a327a333c3430c97108c18e464583761cfa314cb6b06d517b65d9839313fe0a540ea45d19bfa028c76b45519c86145473645179c5e028c6f044b59d16028c6f640578a060f3c15786d700ad0fc62ab83f0821f043c1e7446d9c7e028c6f144479b4e144c6e344438d0214542898f5688031b5437881770f1e07d21f8c1b506eb094c12086671f3d0c3e1f28adc860f00f459b4241807a0902182c2d50ba10b0e72d80a31bcd0a3675180a31be10a2616a8a6e80af1e3c10e404d806e00f4649402d805a00dc01e804c80a7145470d404d80a63272016c02d05aa01343a58e80809b0b5433886f1009a00b402b8289040619cc0fc855704a63882144c74b04df3a3c28a8eae80af0b54016874b1b15013602b802d00a60b54651804d1cfe144474087730a2d015e029802d00ae013416a86710de20a243728fcf0d421a2c0018713014609bc288828d04a60b0c0fc820304d2362a161cd8f0d263aba146c5ed1c4909be70f826f1d510a266488c7b06ea094c658820303f1015e016805700a60a2401b8ca88513015c01682d50e963a8a137c25304d306dc2b2404d85aa000c026404f87d63f4a026c3270a0a12d2016c05305aa140c026802d0aa200dc02c8671040e1b5437288d10312060c1448d98805b013402982d50a06013c31480370ce21b5437288d1031200b428a828d1dcd013e02682d50a0a09a401b81b300b2000c02786451dbe1444773404f85aa3e4c34686710daa000c38983f106e6013a134c04d00a60b542828c93197a229c2888645196d013e474804e809b014c02682d5040201641d384471935016601b81b31f09013602982d5009a016401b81b30ce23e140ff85010283155c6e7405985aa01643258c9f0a2a325202cc6d50de201641618515198901661f782690a2a31fa026c2d50a0a016401b80030c8a016416a80370ce211b40d98f8503fe000c389871d0dca01343538253035a156418787951bb901660298059060e0c9c200830480b3050436a805882830b54338803d193e1444137405982821444134404d80ae014c16a804d0d7200dc33885010aae3c0428a8f4a809b015c16a8505088600dc33880030daa0164322804c80b3144402c444380ae014c22183070daa335c1f78c82805b0b5436e8525060614140028e2b1b2200d408e8ec11f263f3c0dd868d1f4605d43a8804f0096062461b836d01120d9c0168029075e119c1a946dd8dfe14542898e311b2e3b8c36e8ede8dff38ac75f8d91006a14447e78ec11d8a3e8c04846dd840e1b7237bc4cf02b11b867d1821c8dbb00d40dd8f848d8b1b14661851519c11b16288851319911ae666d851519811a9e73185111cd9013616a8fcf1f223e4c34682d9060600147a283730376087c5aa804d02ea0c843d68bd88d4739642888e5e861f141c28281d909020db41b582e507120f84353830e8887336c2888cd487e30b547e78f911f261a3400283730376087c5aa804d02ea0c843d68c068083081c1f580b300820b92078c2e500bb0db40ec405780ba0efc02b805305aa1414651803701e214546c08e191d0a0fc474040f1877e015c078805d1cf10fc60db8557025a04742dc846b0d160da41b6804e80bb03c41df805700a6110c28a81c10d461ae410783f1040e0f9c3b7805d1c650fc601b82d507e2366235cc2d50aa332e40da855718fa154480946a385aa) (q (ReplayFast.packedGroup 6 0xebc315444f85aa19c220bc2d70e61103e16a830a8813156455d405380a63892168c55b05a10a4e2c5829280cf144403344038a4217ba066c559019908be2ab822e864b146c333430f8ab219a209ac5150269032e00580ca8457161411542858a3612ea13fc51b089d08ce28f84088237147420b40af8a3a156c473406f8a3a065c0c240678b0201ba031c27f00ce156c11986fd07120f94031823300ce156c08d82850aae39bc13f823300ce156c01780af050a155c1878f5484ff046c37c42339af2046e08d827f0466366213fc3e500ce156c13f430f87ca100a119c03d061e0c94033855b04650c96192830f00ce156c32e43258dba3cda191c38915f50c3e6c682d30d0a373a0bacfa3042a1c3c0ba42e58822131216cc215030109fe01e82d30add02be28c8ff080cf0b642a986dd04fe019c72b8d7f07ca0b4c187826b0b721c9c1928323081e1a847c880af05ca122423986d917e219d216cc27f00ce0b647144403864e11f41c486fc85b309fc0338d7f07ca38ec0ff8403050a0f1436b82d888071b7413f80671cae08cc6bf42d9834205e20b2c5c3064217942a6406784fe38d420184fd0aa61bfc27c82550dce07e40ff820303fa154c1f2827f005e0efc16c82d3061e09ac193841100cd02be0b180ae80cf14342848e251c4e019c70f40af82ca02ba37fc27f0df31b7472945ef844a073c0c344fd88061564142440384fe35e2033c5ef09fa100c22f84f300ce07be2a681ef0af909fe37f870d05a6376c37c85530dfe00f4119c3e505a608cc13f43c58e261cd41e244ab85a612aa2f5c5550bd503c67cc85bf01e207e2387c189030103c6078860c812b160404a40cd807a0332386c03d0e1715644e747078ab21e5237fc6dd03561b7e2ac8f408dbb0efc21b46b98ab63ba204fc1ed013d13d61dd8358886f03ec171c2771dc90b7e2358fc481f703ec13b8f48855707fc01e825309e901ce169807281f7148c17186b905560b7c017803d04a603ec21b85530ab2143c75b85831d650b7e1f282770e223f043e08bc7078611ac206831d06420b7c1b683690ab63ac235cc2ab04ee3882171c5230dbe00bc17185530d72143c6c685831bae0f8c36e871e8dfb0f941b3836b06da11ac37e87c08af303940614011816a004407285788dc315647a941198276046236fc2771aed10de37886e504a610da36ec2010a69136629a8734855707fc26c425f857213c4160825f0555009e28f80268d7315646ed42cf859e05d213bc557035609da334c03d0cd109de13b8e348b63004c5fd44038bde13f42d884a508051a8e0ff82d30c7f14d41e742778d4609dc169863e8d571b5c1f746a783fe148c26cc53509b11a8e08d8d78855f0804157469387260c7a32ac039027619547ea468b8aae06d401e872486f7155c1bd43a984020ea2344c03902761d947ea466f8d16176232ec3e50cb90a161f282848cbb155c14246578bca1d6a32ac6ab01890b3625382cc8c8b156c1b5462b89da13941da848306c915162a286b08b47156c7f844fd8bde16d214ac1c507260a545d944d987ca1c7a229c5b50b6218bc20144378c5606ba1eac3d50a1d0cb63378a5085c70b4c03e428d853a19320cdc5b70b5e090c32f41218ab61cf203ec3cf0cee066a013c027024201f427e84cf14cd09de08d8e22849f197c2da40f18c4203c20a2c55b0b16143a078c1fd0b6d01de7ba824e805f00b403b802f1b6600bc01680771b0a364c6b882d30d0900be03b802d01e23944016802f00ee03c40a283e50a0a09dc3878e2c84ef00b403b80f11c3905166f280a31c9903c601680f100ee3b3401680f100ee00bc6fc80a31d920f9432e40f181e2028c03b802d0a0a051413b81ff1e4a0f94385868884ef01dc0168e9a840b080c74f414581e21964051820507ca0b4c0a24205805a01dc74b40f180ee00bc0168e0b00ee00bc01686591bdd01de03b80f11b3501f627e802700fa0482078c07701e238cc0788077005e174403b83e50ec61dd469540f181e201dc01786b480ef08146bc828d03fe09dc03b86e703f21b5c0bc819f08a50a9e1538b58851b08147114277840a00bc139cde901463972102c11b1b9e046c129820500ee1b9c0fc81ff1d5903ee10180fa840b00bc08d828d03fe094c01e80fb85a603ea0d5c2d30ca9046e169865681e3155c22940ef85a6046a05fcdc1014635a2013c227086e10240c2802701c101de1f2873e80af0cb410f402f80ae00bc0168505017e01dc74d80e38a0a1c1a05fce7b0e76345203bc557005e00b416980770dfe387203bc557005e1414169873b0dfe340a028cfd50d5619c437886e504a606bc02881c9030e085447280be80af00ec169802f1b1a3e4c35d86710de22acc3898e2302763a0c129827703f101060da81aa805f015c020807701e200f41f582d301de0fac10382d3000a19c40018fcf1fa61b5438986a106da2c6417180b104e6062419080e301ca00bc5fc40f18082366a03bc02d008238b403b803b0e9901de0208d6d00ae0fac10382d30ce23f3c7c28fd30daa1a841b680b304e6012464940418082015c16983a68083015c03b80f1040a00ec10085a30d4a1c44020420580ae080416986710b4503c616983a7005a394203bc05707e201dc07882010e1a1a943888bd7008316343b184d9008208122cbc0e50161) (ReplayFast.packedGroup 6 0x544235802702de05ac0158b8105ae012c0ed8b7d0cf6025c2068afd07ca19b41e0408d89ee13ec18181268097009c59e802b170211ac0b4816d1556012c5be806309561cd432f83c68097009c5558b3d00562e0416b84e909e2120c0a8816f02da114c0468b7f038a032c5688a8301163e4c346804b023a2bf2046c02716be009c555855b05820ae412d82cb037a0c0c0138b3d09ee0b1c0b7816b058213ec0b68afd04120474490886f1166081c5c6878f0b060234541801500260b9448b854906ad023618184f709d205bc0b4816d001600a40af817d08720382015c0270056023455544c3924222cc055892688a706dc5c2408d804e02345bf8b3d09022e4c12c82d5167a0544235840595fa0d4e7e286bb1f250b960b4816b13b225ec08189248057009c0468b7f00560b94541412786aa049a172c15105ca2df4194875702de05ac47b805e85cb05bc0b581da8057009c0468b7f014605440b4816d00120374015840d06420bba06dc2c10572120438a402785ca009c04680a302d205b406d821516862ed43458b64805705bc0b6802a85df0b5438042e5804e028c0b482c1057205b406d821505ca1bc4177871486130bcc1ee42ef85aa054433842e583ee07ec1258055090205fc0ff8b1f04ae2bd20bfc2c705820b2c15c8b7b04ae2ce203fc51d0f39009e0bf802700fd057e0af825e82ff05fc01384f7058e0b042788405041a2c4c1f382030eca2d3a154c5a304bd05fe0138be882bf05a40b682270a42036c01685a280ff0b04163820d09e213dc2028bcd0a9a2c22013c02704be057c03f816d02d205fc070840d01b60aa428a85a30b9600142c1816f05ca00ac5e48515061a1e1438c82e71f323ef42da83c703fa11ac38f81f885cb14542d18519000a0c0c27b84fb17920d5c3bc82fe855314542d18509000a0c8417f8bc907c20f0c39a82d500062bec0a889ec82ff089c03fc15f0a2a097c2c18027060613dc274816f02d205b421c80e10f1e02bc284817d02fe0aa403f875b05de0c2454982d506562f6c5a482e515b50bbe27d830309d20e64177415f84be009c181815f06a61cf2177c2ef15c50d4e12f815f02d205b411380da82bf02bc27b8027005a00142c1830309d20b1c0b7816909f605b41a9802b0eda057c21c85fb01c2114c10a81fd03ee1bac3788f770e22130c0318bc3178a270c084836d0e2e2ac2261cb9914462e9a0afc02d0a42168a013cbb9004e130c031815f04be148c1168b9d16820dec5b1473d89ee13a40b4816d1461197e20680dc8987009c0b4816d01ba103439e878a87c72c0c0ff8b6282bf009c27b84f1080a130c5838af5162e0b04163820d02de05a40b582cb02da2be4100876507c62c0c0658a7902be001432f8b0b033206344b9891902ee040436e86d48cbf0cec7fb415f82da05bc0658a79162e08040b480db01ba148c10a815f01a606240c68b0b0676197a3c5c05508d6054420b44c3804e130c5a18b5307ce0b5c16082b904b6071402a874b08d6235a261c0270986080c0ff8b7289870b04163820d09e213dc202816f02d60b2c0b6876507ca0f9c5d28bbd01962a543c588b510e6004c00a84c312720cec0cc478b82de05ac08e81db157d1d960b4816b1276262408281031545009e27b82c702d20b04278816d175a009c10a80db01f6097c5848b990f2e2f34202820d0a9b080c5a2816b05820ae40b6825b04a6235450980a9126d009e584802717321d94378854d038a2b622a6c2d3058e0b0416582b90ce200e45244027961205b401381690f160374206854d04be1e5e291822c8a9b2f3c29184f7058e2f342fc87690dd61ba43c08fa30bba2f0c19d85130a9a2da40c48b188f17148c3c5878f84be08b62ad822c84bf13a412f478b804e2f3c27b82c702d60b04278816d179a101410685f90ed2080c37486c30f1e035c4488bc30bce1e2c49f80a911c11e3e0b5816d141e234c05489348ecb07dc0ff8b6880e305bc0b487650f1e1e5c024887d00e2222a3cbc16f02d205ac438807110d91e3e0b4816b008e01ac02288fa8ecb1e3c02287648f1f05bc0b5888d009221e23bac41308322f3a3b6c76d0e622e5a3b6c73117360cac542476582d205ac4998069120d1d8610c84088eb713dc27d81430eb51c5e0b7816b0e2d1d6e28e8356809f0b4c027407780ee03323abc36d043d0bbe0b7816905dd1d367eb80cc8e9700f401d8aca8e7f015439ec2c10572096a398cbe115160ca45d842ef93060bbc447807111010bbe0b7816905dd1c96235871f8496015238ac25b00a9197e289854c887b131c21e4531865614c43b0830c88c317ec32f846107b51c3e0c281e1030d18d631a8b8307f218e2231c45d08c60f6a05ec46301791c360f680a08dff14740c346fd88ae129415d46f98542037c0ab466983c607421fcc3f90bdd08f611e86688def094c4e382408dbb0b5c33846a18aae06ba33ac3e715e63ea2334c45d1465046601c81188ccf23b41cc44fd893213f232ec3b114d918ae03f86f7010517be2c283dc83cb0a7c0f282648b8711942fb45b78b0616dc2d78465048617ea2c0c58507f60f6a2b7c50b0a120da41ee83df094613f622b85a486170cac18544f98936115c25f82ba89df2254495836a898b2c841be812906d512ee17f82fd08ae2d72244c37f05f911f62c584ee88e7))) (q (q (ReplayFast.packedGroup 6 0x230c1c4821700f202dc08e80a9078600c205bc16902de22140b688c305820b2c12481c312fd01d6004816b02de076c033802100ae2efc16a8074811b05f4004816b02de076c033855b0042015c56b8aed05aa1064001844d071201e41f48ad880f3156c240836a80eb2b0c5768b1b023a01da033c03d00cd01c62c583d680bf015c5a1806900ee2b5a02bc2b90042071401382c704520b2c0e88b50809f146c3ce403180120b1c0b7816b05820b2c15c81db149500a633886dd05aa2eb2010c021001200a401880498016001a018c2cb0012144c16084f10a2a18ec163820b0332013c5c48b6f059613ec2bf817d02d205ac0b68201006201245e98b4915162c2c07288bd11c6237c45a87cd0ad204047c24049831a2a4a018c17d02d205b446380d3016e25ca014c0090a26140c0b7816d000a00c40c28029042a013c0248b88809f002428a8be880932dbc100873701a606c43008049031a2ad40dd8bd2809329cc0dd8a8e806300b40048513058e05bc165816d0332032c5dc402b800a0c22010c0090a420aa42c4850f0aa605bc0b582c105960ae412d805503b60d7c1b081c309ae00ac21681d4803700141e683008013006c02f8031174223dc169836d09f613c41c380090c0200147e983e100422bd453f804f07ca015c5a98b45169214442c285ef0a36278a010cba109e213ec018838711ee006c0e2805f06da087c19082d30cca3fec7c98fe51fa61804002817d0092015c0108b0b158e146c09d831b00e20e2400a807480430c840e28ba102fa0394038813b0042125a038c32102fa0304206817080430f840e2803100422b6c2f7851b06b60c6a024c03106da017c5d088f709f613c41c382d30012006c0e28fd307c219947fd8601000a05f453c8a77009e0f9409d8077152a2a240548585018210341ed401b80be00c45d088f705a60db401384f709d213ec2788387007e0024300800500361cc4024808d1fa629e41f083e507d62a240388a94809300145d082d300620db401384f709d22c1c5438b6500923f4c1f083e5175a01c62c285ef07b60d7c33f843e80bf00f402f8067806e2a9202fc03d11ee00fc004860100f207143a54049974200c41b6817d01ca02343b58bbc8063019c0188b41009206c402f8ad300720544556807103b22c0c5b18a8517321b7436a90130ea22e940578b9a82a3012416082cb038d017e018806700be05f2024c03100ce2d040be804902762b4c02fc1c509ae1bbc0ec8b97071211ac3968b98809300c40b7816b00be0124556407782fa3f5435e8076806305f416082cb02a200fc0188b4f0276070c024403182a2019c0be82c705820b2c15c803115960714377803703b22d0c2358073149100c60a8803500ce156c169816f02da07641b3838902fe2b640e28bad00061c742bb832106520c9c5448bc3032e00c20bfc17f038a2b8a0bfc17d02fe104c5dc417f80ce156c1b4846b02a200d420b4049809205fa03bc13b02261c9403b404982de05a40b58049120a010c441404982de05a40b58049008e21b20bfc16f02d205ac4be88fb008a21f20afc1b3139223420a8c16f02d60b041658abd037e017a08ac29116b502ae5bc8259167101de09d811480e7104c20b406789ee0b1c16084f1057209740338077041a102c0a8815f02d605b4172807316a62c5c08e894b116e02ac49b407385ca01cc12f8af480e705ac0398b1f023a0fac4a5415f82d62e945a08b0304060b9408e893682a301dc033816f02d605445d28aad16822ea402f855903620dd45b1415180ce13dc278840b05820b1c1068077057209740de815102be2afa0a8c1bd05a613dc278840b00aa05440b7816b02fd06f60b7816b15ea2a7458f805f03620cd20bfc05f036219c436a86e502fe2d4c0668bf482ff080c1f5901302fe284a0afc305158901ce1698073155101de03384f709e2102c16082c7041a2bf45be8b8d07d6057c5c982b904ba2cf403b825903790c1612a825f87d6080c509406784be0b0415c825d060a01dc02a815102de05ac1728067154a2d045ad805f05a615647cb406782de05ac0338aad1752017c2ac81b107c61bda033c05508d605f40b7816b05a6019c562800900b62a640468bc10d120714577406782fa161402a846b02de05ac2ac83350362017c1ab8f7d03920f04378879f0ee629440fc860f0c1a085456181fd0c7a1884290806716a2178c55a8aaf081a1ec21e0c15117ad0d5e169805502a23f5a19ac2d300aa05443a6407785820ae412e805502a205bc0b58b7d17262aac59e805f036201da182c2c10572097402a815108d60c145be8b93167a0b4c12c8404860b0b941828b41007e0b0416581c3066a2d32182c2e500aa11ac1ab8ba9060a06c406686e516061afc7e2435785ca015423582d3007e054416082cb03860cd41a98b0e866b0dcc0db89da860b05f402a815102d205b45ce8ba90aaa06dc34b8979016e2332015c1d1157a00ac5688ad715962b7c0db830485cb094c12a8b5a837b05bc0b58899008a252a004c0090cf505f60138b3282bf05ac0b68a1b12ba029c47a412787121132070c027164610645ab401b807e13dc27d800d0035025e1f28bb680e305bc0b5800900b501a65a1804b960e04745574027804e1cfa015c16f02d205ac0388335005627340218930805701a403689aa804f) (ReplayFast.packedGroup 6 0x11d402b40ad850e0b9c05644bb84aa188c26d44a1831a05da056c4e50159038605180e0822f00f408b42c988ca0b22053c0a7098500c61c98030828f0b4c0a340418aae0102160c3e709750ae628982c0852f0fec15c428b8b160a2a11cc29704711226006848884fb09f4250436f8b120dba143c45f050d13f62ab873884db06d413644fb8bbe13242ed409f8776009404f433585ae0cd2277c005010e02041db84ef0e9d10161dd809a876f1014531432f876e1d3a16dc2db091e09d419744f7840613da27cc4590776015a211c42300ad08161028ed089ef07fc75944f198aa333c0458d46841b08340d981b5190d13be1db82fc840b08140ff82011b6d08161028d8489d30c7c1c8805686e7355c63b83731a750a36264828c89bb361c6de818d1819127624e84bf00ad130626084790716015a26dc4db03f1135e00283550639131621683910a3e087c18e43df8b120f7a08bc0cd04b2045a25dc7472025026604c862a8973148c0c1404180760102185c2d5061504fe0ec855b027d12b604086b3010512ae25486388943184c5c141db877a076a24dc37900ad125e2e185f707e60bfa191c55b165e12247e683af064503fe002822701fd120e16b870488fb0fec2f7445385aa1402025c38b009511361938122887b109c1a9c3f700ad00d601a8352882f141428685b48817140c28585b4842f147c10b4405875e0eec04043eb871a0d9a1f1c31d087a0c6a1e6c51507f6161417c802b05fd0f067e6837f076b14141b343a1805a001a07fc0df01fe177a1cbc4a300ad01ee1d9807a844704ec2ee80c50d5a1e1a0e7c1cf04450dd618f88ab04bd0dbe002851f085a0f7c1abc3db063e228c260849b1776015a1aac4c700110cd633683c2866710d41c883188647156c04682e708fe0da2189c1f709ba165a014c351001622740148006861316241ee83db08ea107c02b423f847e173429986b080f701ec2b04305840206cc39942e58a46061216fc2df064e28a216fc78d1c9d0b460dd85e885971c6c388857713d60b8202fc31f1146017a145c48107b9053e1ed847500d1023e047828b097202e435786c9029d07c62ad81f0859313cc22d817107310b1e15982bf03a1078e33c833d13f502760f1809c85830cec30d8891050a131c1c582bb811a015c1be82f8857314542c289b8855b0fdc15689b90a1a0da2156c50506d10aa617d82f9000a141c1ee429187ae0f64283896c848f144c7dd854b048e1e9c44840ad86aa0e5c1b740a7814e232c05489d0814f02b405388ce850f128c1da805684d3099474d81b7194d09960da81b3199909862c4842907bd097e7e681151079019e033836884a30b543948a2281c3048444a842f07260e441ec849901c109263958a50843f11941d78056842f10cc18f415b8df2056a106cd8b036e31ea105c7551d163a9c1f58d8683e311e41b441e59af607fc71b41178dca1afc08b41dd83ba07fc34a41dd9b3208046e841db83e215f20e3c1c71dd2096471941c784aa094c73841c5838a32fc1298ca0838b096412a8c92838706cc0da8c9a837b00b428741979f9a2cbc1f08322832312b4143900c82ff05fc6158c35040630120bfc17f1882081c603417f840207fc60a417d898e0bf41d6800882df08543b9416d88ae10e20b5c55b0c51002600484ba82d3002437e41518012079209ac00909f904a600484ee824f00242d24121801215ba08ac00909f1040600484c481c3002433340db80121a02065c00908f903260048120818f002419940bd80120b4205bc009055902ae0048610812b002430c408d801222e2042c00911e501de0048b2080eb0024128401f8012007a037c009032101a6004812880cf0024164405f801224aa02bc00905750156004826480970de41b3403180120c6427c836a805301bc1d080c90179009e28a80948043140c18982fc801300a402b8021001205bc0b582c10572076c0138bf716ae2efc56182d5006a3e4c35d8b1b04c2015412c82de804f00240b5816f03b6012c018802109ee009c2748057087e05f40b4816b02da01a43e387df01721f9a018c03100ae00240b5816f03b6012c55780350ce2015c0148637009705f4018800902d605bc0ed802905820ae416a8419007a19c4177832104c20154235804b00be13dc010802709d2015c21f800909e200a415c82c104c20154241813508d619c436a8b1f17ea0d4c2e380aa80bf00a427882c10c7219c402f85ad161d017e27482b9004200a432484f7004e015c21f816b023a0d4c4b2860512c5012e56285ad157100c6004816b02de076c552803700ae2d0c16a81150053008401480571686038416a800902d605bc0ed80670ab6036c2508b44805300240b5816f03b6019c010805702fa00c406d804b179e2efc20980290dca049c004816b02de076c5618169010a07240ee8be28097008401880db02fa00240b5816f03b6019c0b4804b0eea1dc4226404b80ae036c004816b02de076c033817d175a10545d6800902d605bc0ed8aaf0052105c372846b00aa092c1348bb4806300240b5816f03b6019c01084f7004e13a402b843f02fa05a4046813b00ea00c402f804b0fbd017e01084f7004e13a402b843f001205ac0b781db00ce023403a805f006305f409d800902d605bc0ed816902da0b54063841900ee1cd422682ef0caa)) (q (ReplayFast.packedGroup 6 0x141409e812b029e0f7209ec0110a0e2cfa095c49908be015a092c1b50cd5047e250862d0f21046e0a586628227063429840f98822114c7e08bd481eb16cc5b6831e81db10441f3833481d710441f440e9807a113a073c00d07060bea071c45d0939034e01b8672818b0044002837f1f9a122406283650cf200845dd833707260e441668056818b0044042850906c20dd2033c37f00ce2cba061c0111f9a1224597849908be03061ca805681770fd420f83d6805f3ab413b8e90805b02c400880050636085c03a80571ffa0d92008c0c5002202ec0178ea5014637ca008c02d01a600bc00885151d66388c27b80c307ce0302069c02f1b1902ee05d80c5805e3a0a016c02d005e3a72028c05101ed02ee017802d1d3a00bc00885150a263acc75580c501a63ad410c80bb1d4a030c20a8222817700bc00885131d56145475985e70176141c2818d8d04061da437586e90f021b0c2ee859b0b3210341f08623063a228c1eb8eb70672007a069c0110a2a00bc75985030a26010405a80bb0a0e02c42ae8ea5041e10b46c6831d114621dc10182e905da30cc07c83d701ca007c24f88d911be159c47140c5805e388a061c02f01c5030616b8124817700bc756405b807a00dc64b402f80b600b40178ece80b7016c0178e3480b700bc02d821c80cb019405d89f10b2a280a05dc5930b2227ca032c9d513a6163c4e8405b805e366c0178ee50176081c0088515041e00e4032802f0a0606d403d90130daa1ad405a813b00b619c205dc02f0022145477540b18672192a028c24517bd01064fe8b87063500be05880410aae014402080110a2a00bc6eb40419b9e010428180b3855639aa028c1b500a102c601d80b1005a36d43b18cfa8163140c0ff853500020f3c02fc1a5034204aa029c5571ebd014614180d2805f06d42ab802e808313fc2f0402f9396034a008c011005e030c02080b309fe03b2017c02f1d21004602880110082030c07580c5005e03d43bd805280a303ac062803902aa004402080c3014600bc281805f0d3209bc09d855700a1017e06180eb018a00e409e401182aa030c02082030b1a028c07580c500be004410780b30276094c1d387f5053620ea008c02f1c8a03ac062805f002200ec0aa80c300820efc017802d0a0e04ec12980bb0dd61bc437486ed1ff61b1c35286bf0d863dd408d811308d6058c246811f02ee1a842b281cb039a02c41f080a907ae103406040b1840612ec2cb859d0162194c2b480e901ce1a0c37a86d90d361b6c238818f09a60cc4297405f82aa028c0ac401182aa030c05183bf005e0044236805f096905de0178f1082b300bc7034155805e3c0c07580c500760b5c017867105ae185c280413d8bc2010208dc253023103d6017855080b71fd402d8155054a061a076c503055503ae3b180ea80f7155c03d40eb805e00b477c40d38a06167a062c02f1a75030e0178ec2816700bc722407b87ce081c01e81b520260b0436a86d10d4a3dd4059810b0359017e1f88e0480b7083c3fa82a102a901060178da880231464288802f005a0044020805b1dee05dc77d405b8186016c18884da80b700bc00885190082030c1a385070a0a15240628343016a03e429b8511041e016c2218c4b1b5607fc072873303ee1f3446f86e70abe0f3a02dc5030a0e00bc0088519018614142a480c500821e6c3748fa3068e1cdc0d8805b063e02d400282e509720a7c03d8229057a189c02f85c7198a0fc464a405f888e06ec63f405b8a060c7c01780110a32010406183470a0e14e42828549018a0d0c19f8511000a177c2ec82a300be133425c81c900f62d6400f83d707c20a1c25384a50c2e016c30e824b01a61e6c39b86ed152e070a069ce471b561b140ff876e818b085417240c38a3200440208511005e140c18e840d085a03d408d80c3043239241f88f14818714640088041005e1444281831d081a10b407a811b04020f2c1e9820f077e1e6c3758ffb02b2111c6048d6f160a2c0406180c50e6e034c07580ed002e04f40e981b9134e286450b8fff090e0fb20acc79b0dd63fec288802f0af214cc60f411b98963c7c6d580e5043207fc37d40f58a32144408d4041805e14447498d830406386c0168e89041e02d428385050a06046c2a78c2d01f203943e68041063e0c741c485490972072416e87631a2d0106072840d085a3a5410c86a90ed1004628c8511005e010474980110406360a008c02f0082146407a802d1d12086474a83250a22046c61681591d26360c1f3820f080e0042020c15905ae03d410c82150a3200bc01685070a0601042218ef71e2a080417286ff064a14ec02c85db09f6331406485408083056407a82150a3214440178503008209b401e8e46808300bc016804102ef0fc471e40418402140c17286ff031214f40e4831d081a05dc36a86d11f823dd41e183e7005e01043b18cf082b300bc78140f58a321444017820b01ea3c040ac8f0481eb082c28c802f005a144407a827f02b21eac6d5427f888607746238da707ce0c4a07ac0f508863bdc6d3898104fd03d616b8557036a1d1415780f48a67312c1f88c4684171464288802f1d1614cc6168e931b06082c10183128a6700bc2888e93005a3a2413f840d0e86360a28cc02f1e15136e281831b0a0a140c18f836b00ee0d9a161c063058507be0f785468987) (ReplayFast.packedGroup 6 0xaa417c88930612003423a85150a261c345ca8133093e0704134882510361ef4411858f00863342073c14b00da057c111838d075e0ecc1d6813501ce224c14a413580da052c1d683af07620ecc1c684ed02be088c05d82d507f60f2409a86330a0a122417e81c104d2002c41288170f7a20842b38ccd18a6022c6a2414b817601b40af814b08b2115c0f081910a2a127c2828b2f04460b5412fc1c104d20a84412419182be01b40a584f309c6116422b81e10842088c0c8825f00161c34122829483c3058c1ee850d06d5052e0af806d017609e41bc849d04a210a426481e10a2a0fec2c283cd02020844151814b057a0a042a2841685473fcc0cd41e182be01b413c825109920de424e837d06fe088c05d863305aa3d0479b8ccf054206dc4338861104a18240f0885285433d0479b86231e7d09e613c8364852b0b540e0826909e21ef213cc06d076a057c11182d5097e0f2423a8fcd05f207041348133008b13e440b87e10f7a011466742298ace2082111c223084e1074128838b062210f40d082a88447109c20e8251041614244558427083a09440d083648417012c0d0836282bf01b411c80c502be0b5c05d8f5304b239720afc2d70312000427f815f01423a920afccd702be3a8a0f6c2d719b1079e7a481b719b107860f382788277353c0458c5c818b03147d7406d80da02d4145412583420d9405b8244816b0b4c16b8f03085e381a050c00109fe0492036c2d305aa3be403682d305ae10b4781406d85a63c6c05d82d31e3a0b4c16b8f03051602ec05a842702761424050836108ea01b2050c509084e02d405d80a109da0e2c036c06d02d312b427c831a8143109c20e80b502d20e4c2568365063607b401280b7014105a605a80bb05a627e40c7821104521fda09dc28b084e1074291862903c20e2c14a81a100ae0fe411180b513f20b4c7888e451a76188c09d820b02d21ffa14dc2d306d212a40c7821110aa214c14cc603109907862918629016a02ec036c9f903c201b404f831a83c30b4c0f0817b03a20a640c7883f04323b0a036c2d31c8a01b469d42298452391214ac01107a90a2e16982d51df109fe10385e884df04743f641118276044210bc3f70709070e0e1886310b214ac40641c38386201c293880a838714b4294885680db04ec3fc87b900da1fca09cc821104614a440040bb827202ec2ad82170386162c213842d09021f4c14689a4838704e410b826d038609bc2ad804b051602ec13f828305ae3d447a785e71e8d070e2ad804b13be0e4c3148bb3052a00c425f8b2f0a06070c456824484df02ec09c855b042e09b413f82d700960a6c02b84cb086a1ff46a7826f1c210a6e09c826d0ab602ec10b827f08b2115c22e842502c61f6416b8e11000e370400580e518b90a2e21984228507146c19d851303dd09fe025845b00ae131c219861b1729085e10b858b04fd09be09d8e5c842f156c09c847904de185430e821704ff07c41be826c84df12a40f84139827208e42c5826f08ee156c30a84a903b109be11c858b027202ec3e98481047109261518e4c84730b5416b8f2683230c0403b82fe82db0d2c02b413981760b4c16b82d509fe103431e84c9032204e47928ef502da3ca4795843917a2116c74b82390a263c8c2f385c110b21e0c3bf86cb1f46092417d836d06fe0dc4665424985a60b5416b8ef5001a332c0488dae84730b5416b82d31dea3a5c0008fcd05f2332c1b681bb1b5e024436a868f1f0639320b1c00500220bfa09cc191099202f4002801101460f2c21f845905fe058c0a24111823a1f7a082c111020a204c09c87e08323174c2d1801105ae0b5405e8f26817702ec00880bd0176145413640bb8ab602ec264858305ae0b5428785d3032209b41418239199609fc21c423984da156c2c1850f01761324025831504de0aea0c8c55b0b06143c05d8481020204d40b1c4810ba6156c31e82d305aa103414580a306d60c5c71e8efd1d76380c12982488177160c16982d502c60a8414d855b090202f41b486150c3e004405183cb06d60e040c88145024e0c5c22d845d0176368477e8ebb1c0616d410c82390f9e210405487e285370a6c15042a38266070408e87e08543058c0ec81630ab6120408085830c2a18bc44a838682030a5c08083cc85371454141c00d0645058e16a82d702c63c9a13fc2d305aa0b5c77a85151e4a13fc22c845b08ae0be42d7840b06da18840fe82d11d2d058e0b1826f85a60b5c1378317045a3c0a137c45913fd091625680a10e9e0adc5274163848a138427284c70f2e156c064816284db0b4c16b8f02848b0b4c16b82451e0609461be849a848b160c2ad824506c618541c5862f00ad09162ad82d305ae11e402b804b1e0508a609d8d3a823309641878feb0231088e1698f18843b08444144043843a010c0228816843b1f9402387e0842f10b4146420b85a60a2c108818f0fed074e156805681e703cc17c41cd8fb6180c3ee41c387260ccc1bc81c30631072e135879904a1070e21280568373086c217850b063d056628d88a302b20c720d2c1c9061d068623d84c2831f19f412c82551c55061e08e8da282ef1d74787416380ae0e1c25f836282b30d0c02b405983fe01620aac1b3006e1b5c33b8722829f32c40da8ce48297138431c847f092104f67888cc703763a42095c0110a0e)))) (q (q (ReplayFast.packedGroup 6 0xce40b185a905f1012e063804b041606841c881d2818f088c28485050a1a25bc1f983f7018e0cdc27440c78a120c7203bc077176502d629180430305007e00f80708157142c04985fb057a090c5ba40938a16102c04985ae80cb0b4c69d4015858e18e2004c01500120754032828a811f063c108884e80cb002400a81d500c901e64ef80778a121a4a032c009002a052c1be837f026601dc03c80650112084431981c1011d02a6054825304b23b4a054ce2d04aa395a047c2d5103e1f8440988250216181c72b4065801200540a5837d06fe04cc03b807906f211ec0d083f304220194051816308ca0d3c23382450b42070440e881b0fc2204c3e488230fe202a411b8103011d024e140863880cb0054004814b00f20de40d083f306fa0dfc09980770b02127c032821105aa07041078813014e098c6dd406585aa11a40e0820f00ca0814408407785aa0dfc134406d823a045a00ac07706fe0054270806d06b60024049813305ae0b547938ccf1b6a394c0448b3b023a18cc15087ec812701dc1bf8015072a133c270806d05ae0b547938ccf1b6a351c05181331ca60444706408987f616141eb4015802a01de036828a802b01b4004835b06fe0df4128823900ee0fcc1a7821f08ce0f6403883d7014616242c2863302660b5432380151e86334c6dd80ab1cad005609982d5016a02240498015199e36d408e8e52812731640728db881130b54706406d86b600241c8808900da01d403b825080db00241c88093018e01b2067c51f0b12131433740c789d605641698f0a80db0d741ad808900da17fc1c883ad0012015c25183d70b12191c14d40b5839a1f52049c08907220d6c1d680090a4a024c05a805706b2128c1eb850b063902d6049835d06b6022407082d30012381c29282d3189202d41eb850b0b1216146d4831d1e36170c78c80e508ce179c3ec40b588be05c2055c11d0029024e1ae835b01120384004839105a605c4143834507ae02ac2c485851d863c6478d8e91027a36a4703821904061cca044c39105ae0b4c004817100ea3c0a036c391001201b403a817080ef0fcc0b183d880db0b4c1ae800904da3c742c580c7028500563f387ef0b7a1faa004c2d705a601b400a8009017602d478e8f03084e10b420e80b71e36331c3b08ec280db0024145401585ae0b4c0048077036a3a2c00a800905a601dc0db842700d901de16980091e2101b620e80b7198d005600482d305aa3bdc0da8e8880130b541bf83790012005419d826906f2002422c825100da10ac214801506760dfc05d82d509fe01dc7a18cd31da6383c72b825304322ada03bc3790012005419d800105aa13fc03b87670cee06b406682551c5901de1bc800908b20944036842b085201dc26584c9002a0cec05d836d05aa13fc1088093019e15c404486230d3a3b4472a82531025033e00082d509fe382c79d8e511d9a096410c869681130b5427f85710c46022472a409386f2002422c825100da0b9c03b84cb06fa01a400a833b06a20ba41bf85ef09de101414a408984b20a64067406d86f2002422c825109960df4034801506760d441bf80bb06da0b5c16a8f2518a23cb466581e71c9a0334372868f049a1d7c04480811a85005600a823900120df422c825106fe005417382e905d6010c05d842900da125c319857b041e0b540e0826900ca04e4799406d8b0a01060cd84ab057a0a0412740158446002422c80150866094200ac2d71e8e005416b857b06fe010c0f381c1027100560048459008609ec172400986fe0024251845700ae132c26481150176010400a82390083002417882f306aa27fa00ac3cd0c660b540e08269103e1fc44128827020a180c72b400980120db402180bb06fe0df40208223002a07840d080e308b6049c17f81330a2a01b40494127808200240f081a108b6058c25f830901c60f441bf837d002a088c1b6804301760bd4099809302a6066c036409385aa09a416a88191002206c40a88230f921f841cd82350a5a005c0548092802b088c0b180150342049c28683dc802b22742898163008602ec22d845d0462125428581db0afa0afc16286350b5e084c00a40418012010430d814b85aa0b5c74b8f2506fe332c0dd8daf06fa0922020c37d06fe002402182d305ae0b540208251093a12bc0e0814b175e2eac74b8f2304d22064400881f103620540c684870736112c13a83308297049c073c5090635010622d804305ae15ec0bf400980860b5c16a84c70012094422d80e71d2e0c5c141804103863a82073c4c704a2116c073837f06da010c16b814b02be0c5c020817f83863d1a0afc2d705aa13fc6658f230376070c2b981eb059e205429688228297116c02182d705aa08c418b8f2681cf010c16b82d51e4a0c5c141804103863d12004c37d098e015c20e845d08b6058c1b6804301760b541bf835d06b6040409083dd0462141c004800b041e01b41348801102a1f24408801702fd01b616a84ff036207ac0e18f351e5e36c47998e990c4609fa021c0bb00da057c111814b098e039c09a804306fe0df41ae835b04a201a4080845b08ba058c31983dd0a0e0024005820f0e1a005616a81c104d2019440a87bd0f92005462b404380da057c0a584c701ce04d4021845900d20684156413588ae0d4a021c06d01ce052c263815f044602ec16a816305f6) (q (ReplayFast.packedGroup 6 0x42dc40f580023dca078c0010a01039e00087528007000400140e380020b7206ec0010ae903660008f9a81a3002c43b833d02fa0c6a067c0010ce102ee0008fa0817308040f240b1885e086c0518356814310440e5409f80021bca04ec4110eb1026e19d8232812300048108788811f000431f408b8226195c08f4083800226b2032c00b08fe11e40238163000d011e1a7816c808b162c1c383fb07e6156c09487d280870eb41cb40219aae17c467d4017836a06cc65c401582b60372004c6730003005411c8009000201dc02180170316036417240178012000403b839306ca11ac5d98509063602ec00a83bb002e00840f181e90e9e011a010c2d305ae3c1c7808e3f198206dc0c38116802f0b5c1698015018a3c0a000c021002e0004022889100ca148c5a8870f00d7066415a8a6880cb000417240218002010c1724017808a002400581e301c60084021808301a10006004804500ca0b5c00a801700023d4a00cc3370716024200bc00b0cf2004e00880068003011400a852300d6031404d800102f629b42a5801705ae004c3dd8f47031a3a9200bc2d718b9004e16b81ed0116353a000c0450a4601ac062809b0002019407a82d7002a006411d801310721efc0b888911062353c62e808b0d6233742de88348027011416b80150032010c062823d10061f2c62e8013002e1efc202882a81070114062804500d6005404e81d7008d01ae1c588aa808f006416b81e7101d000628f82250002011c33484b8808f010c04f831c8003147c02280b1018a088411382250b76019416b8015003200240008047008605ec18e80e303aa228c41688310f7e03f41c88b5902ce0e943e5815d00ae20e422487f3090a12dc05c86510835011e00482d7097220243dd82c703a209740ef88051002011c12a8cb48003147c02280b1018a08841138225042a0b5c00a81890972034416381d11fce05440ef854b000201ac2e785fd03aa228c1c8808d09ba08240f38131014d01ae041818900120b5c09c87d910ba01ac3e240838312002416b85e50a5204e43e1885b0fae01ae02385b08003006400082d709fe139c76a40658012156c1b380450012156c05d8171067213041b4404585ae0b4c781801580120114032806b03b20052035c077072601aa00ac0650106129400a8009008a012c0474083801201140258083011f0064169818f0439020e041865d011e02840ef82c7037d023e1698009008a012c788408380ca002402281d500d70f241b240658012011402581d901ce11ac23d84750106023c2848361202a033c078806503aa27fc021841d05ca015c14f83b903a2077c0504065808a002402581d901ce11d423d8083011e03c423583610a1240540678157003220b441787f3106e15b42b3880f106628bc1de87bf00d60192078c01905a609f45c182c7031e20a2047c009011e0d9a067c01905a63c5c7218e05023234e2047c009008a076402582d3031e00240ec80e708f6011423a838b0342107406786470106012c20e84410032002416b8211109220a4423884b10aa123c53384b70ca21fdc2a782c902e2058451d885108ce023c2de87d1074602e420d40e780120da4004804505a6012c0ec818f0422211c00c882910920b54286836507ae0e4c153865d00860c445b38855011e201442287f70ca212f41d1844b0a56058416d40458222040c00c800905a60b5427f80e7008a3bfc77b8e3d061e096437185bf02161414286836508d617ac77d80f11d75042e0048366808b044407383c101ce0444004836508f6031c16a8133038209a41b3800905aa1414286896f008a0be2073c1030012044414580c7021618cc16a80e7001a097a088c11105160fdc08183fb0c660b5410882a110a5044608182d50151042e28a83fb045601a417c40a18012028408585690ada216a085c00910be15ac43240e785f60c041d7812a81830d2417c40b5871a0302050c009104a08a440b409181ce0d9a047c2d3011d020e5d9839300ee142480a81688033006416981c91d86020c1298e4481070b4c16a8ef90972062474882d301423c4200cc0b50032072416b82d51e4e020c1f083fb1e7e3cdc16a8db505ae3c9c0818f411d9e080c25d408385aa315404882d71e4e042c00480c70a2a08ac14b8fcd097e01a427c80830529042e16a8f3705ae3c9c74e81031e823cfc1d48ece81230b5c16a8f270206002404882a905f20bec23a8515001a394c09986330542333c1378db481230b5474e82d71e4e040c1f083fb1b6a042c0068ccf05aa3cfc1038f3705420242085c2d505ae3c9c1fd8f3f00123a746da820707c20bf415085130b3a3cc43be86d709410416002801105f9040e00481d8816b006400482d705aa002c0828f270d6e3cfc05a889305fa3a741f080111b6a2c6410386d30d9a167405e82a0816b0b54005800905ae3c9c35b8f3f016a0d2c0d0836505aa002416b8f2703420ab4034829107c23b3c6da82030206156c79b84bb1e81040e16a800905ae040a082c0090016006416b82d50e42140c28482fd0602117c1a581039e4e06841b440c788ea0ab205ac3f30ac502461d580908033031c05a81c902e2148c190800901c60b5c3498c5d030603140c48cd90276006434386cf11a23a92071c6790a0621da05ac1c9016901b60d9806c818f0024025c04b07e6) (ReplayFast.packedGroup 6 0x3b740588ed6834705f46b9837b1b7d064e2ac8eee83233bbc77680f91c6900d67728e6b1ec6373c01a8ce2823b03d47ba81b500b206240c181c9152207140d44117823a06cc237811682cb104c08184831f7a122a091c41902ca048a0b8cee5187e3b840c6805882df07fc1f286a30a6a154c1e2416b89ba01646df41699e02368c78385f11d7905666058db10eba36ca0a5ce1504323d92043c2df05c102060438081065e0d920a4c1ef08b60f8a005c393001603141154045817a156c061804481e7006419e80f313fd00c6291816a8017002c01840f38a460cf40dc804881a327fc2398ba280630cf406888ad003200c204dc0190572026c142821e806314240184047802200141fd86b70202031c0b180f306b611ec0238244827b116c0494105814614541fd847d0b02031c079847b0842015a07fc34f0209006e00d8eaa81bf0ca40738f77061a29542ea401d8862089c11280ff003a037a07fc589086203fa09dc1c905b102ce20880b2820b02d4322408d87fa0ffc04680b508fe191200dc255035e04440e48f9902de1bfa006c00d06fe001c1d0801b020a085c7e6883d08be02d201ac2570069049628a84f3069a17cc0f740ef808a02f2071c1e5060e388a070c32707ca052201ac46f0069036e01b89ce817f0c9c1f285d481670cac17740ad83fe064203cc0cf09f901de1f28c7880df06cc0d6402f83fe02fa007c02f014610bc007806f07261a4c03b83190a1602b41ed406f805e10bc007839300f201bc03b402f805e10b4007851f0d2502c60da80cc812b193c08540838aae03ba025c25504a637aa017c04b005d01d601b80b2805f00bc291800f072618a434989ff0aa61414286840d083a109c0b484ad08ea13d41b28025050e12a40c2819b042a020c13b8f1b1c0e01d476140839ec23d5409e8f5e80eb3c2c0a58f18805f153c291800f07261a4c0178193084e0492037c31908f601ba007c00f0097088c025817103aa0e4403a402f87160cfc4ff40158ab20022007c00f1a5a003c74185231c6a00e406784fd1dc9003e0178005002a020c0078d00810700bc1b78015000a02f46af82190106358200ac02f06de001400a8eb5012a37cc007c0b10a12142c0078120812b02f40e58eb6801f11ec23a8005001d005629180da801f10bc00a846303420254007838b0421036e01780db01c202c46f4803904ae033c20081ff1ad1038600280bd01c2385a06dc02f01b6001405e836f1ece148c0ac8e7481b7072c0178005017a148c0a680bd0aa6036c1c48e770072038c0d1813a829b040c07e8f991f460872070c5230163001421780b11146189480a850d0722038411881a0819307fc12b80bf83f23e64081402f805e0b8c761402f817e00bc1ce8d00817f00bc05f839d1be502fe017852301920efc003814d017e09cc0ff803904ae033c20041538ab2061a059c559016505360518e0904ee3852017c02f1a7609dc6ab41438a4605f467840b383661d0410a8408805f00bc06481530a460534003801104ee08cc2c481430aa602cc6e742338a46056473a81cb84aa00ec09d41598072095c0678401027605620a6cda91c8a07fc01c82570299054e78e82771ec505162ac809e819303242ad8481017a00441b588a503b2051406581cb00e101ae387806b05c904e612c813881cb03940a9423188ce0052049c503012500b628f802c8457004427741b98022135a070c0e1037103ce1bc80f284530b0c72140ad88be02b2063c37d018d006e008801a80330de400c42258a42190207fc52101fd087e28d82470506245416285f8843b11140ff8dda84370f843314213871e22aa108c3410631082e0ff83e50c15081e30a828d0c3906de0db824083d70ca400182ef0e26103452984d480d3081c33a40458b1612042ad8005002207641b5804506fa0f5c03482fe8197131c18b8398819302f400881450b1607ac06580c8840b155c085404380861f4a101c5571cd507f601b8c7283db076c756406f868a01ba0f5c51f0b4507a67e0871b0822124a0f3c329059507962ab8eac83c70ca42e489eb081d05660ff8dd8808b0de425184810089004e2ab81588017002c00940c386fe0fac06141e19d9a01ec6c940dd840203720efcf3703b7155c00441d783fe1bda0e9c6d7078901662ab805880cf140c1bb800d00cd07460958f48839b07f420541cb89320112064c4810ab60324149836909c6010a065c50b0902072c2ad836b112a0c5c1c880ca83971074133410182020222021c64d05660a7434f401f808610fc00f41c3807a00220dfc145002202f20ddc5211ce906de06786e4830f09540c38082811f05fc04741998402064606784b0811f0794047418788a204e20adc15b1ae105fe08586d702063e6426f417d83fe023a0bdce2d089a37820b6c3ef1afd059e0ff812882c31b5c085412d9c6e04b46b6415f836a042c0aec6770ac90536067814c82b739441f78e2c82b319dc085405981fa3e8c32d4001800201620abc0011519034e00080d282a70004330410f8002043a0a8c0010f25052e00085aa827b00043844035800200d209dc001065904e60008f6c826300041cf407d800201f2095c0010d0904a60008f84824f0004453411f8002264a08cc001156504560008fce822700047c9411180023f52085c001079d040e0008fa681fb))) (q (q (ReplayFast.packedGroup 6 0xb428e8055026e015c0298dbf1906020c6de40579e02016c6d14035809200d402ac16b00a7016c7a440358a3a00b622a81a28017000c00580350a3a00b4767855b1d8605cc029813701e206940f383e5180d014e07e8f9100a6175c1f28c7d02123662029c0db196d00b601a851d0162002c001855b005a015c3a48053026e015402d810f1e5e0634629405384d2014c6da40579dee016c6d0402d806a147429080b1001600b402b405383fe0f940e98178805b00b409b80530aae0504634820b1ea9014e0738f7700a602fc6e98c6d04163d62029c05b0256014a016c02d0aae3d840a080e11ea900b601680db00c2339c02d8c8c80c301dc2684057806a1474290850b0162002c001855b0c2e039c7bb8057026e018405f8f1480c3040c7de80e70f02042c36b81b5015205e412581f300c205dc62640618822171202bc61702161b5c02b802d1add015e0ff805b02f206cc662405582c2056201ac0b10016000c01a805500ae05cc09b81ab1b2230dc01e86dd0daa3b0403d875d1d8a02bc75f405780aa05cc02a800b009a273c7614055806a02c4005805500f900d601a8e3480ab185c0b7814080a7039c7bb8c031ade02746be4035801602c4722816f1af1002e00380030ab63ebc02480b10016014c2c38b9f0a42009c03f82f505ee083c0e086ef03e20d9c2358133071200d402b80610aae0152030cee7197201a46cc40558a42013400b80730e82088411380f7014e359a01ac0350e9200f4129812b00c231a2029c00b009202c4029851d00aa14740b840559f5e012402a406182620c2c7ae405580aa1d240164055825600f47b08f55016631a2016c10b0cee094c381802c80a7002c0588003045a3ebc029805702e60154078405783c23b4202ac04d089d014e116855b006a1d2402982010a6a155c0758f6080a708b4029403582fe05f40958dd08017001c05880030ab6002c5cf8521004e0bd4377846b0406023c096400b809202c4001855b00161474101810b01e21b5c0ad81e903a900b608581750dce0434106400b9f5e08b40058d6d1c6e38b471c804d01d9002e1168203011d000e01a8003001600b402a843702d1015673e80fb1d15002e01a800b005b000c0d7802d1c5e3b7476b825902b900b6370809704aa02a472d80c91b7d009612a80a8800700b401a8063031e000c1c989ff08e6148c3498459081a1cec2a98005014a073c06b80d5086a2d44172870f0316015c0e4802501a20edc0ca80b700aa0d94097846b036201820aec03d022d00b601a80030017148c10983930d26002c4ff802d08b2190a08bc1b502ba0812009c03d03b5000e058803500c6004c2ac8003031e045c0a6ce2b007a057c760411780c6045c2ac81c31c85045e2ac80a9836a081433b81a9039205d2001c013000602c401a80a900223f341f08559022e1e54719411780223f341f081b51c6a2f1c80c80cc815300d40018013016200447e683e10e0e09542ac80bb015200442448fcd08be0f847368d7707fe07fc05a8aa308d620f2054c12b04aa156405d801109123f3422f83e10be21c9c6bd846b07fe02d441e4013816200d403180131d8e018c6d68f1700b71aac10240139dde00d400180c30a1202c4117814c8007000c058805b002e02a408b8c931972004c06641178ab2064471981171b310646290811c815315640c8405b800602c40dc804b84aa15640364003806a018c78e80b1006a08bc02d8521000604747744003845e084429080370366075c3a08215156e02a4001804a83af06cc01b85210b4d016e1178011000a075c71d8ed3002e3bcc65f8ee9009a10441028d9f04d61a4402d41d783ae08466478ca10cb233a20ebc22f0366075c0f7c2050dae0fbc6ed41d79baa075c73841e582fa321a0dccc89197617c467140038826000a0dbc03d036d034e12a806e800700dc06980030aa60fa20d7c0e31d2d06962ea85d716c105d607e817501b106460c88ece8163038c74e4035806a02c204bc1e51cc101b601b81b8806b00d40d7806d1b36148c349840d012e06946bc40979afe0dec6ea406d8a461a4c206839313fe0c8404b800703de3b0c1c989ff000e1cec2a985231f5e0bac1b2811d08d638cc774806d197107be20689ff0642025c0ff81ef031e22a472181a51e2d07be20689ff0a460bac1b2846b09b20f1a0d8c3c703622c4439741af806a3a0c75b85230d26103471181a597aa0ac439782151eea06945a841ad8a4205f202dc3e114023e0a01ac05b006a06b437081ae83cb37147a686591db906be0718521035d06b601a822f01c614840d6810b024e03d47ba80fd1f4607940818f991f2203e40da8059023a062409b8183030a072410a81a90ee6063c1318777183907960b6803d0396273c78b416d9ce205b471d41ad8a423ebc08e81c301f335dc0be8e32806b00d402dce9d1e4e1b7c7a08db51ca611bc02d872707ca3be202dc6df1f5e016c13280f51eea02a40d64035806a02c637081c31cb900d601a80e3045e03d47ba80f91cea3d9c0588f6081f3079426883e51e3a03e472241e59bb603e46bc41d59cce38e461481f51af902fe0ea8c4718c202fc60841d5882202743c88f08839700f429f406f806e01ba01ac22f021600d40938e74806b038c7d7822f01e200d408e850903d106e60d98094835f03d47ba81a31c5e) (ReplayFast.packedGroup 6 0x3c00e801f0ab2003400e801f004600a435382550ab202a467c4029818a33c42f88d388047012c2ac802518e9007e00e80051ac10076002803b0a46054c0f78f62800b00146968005002300ec067817301e1001600280111a32351402d8cf2803314740cc4011800a004200bc1b30daa1b9437888d1034e07ec0c4813a802300ec0ef4005802200140078d4e801b05f467a40058022347c00880050966050c3538cfa800b148c07980c5000a08b400682151aba0c1463b4011802200ec0f640118076033c29180ad09fa373a006c52300d62d42003c0110109001600c8523001e156c02785130676224430d809b0b0e0522000c003000a007c071801d000a14840018589000e06f4000800d004632e400b803d1c65005e00183bf0002028c00285210b1206f42e886b90aa6100c7198ec1027207240c180990312005a011c52100f200f471a400d8046003465c40238aa606d400681c5009a025200ec0050006001c2908589037a154c071801d0aa6071c036401d81c600fc0c840179b3230f419480e4800f00a401e80010326038c0018005003a14842c48403000e04540678fa30dca008c09c80cd0392005c0da80991d8207ac61e402383963ba2003c007007a000c002801d000214847d780490046070400b805108ea02540998259038a38046cf8a5b188500a6000819301c6001429080030b1200a40238e2a805300047d78e33009a076a011c58904c20f7c1ee802b026a0e341b2401f8a4206fa000c001000a14840df80028003000c00280e3000214842c4803103790006000801f026e038c002822f0a42009403a81e4803b00741ce4001800a038c00f81370a42008c09b8001006e016c6474023819e1b54372853f0001007e0718005000608bc00f8023004a16240d68da701be3042011c255045e038c00285211f5e01d405481e4803f08bc07180050006007c01180291e2d008e0da80030a42008c014c5210b12037c0be8c16804700d46d6401f845e038c7d78001036a00240db8037194100066ea800119d1002e1298116800b00142c68003001e002c2c5855b090202f40ec836b112a028c00f400b8006003c117800b005200b407880231d9a03a47194029801e014c058400b800608bc007800b005a03d40148f751d9a071c0378cb9026e3ebc61e8d9901223b02014c003001e002c016822f0047042c36b80f51eea06d48098d6d036a03346cf400b8006003c058822f00aa08bc0e380ba800b0014001800f0046028c005858b0ab612040ec836b112a007e1ca801f09d6010a005c0030046028c007800b045e01040e18e368047000c05e822f001e002c0118ef11dce03d40da8f75019a38da011c003017a08bc01181c31cd9008e00180bd00b600946ee400b81c63a7a002c00500061614007855b090202f40df81d90c8a22540518395003e13ac1fa8071040e116c318840b04120ad4326825b16e10016005800500521474001822f0046014c051800f01ea039c0788f751eee015c007803d00c203340da844f1d9901862278ed280a7028c020c22f02161b9c0208255004a07e40ff8dce8083042c36b816d04a604ac0a580d880471424090847500460f841fa80b50235008e281858500460f6a014c04100160014001822f00a600a4051800f0216039c7bb812700af38c40bd8e3880a7000c2c2822f008e00a611780288083000c2c285110a1e154c005804100a63bb407a810b01ce3dd436b8f770f02015c0938e3280af003c1df80590a7e062401e81851c5a145c10a812280a7000c005800500821614288850f0aa61614023c00f021605540238ecd1972037c09b8c3c808f042c36b80f51eea003c08e853f026e00f460e80df1c5901062c285110a1e00c62a9802980fa03e40be807d004a35fa002c0050015008e09e80aa800b000c002851d00463b0c788812b1c89008e28485030b0a0fec0338105018e024c02380ab0bea1182002c003045e008c0028029031e0532002c58507f614542878031000a1adc1af8041011100c628a83fb0b0a11f42c0835f03360be431a828108b20af42fd84168047000c0118ec3005308bc0be8da7004a36b2011c5850a22143c1fd81251f9a00a406380b500460d94040808909960942011c35f01820682005c003001e02c2001c0030062002c76c800b035e07440298d788017008c76780230016018c76180030022156c5cf8173000a028477640238016008c05880630e92018477b81b500ad018600580230006156c05880c304d21d2402bc0f51eea0904728805b1ae1008e00180b100c6008c30b855b00c6059408586e700ae08a412981f903fe369a02bc12b00b635e2011c0110ab62e7c061802300ae155c7b08f5f19c608040d981790daa373c7e088f080af015c07a8f7500c2094c120806f0176053a030c0f11f8239bc6bb88f11ebd015e0da812b040a016c36b87a31af5008e2ad80c300222e7c00280af0b0608b4083808d02c60c041be80230aae3d847aa8411011631a403280fe804702bc008855b173e058c2db8621000a0c041b68321045a03d4078810b1eea1c6c373805700c2062403481810392008c2a18e6e804710ec011846b07121912034c215047e07340fb4061821e055c6434057836a047a02ac1b501b900b60718e7a8017002c0168ed8806b07fc0be805f025100b600581af006a)) (q (ReplayFast.packedGroup 5 0x476780051f4602c41f78db4800b03f40048557045e000c0038f55000a04fc30b4005808a0012004c749001e000a003c51d037d000600080048007000c002c00501c6004400480071a62341401e8259022e34aa004c00700220032003c0111a5a001400380110012004c2c584810ab612cc00581d906d622541b680cb04360f5a005c55b0b1606f405e4009803600440048d05007a273c2ab8d2a8013006c008800b0012353c0318137051e042c33b81ab18e6006468940098022005400880050016006c259800700c604dc00480af021619dc00b8d510bda342a00bc4b306e60a22004c0110966006c00280170a3a002200bc4b3002e09c42eb401b800e004469180139a0e04ac69c4011802600140ce8ee4800f00440038d2c8023001c00840179aa2342c1f88d52801305fc03e8d10800f004c0058009026e001c284855302fa33ea00acd0902563532004c013001200f40fe4009801204ac6ab400984060022009c0050076113c378800902821e94101400d80423582005c00b1c6a002c0098ee48017002c0068bfd002a344400b8d131a1a15640124017815e342c0c680591a190056100801700be03740da8d0c801b002c01e80cf096603c2005c0050016003400d803b060604643898015003a1c2c73b401d815e01740434015807604547d1801d002a05b200ec55b090202bc0808e411ade07d460f401b801a00ec7398017840204c4094819f0011003600580050d82003400b80390b920db40ec86e50bda006c7b140178d82007437285ed00363c4401180ef1ec5002e0058e5d000a005c0058c250076046438e80cf1c8a02740dd84fd1cd500662ac80d28017001400b801900721b04378800b04a603c40fc855303fe078c6d3401b8ab203c200cc00d0009005e002801b002e006400f81ff1af1007e01d81111f3205440fc82551cca02bc73b40198036005c05c803b02a239cc00c8e64802f007436086f1002e094c0fc81ff1b81005e28a86c10de200e4005825301e207e42a981ff002e009c6e98411032e321a00ec6c10de200e4005825303ba07e200dcc25001b1b0437887a51825001600680b1001a3a0c007800d003a001409b80c501f63a42002c01f003a003c0068005018a1ebc68f8e911d4a363461983e50076044c0a38f750035007e00680051d6d007600680050a46347c6578eb700661ebc0c3400d801a00740028ed30ab2027c692401d801a001400e8d4b04aa15640178cf2803b0014006801d001a001400f85f11e6d008e28a83fb1f9900766dd8559003a36ca00fcf3d1b7600ec0da8166803b00ec12a815e801b00346968145001a0014777400d8a46) (ReplayFast.packedGroup 0 0x6003c0008f37001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26857 : (runProg 6 (evenMask 217) (s26857,get4 s26857 0) p26857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h69 h74 h77 h82 h83 h85 h89 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s26857 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4255,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1316,Z5505,Z1316,Z1316⟩,⟨Z2183,(R (R Z6744 u55 55) u119 119),Z2183,Z2183⟩,⟨Z3107,(R Z7352 u89 89),Z3107,Z3107⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4774,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1558 96),(R Z5974 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u101 Z2338 101),(R Z6908 u74 74),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3339,(R (R (R Z7517 u82 82) u89 89) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z620,Z5062,Z620,Z620⟩,⟨(R Z1763 u97 97),(R Z6193 u74 74),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z7064 u55 55) u119 119),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3617,(R Z7749 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),Z5217,(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨(R u101 Z1959 101),(R Z6506 u89 89),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u113 Z2921 113),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3852⟩⟩,⟨⟨⟨Z184,Z4355,Z184,Z184⟩,⟨(R u83 Z1395 83),Z5636,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2219,(R Z6784 u77 77),Z2219,Z2219⟩,⟨Z3158,(R (R (R Z7406 u77 77) u82 82) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z405,Z4862,Z405,Z405⟩,⟨(R u96 Z1604 96),Z6038,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),(R Z6945 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3412,(R Z7546 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z678,Z5089,Z678,Z678⟩,⟨Z1818,(R Z6232 u74 74),Z1818,Z1818⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z7092 u82 82),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3656,Z7767,Z3656,Z3656⟩⟩,⟨⟨(R u21 Z1052 21),Z5265,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u48 Z2041 48),(R (R Z6554 u55 55) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2984,(R Z7248 u74 74),Z2984,Z2984⟩,Z3873⟩⟩,⟨⟨⟨Z256,Z4487,Z256,Z256⟩,⟨(R u96 Z1450 96),Z5738,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2242,(R Z6836 u89 89),Z2242,Z2242⟩,⟨Z3234,(R Z7447 u77 77),Z3234,Z3234⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4927,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1650 96),Z6092,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),Z6994,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,(R (R Z7692 u89 89) u118 118),Z3451,Z3451⟩⟩,⟨⟨Z738,Z5126,Z738,Z738⟩,⟨Z1851,(R Z6310 u77 77),Z1851,Z1851⟩,⟨Z2672,Z7136,Z2672,Z2672⟩,⟨Z3756,(R (R Z7793 u55 55) u119 119),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5345,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R Z2105 u9 9),Z6598,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7274 u55 55) u74 74) u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4011⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4703,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5865,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2280 112),(R Z6869 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3317,(R Z7473 u77 77),Z3317,Z3317⟩⟩,⟨⟨(R Z563 u67 67),Z4988,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z1735 u2 2) u50 50),(R (R Z6153 u55 55) u119 119),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2472 112),Z7024,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3521,(R (R (R Z7719 u55 55) u89 89) u119 119),Z3521,Z3521⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5173,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u101 Z1911 101),(R (R Z6360 u82 82) u89 89),(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2742,(R (R Z7169 u55 55) u119 119),Z2742,Z2742⟩,⟨Z3799,(R (R (R Z7844 u55 55) u118 118) u119 119),Z3799,Z3799⟩⟩,⟨⟨(R u96 Z1232 96),Z5467,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,(R Z6680 u118 118),Z2136,Z2136⟩,⟨Z3050,(R (R Z7296 u77 77) u89 89),Z3050,Z3050⟩,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4279,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5514,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2187 u74 74),(R Z6754 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3121,Z7361,Z3121,Z3121⟩⟩,⟨⟨Z353,Z4789,Z353,Z353⟩,⟨(R u32 Z1573 32),Z6002,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3359,(R Z7522 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z627,Z5066,Z627,Z627⟩,⟨(R Z1787 u3 3),(R Z6206 u74 74),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u113 Z2511 113),(R Z7075 u77 77),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3632,(R Z7754 u118 118),Z3632,Z3632⟩⟩,⟨⟨Z989,Z5240,Z989,Z989⟩,⟨Z1977,(R (R (R Z6518 u55 55) u89 89) u119 119),Z1977,Z1977⟩,⟨(R u113 Z2933 113),(R (R Z7209 u74 74) u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3858⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4379,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1409 u89 89),Z5671,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2227,(R Z6791 u77 77),Z2227,Z2227⟩,⟨Z3181,(R (R Z7410 u77 77) u82 82),Z3181,Z3181⟩⟩,⟨⟨Z472,Z4867,Z472,Z472⟩,⟨(R u32 Z1627 32),(R Z6048 u82 82),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2388 112),(R Z6952 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3424,(R (R Z7552 u82 82) u118 118),Z3424,Z3424⟩⟩,⟨⟨Z694,Z5097,Z694,Z694⟩,⟨Z1822,(R Z6250 u89 89),Z1822,Z1822⟩,⟨Z2646,(R Z7122 u89 89),Z2646,Z2646⟩,⟨Z3675,Z7779,Z3675,Z3675⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5272,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u48 Z2048 48),Z6566,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2990,(R (R (R Z7253 u55 55) u74 74) u119 119),Z2990,Z2990⟩,Z3877⟩⟩,⟨⟨⟨Z267,Z4527,Z267,Z267⟩,⟨(R u96 Z1458 96),Z5746,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R (R Z6844 u55 55) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3260,(R Z7451 u77 77),Z3260,Z3260⟩⟩,⟨⟨Z541,Z4942,Z541,Z541⟩,⟨(R u96 Z1654 96),(R Z6104 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),Z6998,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3460,(R Z7698 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z743,Z5137,Z743,Z743⟩,⟨Z1856,(R Z6326 u77 77),Z1856,Z1856⟩,⟨Z2676,Z7142,Z2676,Z2676⟩,⟨Z3761,(R (R (R Z7823 u55 55) u118 118) u119 119),Z3761,Z3761⟩⟩,⟨⟨Z1148,Z5414,Z1148,Z1148⟩,⟨Z2110,(R (R Z6638 u55 55) u119 119),Z2110,Z2110⟩,⟨Z3032,(R (R (R Z7279 u55 55) u74 74) u119 119),Z3032,Z3032⟩,Z4063⟩⟩,⟨⟨⟨Z308,Z4741,Z308,Z308⟩,⟨(R u32 Z1521 32),Z5872,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z6874 u55 55) u118 118) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3321,(R Z7478 u77 77),Z3321,Z3321⟩⟩,⟨⟨Z569,Z5002,Z569,Z569⟩,⟨Z1750,Z6158,Z1750,Z1750⟩,⟨(R u112 Z2476 112),(R Z7030 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3553,(R (R Z7726 u89 89) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5184,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),(R Z6374 u82 82),(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,⟨Z2749,(R (R (R Z7184 u55 55) u74 74) u119 119),Z2749,Z2749⟩,Z3823⟩,⟨⟨(R u96 Z1241 96),Z5475,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2155,(R (R Z6690 u55 55) u119 119),Z2155,Z2155⟩,⟨Z3075,(R (R (R Z7303 u55 55) u77 77) u119 119),Z3075,Z3075⟩,Z4171⟩⟩⟩,⟨⟨⟨⟨Z141,Z4319,Z141,Z141⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5597,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2203,(R (R Z6759 u74 74) u118 118),Z2203,Z2203⟩,⟨Z3133,(R (R Z7379 u55 55) u119 119),Z3133,Z3133⟩⟩,⟨⟨Z359,Z4817,Z359,Z359⟩,⟨(R u32 Z1579 32),(R Z6012 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R (R Z6932 u77 77) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3380,(R (R (R Z7527 u55 55) u82 82) u119 119),Z3380,Z3380⟩⟩,⟨⟨Z634,Z5070,Z634,Z634⟩,⟨Z1796,(R (R Z6216 u74 74) u118 118),Z1796,Z1796⟩,⟨(R u113 Z2550 113),(R Z7079 u77 77),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3639,(R (R (R Z7759 u55 55) u118 118) u119 119),Z3639,Z3639⟩⟩,⟨⟨(R Z1014 u19 19),Z5253,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R u101 Z2014 101),(R Z6528 u89 89),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2959,(R (R Z7238 u74 74) u89 89),Z2959,Z2959⟩,Z3862⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4399,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1426 32),Z5697,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,(R Z6800 u82 82),Z2231,Z2231⟩,⟨Z3191,(R (R Z7438 u77 77) u89 89),Z3191,Z3191⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4904,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1642 32),Z6074,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R Z6956 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,(R (R Z7560 u82 82) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5106,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨Z1840,(R Z6276 u118 118),Z1840,Z1840⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7127 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3703,(R (R Z7783 u55 55) u119 119),Z3703,Z3703⟩⟩,⟨⟨Z1095,Z5298,Z1095,Z1095⟩,⟨(R u112 Z2064 112),Z6578,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2994,(R Z7259 u74 74),Z2994,Z2994⟩,Z3881⟩⟩,⟨⟨⟨Z287,Z4543,Z287,Z287⟩,⟨(R u21 Z1480 21),Z5788,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2259 48),Z6849,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7456 u77 77) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z548,Z4969,Z548,Z548⟩,⟨(R u96 Z1658 96),(R Z6126 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),Z7006,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3491,(R Z7702 u89 89),Z3491,Z3491⟩⟩,⟨⟨Z748,Z5144,Z748,Z748⟩,⟨Z1860,(R (R (R Z6336 u55 55) u77 77) u119 119),Z1860,Z1860⟩,⟨Z2680,(R Z7158 u118 118),Z2680,Z2680⟩,⟨Z3765,(R (R Z7828 u55 55) u119 119),Z3765,Z3765⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5436,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2121,Z6648,Z2121,Z2121⟩,⟨Z3037,(R (R Z7284 u74 74) u118 118),Z3037,Z3037⟩,Z4079⟩⟩,⟨⟨⟨Z320,Z4754,Z320,Z320⟩,⟨(R u32 Z1532 32),Z5951,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2316 u37 37),(R (R Z6880 u55 55) u119 119),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3325,(R (R Z7482 u77 77) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z590,Z5016,Z590,Z590⟩,⟨Z1755,(R Z6170 u74 74),Z1755,Z1755⟩,⟨(R u112 Z2480 112),(R Z7043 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3560,(R Z7731 u89 89),Z3560,Z3560⟩⟩,⟨⟨Z894,Z5192,Z894,Z894⟩,⟨Z1941,(R (R (R Z6388 u55 55) u82 82) u119 119),Z1941,Z1941⟩,⟨(R Z2759 u50 50),(R (R Z7193 u74 74) u77 77),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3830⟩,⟨⟨(R u96 Z1247 96),Z5491,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2162,(R (R Z6699 u55 55) u119 119),Z2162,Z2162⟩,⟨Z3081,(R (R Z7315 u82 82) u118 118),Z3081,Z3081⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4339,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1376,Z5612,Z1376,Z1376⟩,⟨Z2209,Z6773,Z2209,Z2209⟩,⟨Z3154,(R (R (R Z7400 u77 77) u82 82) u89 89),Z3154,Z3154⟩⟩,⟨⟨Z380,Z4852,Z380,Z380⟩,⟨(R u96 Z1600 96),Z6026,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R Z6940 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3394,(R Z7533 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R Z644 u9 9),Z5075,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6224 u74 74),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2603 113),(R Z7086 u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3647,(R (R Z7763 u55 55) u119 119),Z3647,Z3647⟩⟩,⟨⟨(R Z1041 u82 82),Z5261,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z2028 u119 119),Z6542,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7243 u74 74) u89 89) u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4419,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1440 96),Z5712,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,(R Z6832 u89 89),Z2236,Z2236⟩,⟨(R Z3208 u118 118),(R (R Z7442 u77 77) u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z519,Z4911,Z519,Z519⟩,⟨(R u96 Z1646 96),(R Z6082 u118 118),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),(R (R Z6987 u89 89) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,(R Z7564 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R Z723 u74 74),Z5117,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1846,(R (R Z6294 u77 77) u82 82),Z1846,Z1846⟩,⟨Z2668,(R Z7132 u118 118),Z2668,Z2668⟩,⟨Z3710,(R Z7788 u118 118),Z3710,Z3710⟩⟩,⟨⟨Z1113,Z5306,Z1113,Z1113⟩,⟨(R u112 Z2073 112),(R (R Z6586 u55 55) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2998,(R Z7263 u74 74),Z2998,Z2998⟩,Z3983⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4579,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u21 Z1486 21),Z5849,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2273 112),Z6854,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7468 u77 77),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z557,Z4982,Z557,Z557⟩,⟨Z1712,Z6142,Z1712,Z1712⟩,⟨(R u48 Z2465 48),(R (R Z7018 u55 55) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3510,(R (R (R Z7714 u55 55) u89 89) u119 119),Z3510,Z3510⟩⟩,⟨⟨(R Z773 u77 77),Z5150,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1870,(R Z6344 u77 77),Z1870,Z1870⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z7164 u118 118),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3773,(R Z7835 u118 118),Z3773,Z3773⟩⟩,⟨⟨(R u32 Z1218 32),Z5454,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2131 u97 97),Z6664,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3046,(R (R (R Z7288 u55 55) u74 74) u119 119),Z3046,Z3046⟩,Z4111⟩⟩,⟨⟨⟨Z334,Z4760,Z334,Z334⟩,⟨(R u96 Z1547 96),(R Z5962 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u101 Z2329 101),(R (R Z6902 u74 74) u77 77),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3331,(R (R Z7512 u82 82) u89 89),Z3331,Z3331⟩⟩,⟨⟨(R Z613 u74 74),Z5056,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R Z1759 u97 97),(R (R Z6178 u74 74) u82 82),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2484 112),(R (R Z7048 u74 74) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3613,(R (R Z7737 u55 55) u119 119),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5211,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u101 Z1951 101),(R Z6398 u82 82),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2866,(R (R (R (R Z7198 u55 55) u74 74) u77 77) u119 119),Z2866,Z2866⟩,Z3847⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5497,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2168,(R Z6720 u89 89),Z2168,Z2168⟩,⟨Z3101,(R Z7344 u89 89),Z3101,Z3101⟩,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4259,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1317,Z5506,Z1317,Z1317⟩,⟨(R Z2184 u74 74),(R (R Z6749 u74 74) u77 77),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3108,Z7353,Z3108,Z3108⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4775,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1559 96),(R Z5986 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2344 u77 77),(R Z6910 u74 74),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3341,(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z621,Z5063,Z621,Z621⟩,⟨Z1765,(R Z6194 u74 74),Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R (R Z7068 u77 77) u82 82),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3618,(R (R Z7750 u55 55) u119 119),Z3618,Z3618⟩⟩,⟨⟨(R u83 (R (R Z985 u67 67) u81 81) 83),Z5225,(R u83 (R (R Z985 u67 67) u81 81) 83),(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨Z1963,(R Z6512 u89 89),Z1963,Z1963⟩,⟨(R u113 Z2924 113),(R (R Z7205 u74 74) u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3853⟩⟩,⟨⟨⟨Z185,Z4359,Z185,Z185⟩,⟨(R u83 Z1403 83),Z5649,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2223,(R Z6787 u77 77),Z2223,Z2223⟩,⟨Z3163,(R (R (R (R Z7407 u55 55) u77 77) u82 82) u119 119),Z3163,Z3163⟩⟩,⟨⟨(R u65 Z447 65),Z4863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1605 96),Z6040,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),(R (R Z6948 u82 82) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3417,(R (R Z7547 u82 82) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z680,Z5091,Z680,Z680⟩,⟨Z1819,(R Z6234 u77 77),Z1819,Z1819⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z7118 u89 89),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3658,Z7776,Z3658,Z3658⟩⟩,⟨⟨(R u21 Z1057 21),Z5266,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u48 Z2044 48),(R (R Z6556 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2985,(R Z7250 u74 74),Z2985,Z2985⟩,Z3874⟩⟩,⟨⟨⟨Z261,Z4511,Z261,Z261⟩,⟨(R u96 Z1452 96),Z5743,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),(R Z6838 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3235 u55 55),(R (R Z7448 u77 77) u118 118),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4931,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1651 96),Z6094,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),Z6995,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,(R (R (R Z7693 u55 55) u89 89) u119 119),Z3452,Z3452⟩⟩,⟨⟨Z739,Z5127,Z739,Z739⟩,⟨Z1852,(R Z6314 u77 77),Z1852,Z1852⟩,⟨Z2673,Z7138,Z2673,Z2673⟩,⟨Z3758,Z7796,Z3758,Z3758⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5362,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6630,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7275 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4035⟩⟩,⟨⟨⟨Z299,Z4711,Z299,Z299⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5868,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z6870 u55 55) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3318,(R (R Z7474 u77 77) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z565,Z4989,Z565,Z565⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z6154 u55 55) u119 119),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2473 112),(R (R (R Z7027 u55 55) u118 118) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3522,(R Z7720 u89 89),Z3522,Z3522⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5181,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u101 (R Z1918 u97 97) 101),(R Z6362 u82 82),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2743,Z7171,Z2743,Z2743⟩,⟨Z3810,(R (R (R Z7845 u55 55) u118 118) u119 119),Z3810,Z3810⟩⟩,⟨⟨(R u96 Z1235 96),Z5469,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2144,(R Z6682 u118 118),Z2144,Z2144⟩,⟨Z3051,(R Z7297 u77 77),Z3051,Z3051⟩,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4299,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5537,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2188 u74 74),(R Z6755 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3127 u57 57),(R Z7365 u118 118),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z354,Z4799,Z354,Z354⟩,⟨(R u32 Z1575 32),Z6006,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),(R Z6914 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3372,(R Z7524 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z628,Z5067,Z628,Z628⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6210 u74 74),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2512 113),(R Z7076 u77 77),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3633,(R (R Z7755 u55 55) u119 119),Z3633,Z3633⟩⟩,⟨⟨Z1001,Z5241,Z1001,Z1001⟩,⟨(R u101 Z2004 101),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R u113 Z2936 113),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3859⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4383,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1419 32),Z5679,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,(R (R Z6795 u82 82) u89 89),Z2228,Z2228⟩,⟨Z3182,(R (R Z7434 u77 77) u89 89),Z3182,Z3182⟩⟩,⟨⟨Z475,Z4868,Z475,Z475⟩,⟨(R u32 Z1628 32),(R Z6058 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),(R Z6953 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3427,(R (R (R Z7553 u55 55) u82 82) u119 119),Z3427,Z3427⟩⟩,⟨⟨Z695,Z5100,Z695,Z695⟩,⟨Z1828,Z6254,Z1828,Z1828⟩,⟨Z2647,(R (R Z7123 u89 89) u118 118),Z2647,Z2647⟩,⟨Z3697,Z7780,Z3697,Z3697⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5277,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u48 Z2050 48),Z6573,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,(R Z7254 u74 74),Z2991,Z2991⟩,Z3878⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4531,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1466,Z5749,Z1466,Z1466⟩,⟨(R u48 Z2253 48),Z6845,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3261 u119 119),(R Z7452 u77 77),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z542,Z4953,Z542,Z542⟩,⟨(R u96 Z1655 96),(R Z6110 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z7002,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3462,(R Z7699 u89 89),Z3462,Z3462⟩⟩,⟨⟨Z745,Z5141,Z745,Z745⟩,⟨Z1857,(R Z6328 u77 77),Z1857,Z1857⟩,⟨Z2677,Z7144,Z2677,Z2677⟩,⟨Z3762,(R Z7824 u118 118),Z3762,Z3762⟩⟩,⟨⟨(R u21 Z1151 21),Z5417,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2113,(R (R Z6640 u55 55) u119 119),Z2113,Z2113⟩,⟨Z3033,(R Z7280 u74 74),Z3033,Z3033⟩,Z4067⟩⟩,⟨⟨⟨Z309,Z4745,Z309,Z309⟩,⟨(R u32 Z1522 32),(R Z5887 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z6875 u118 118),Z2295,Z2295⟩,⟨Z3322,(R (R (R (R Z7479 u55 55) u77 77) u118 118) u119 119),Z3322,Z3322⟩⟩,⟨⟨Z573,Z5007,Z573,Z573⟩,⟨Z1751,Z6160,Z1751,Z1751⟩,⟨(R u112 Z2477 112),(R (R Z7038 u74 74) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3555,(R (R (R Z7727 u55 55) u89 89) u119 119),Z3555,Z3555⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5185,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),(R Z6380 u82 82),(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,⟨Z2750,(R (R (R Z7188 u74 74) u77 77) u82 82),Z2750,Z2750⟩,Z3827⟩,⟨⟨(R u96 Z1242 96),Z5477,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2156,(R (R Z6692 u55 55) u119 119),Z2156,Z2156⟩,⟨Z3077,(R Z7306 u77 77),Z3077,Z3077⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨Z158,Z4327,Z158,Z158⟩,⟨(R (R Z1359 u74 74) u82 82),Z5601,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2204,(R (R (R Z6760 u55 55) u74 74) u119 119),Z2204,Z2204⟩,⟨Z3141,(R (R (R Z7388 u55 55) u118 118) u119 119),Z3141,Z3141⟩⟩,⟨⟨Z377,Z4828,Z377,Z377⟩,⟨(R u32 Z1580 32),(R (R Z6014 u55 55) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R (R Z6935 u77 77) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3384,(R Z7528 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R Z639 u9 9),Z5071,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1797,(R (R (R Z6218 u55 55) u74 74) u119 119),Z1797,Z1797⟩,⟨(R u113 Z2551 113),(R Z7081 u77 77),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3641,(R Z7760 u118 118),Z3641,Z3641⟩⟩,⟨⟨Z1015,Z5257,Z1015,Z1015⟩,⟨(R u101 Z2016 101),(R Z6530 u89 89),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2962,(R (R Z7239 u74 74) u89 89),Z2962,Z2962⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4407,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1430 32),Z5704,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2232,(R (R (R Z6802 u55 55) u82 82) u119 119),Z2232,Z2232⟩,⟨(R Z3205 u118 118),(R (R (R Z7439 u77 77) u89 89) u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4906,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1643 96),Z6076,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),(R Z6982 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3434,(R (R (R Z7561 u55 55) u82 82) u119 119),Z3434,Z3434⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5107,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨Z1843,(R (R Z6278 u55 55) u119 119),Z1843,Z1843⟩,⟨Z2662,Z7128,Z2662,Z2662⟩,⟨Z3704,Z7784,Z3704,Z3704⟩⟩,⟨⟨(R u21 Z1101 21),Z5303,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2065 112),Z6580,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2995,(R (R Z7260 u74 74) u118 118),Z2995,Z2995⟩,Z3882⟩⟩,⟨⟨⟨Z288,Z4547,Z288,Z288⟩,⟨(R u21 Z1483 21),Z5813,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2260 48),(R Z6851 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7457 u55 55) u77 77) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z550,Z4979,Z550,Z550⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6130,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2458 48),Z7008,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3493,(R Z7704 u89 89),Z3493,Z3493⟩⟩,⟨⟨Z749,Z5145,Z749,Z749⟩,⟨Z1865,(R Z6338 u77 77),Z1865,Z1865⟩,⟨Z2681,Z7160,Z2681,Z2681⟩,⟨Z3767,(R (R Z7829 u55 55) u119 119),Z3767,Z3767⟩⟩,⟨⟨(R u32 Z1212 32),Z5440,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2122,(R Z6654 u118 118),Z2122,Z2122⟩,⟨Z3042,(R (R Z7285 u74 74) u118 118),Z3042,Z3042⟩,Z4083⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4755,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1533 32),Z5954,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2319 u37 37),(R Z6886 u77 77),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3326,(R (R (R Z7483 u55 55) u77 77) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z591,Z5019,Z591,Z591⟩,⟨Z1756,(R Z6172 u74 74),Z1756,Z1756⟩,⟨(R u112 Z2481 112),(R Z7044 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3561,(R Z7732 u89 89),Z3561,Z3561⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5195,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1943,(R Z6390 u82 82),Z1943,Z1943⟩,⟨Z2840,(R (R Z7195 u74 74) u77 77),Z2840,Z2840⟩,Z3831⟩,⟨⟨Z1255,Z5492,Z1255,Z1255⟩,⟨Z2164,(R (R Z6700 u55 55) u119 119),Z2164,Z2164⟩,⟨Z3092,(R (R (R Z7316 u55 55) u82 82) u119 119),Z3092,Z3092⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4343,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1383,Z5618,Z1383,Z1383⟩,⟨Z2212,(R (R Z6779 u77 77) u82 82),Z2212,Z2212⟩,⟨Z3155,(R (R Z7401 u77 77) u82 82),Z3155,Z3155⟩⟩,⟨⟨Z401,Z4854,Z401,Z401⟩,⟨(R u96 Z1601 96),Z6030,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),(R (R Z6941 u77 77) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3395,(R (R Z7534 u82 82) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z671,Z5077,Z671,Z671⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6226 u74 74),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2604 113),(R Z7088 u82 82),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3649,(R (R Z7764 u55 55) u119 119),Z3649,Z3649⟩⟩,⟨⟨(R u21 Z1044 21),Z5262,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2035 48),Z6546,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R (R Z7244 u55 55) u74 74) u89 89) u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3869⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4427,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1444 96),Z5720,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2237,(R Z6833 u89 89),Z2237,Z2237⟩,⟨(R Z3210 u118 118),(R (R Z7443 u77 77) u89 89),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z522,Z4916,Z522,Z522⟩,⟨(R u96 Z1647 96),(R Z6084 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z6988 u55 55) u89 89) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3445,(R Z7688 u89 89),Z3445,Z3445⟩⟩,⟨⟨Z735,Z5120,Z735,Z735⟩,⟨Z1847,(R (R Z6296 u77 77) u82 82),Z1847,Z1847⟩,⟨Z2669,(R (R Z7133 u55 55) u119 119),Z2669,Z2669⟩,⟨Z3715,(R Z7789 u118 118),Z3715,Z3715⟩⟩,⟨⟨Z1114,Z5309,Z1114,Z1114⟩,⟨(R u112 Z2074 112),(R (R Z6588 u55 55) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,(R Z7264 u74 74),Z2999,Z2999⟩,Z3987⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4607,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5852,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z6863,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7469 u77 77) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z559 u67 67),Z4984,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1723,Z6146,Z1723,Z1723⟩,⟨(R u48 Z2466 48),Z7019,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3514,(R Z7715 u89 89),Z3514,Z3514⟩⟩,⟨⟨(R Z774 u77 77),Z5152,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u101 Z1899 101),(R Z6346 u77 77),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R Z7166 u118 118),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3774,(R Z7836 u118 118),Z3774,Z3774⟩⟩,⟨⟨(R u32 Z1219 32),Z5455,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2133 u97 97),Z6666,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3047,(R (R (R Z7289 u55 55) u74 74) u119 119),Z3047,Z3047⟩,Z4115⟩⟩,⟨⟨⟨Z336,Z4763,Z336,Z336⟩,⟨(R u96 Z1548 96),(R Z5964 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u101 Z2332 101),(R (R Z6903 u74 74) u82 82),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3333,(R (R Z7513 u82 82) u89 89),Z3333,Z3333⟩⟩,⟨⟨(R Z614 u74 74),Z5058,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R Z1760 u97 97),(R (R Z6180 u74 74) u82 82),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2485 112),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3614,Z7738,Z3614,Z3614⟩⟩,⟨⟨(R u83 Z967 83),Z5212,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u101 Z1954 101),(R Z6400 u82 82),(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z7199 u74 74) u77 77),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3848⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5501,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2170,Z6724,Z2170,Z2170⟩,⟨Z3103,(R Z7347 u89 89),Z3103,Z3103⟩,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4271,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1322,Z5508,Z1322,Z1322⟩,⟨(R Z2185 u74 74),(R (R Z6750 u74 74) u82 82),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3109,(R Z7357 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R Z351 u67 67),Z4778,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1560 96),Z5990,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,(R Z6911 u74 74),Z2348,Z2348⟩,⟨Z3351,(R (R Z7519 u82 82) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z622,Z5064,Z622,Z622⟩,⟨Z1770,(R Z6195 u74 74),Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R (R Z7071 u77 77) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3619,Z7751,Z3619,Z3619⟩⟩,⟨⟨(R u83 (R (R Z986 u67 67) u81 81) 83),Z5236,(R u83 (R (R Z986 u67 67) u81 81) 83),(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨Z1968,(R (R Z6514 u89 89) u118 118),Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R (R Z7206 u74 74) u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3854⟩⟩,⟨⟨⟨Z186,Z4363,Z186,Z186⟩,⟨(R u83 Z1404 83),Z5652,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2224,(R (R (R Z6789 u55 55) u77 77) u119 119),Z2224,Z2224⟩,⟨Z3175,(R (R Z7408 u77 77) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4865,(R (R (R Z455 u74 74) u77 77) u89 89),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u96 Z1606 96),(R Z6042 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),(R Z6949 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3418,(R (R (R Z7548 u55 55) u82 82) u119 119),Z3418,Z3418⟩⟩,⟨⟨Z688,Z5092,Z688,Z688⟩,⟨Z1820,(R Z6238 u82 82),Z1820,Z1820⟩,⟨Z2628,(R Z7119 u89 89),Z2628,Z2628⟩,⟨Z3660,(R Z7777 u118 118),Z3660,Z3660⟩⟩,⟨⟨(R u21 Z1062 21),Z5267,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u48 Z2045 48),Z6558,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2988,(R Z7251 u74 74),Z2988,Z2988⟩,Z3875⟩⟩,⟨⟨⟨Z262,Z4515,Z262,Z262⟩,⟨(R u96 Z1456 96),Z5744,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),Z6841,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3236 u55 55),(R (R (R Z7449 u55 55) u77 77) u119 119),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4932,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1652 96),Z6098,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),(R Z6996 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,(R Z7694 u89 89),Z3454,Z3454⟩⟩,⟨⟨Z740,Z5128,Z740,Z740⟩,⟨Z1853,(R Z6322 u77 77),Z1853,Z1853⟩,⟨Z2674,(R Z7140 u118 118),Z2674,Z2674⟩,⟨Z3759,(R Z7818 u118 118),Z3759,Z3759⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5368,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6634 u118 118),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7277 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4039⟩⟩,⟨⟨⟨Z300,Z4715,Z300,Z300⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5870,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2285 112),Z6872,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3319,(R (R (R Z7475 u55 55) u77 77) u119 119),Z3319,Z3319⟩⟩,⟨⟨Z567,Z4992,Z567,Z567⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z6155 u55 55) u119 119),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2474 112),(R Z7028 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3524,(R (R (R (R Z7723 u55 55) u89 89) u118 118) u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5182,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R Z6366 u82 82),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2744,(R (R Z7174 u74 74) u82 82),Z2744,Z2744⟩,⟨Z3813,(R Z7848 u118 118),Z3813,Z3813⟩⟩,⟨⟨(R u96 Z1236 96),Z5470,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2145,(R Z6684 u118 118),Z2145,Z2145⟩,⟨Z3052,(R Z7298 u77 77),Z3052,Z3052⟩,Z4155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4303,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5543,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2189,(R Z6757 u74 74),Z2189,Z2189⟩,⟨(R Z3130 u57 57),(R (R Z7366 u55 55) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z356,Z4805,Z356,Z356⟩,⟨(R u32 Z1576 32),Z6008,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),(R Z6915 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3375,(R Z7525 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z632,Z5068,Z632,Z632⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6212 u74 74),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2515 113),(R (R Z7077 u77 77) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3635,Z7756,Z3635,Z3635⟩⟩,⟨⟨Z1005,Z5242,Z1005,Z1005⟩,⟨(R u101 Z2007 101),(R Z6522 u89 89),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2946,(R (R (R (R Z7211 u55 55) u74 74) u82 82) u119 119),Z2946,Z2946⟩,Z3860⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4387,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1420 32),Z5686,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,(R Z6796 u82 82),Z2229,Z2229⟩,⟨Z3184,(R (R Z7435 u77 77) u89 89),Z3184,Z3184⟩⟩,⟨⟨Z478,Z4900,Z478,Z478⟩,⟨(R u32 Z1629 32),Z6062,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),(R (R Z6954 u82 82) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3430,(R (R (R (R Z7557 u55 55) u82 82) u118 118) u119 119),Z3430,Z3430⟩⟩,⟨⟨Z697,Z5104,Z697,Z697⟩,⟨Z1834,Z6270,Z1834,Z1834⟩,⟨Z2648,(R (R (R Z7124 u55 55) u89 89) u119 119),Z2648,Z2648⟩,⟨Z3699,Z7781,Z3699,Z3699⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5280,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u112 Z2058 112),Z6574,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2992,(R Z7256 u74 74),Z2992,Z2992⟩,Z3879⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4535,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u21 Z1474 21),Z5772,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2254 48),Z6846,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3262 u119 119),(R Z7454 u77 77),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z544,Z4955,Z544,Z544⟩,⟨(R u96 Z1656 96),(R Z6114 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),(R Z7004 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3488,(R (R Z7700 u89 89) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z746,Z5142,Z746,Z746⟩,⟨Z1858,(R (R Z6330 u77 77) u118 118),Z1858,Z1858⟩,⟨Z2678,(R Z7153 u118 118),Z2678,Z2678⟩,⟨Z3763,(R Z7826 u118 118),Z3763,Z3763⟩⟩,⟨⟨(R u21 Z1162 21),Z5422,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2116,Z6642,Z2116,Z2116⟩,⟨Z3034,(R Z7282 u74 74),Z3034,Z3034⟩,Z4071⟩⟩,⟨⟨⟨Z310,Z4751,Z310,Z310⟩,⟨(R u32 Z1523 32),Z5930,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2308,(R Z6876 u118 118),Z2308,Z2308⟩,⟨Z3323,(R (R Z7480 u77 77) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z574,Z5014,Z574,Z574⟩,⟨Z1752,Z6162,Z1752,Z1752⟩,⟨(R u112 Z2478 112),(R (R Z7039 u74 74) u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3557,(R (R (R Z7728 u55 55) u89 89) u119 119),Z3557,Z3557⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5186,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1924,(R (R Z6384 u82 82) u118 118),Z1924,Z1924⟩,⟨Z2754,(R (R (R Z7191 u74 74) u77 77) u89 89),Z2754,Z2754⟩,Z3828⟩,⟨⟨(R u96 Z1244 96),Z5478,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2158,(R (R Z6696 u55 55) u119 119),Z2158,Z2158⟩,⟨Z3078,(R Z7310 u82 82),Z3078,Z3078⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨Z159,Z4331,Z159,Z159⟩,⟨Z1360,Z5603,Z1360,Z1360⟩,⟨Z2205,(R Z6761 u74 74),Z2205,Z2205⟩,⟨Z3152,(R Z7391 u118 118),Z3152,Z3152⟩⟩,⟨⟨Z378,Z4839,Z378,Z378⟩,⟨(R u32 Z1582 32),Z6018,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),(R Z6936 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3385,(R Z7529 u82 82),Z3385,Z3385⟩⟩,⟨⟨(R Z640 u9 9),Z5072,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1799,(R (R (R Z6220 u55 55) u74 74) u119 119),Z1799,Z1799⟩,⟨(R u113 Z2556 113),(R (R Z7084 u82 82) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3642,(R Z7761 u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u83 Z1024 83),Z5258,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u101 Z2018 101),(R Z6532 u89 89),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2965,(R (R Z7241 u74 74) u89 89),Z2965,Z2965⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4411,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1431 32),Z5706,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2233,(R Z6803 u82 82),Z2233,Z2233⟩,⟨(R Z3206 u118 118),(R (R (R (R Z7440 u55 55) u77 77) u89 89) u119 119),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z512,Z4908,Z512,Z512⟩,⟨(R u96 Z1644 96),Z6078,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),(R Z6985 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3436,(R (R (R Z7562 u55 55) u82 82) u119 119),Z3436,Z3436⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5115,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1844,Z6284,Z1844,Z1844⟩,⟨Z2664,Z7130,Z2664,Z2664⟩,⟨Z3706,Z7786,Z3706,Z3706⟩⟩,⟨⟨(R u21 Z1102 21),Z5304,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u112 Z2067 112),(R Z6582 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2996,(R (R (R Z7261 u55 55) u74 74) u119 119),Z2996,Z2996⟩,Z3885⟩⟩,⟨⟨⟨Z289,Z4551,Z289,Z289⟩,⟨(R u21 Z1484 21),Z5816,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2261 48),(R (R Z6852 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7458 u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z551,Z4980,Z551,Z551⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6132,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2461 48),Z7016,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3495,(R Z7712 u89 89),Z3495,Z3495⟩⟩,⟨⟨(R Z771 u77 77),Z5146,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1866,(R Z6340 u77 77),Z1866,Z1866⟩,⟨(R u49 Z2686 49),Z7162,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3769,(R (R (R Z7833 u55 55) u118 118) u119 119),Z3769,Z3769⟩⟩,⟨⟨(R u32 Z1215 32),Z5441,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2125,(R Z6656 u118 118),Z2125,Z2125⟩,⟨Z3043,(R (R Z7286 u74 74) u118 118),Z3043,Z3043⟩,Z4103⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4757,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1534 32),Z5956,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2326 101),(R Z6896 u118 118),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3327,(R (R (R Z7484 u55 55) u77 77) u119 119),Z3327,Z3327⟩⟩,⟨⟨Z600,Z5022,Z600,Z600⟩,⟨Z1757,(R (R Z6174 u74 74) u77 77),Z1757,Z1757⟩,⟨(R u112 Z2482 112),(R Z7046 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3572,Z7734,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5197,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1946 u37 37),(R Z6392 u82 82),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2853,(R (R Z7196 u74 74) u77 77),Z2853,Z2853⟩,Z3832⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5495,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2165,Z6706,Z2165,Z2165⟩,⟨Z3094,(R Z7317 u82 82),Z3094,Z3094⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨Z181,Z4347,Z181,Z181⟩,⟨(R Z1385 u19 19),Z5624,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2217,(R (R Z6782 u77 77) u89 89),Z2217,Z2217⟩,⟨Z3156,(R (R Z7402 u77 77) u82 82),Z3156,Z3156⟩⟩,⟨⟨Z403,Z4860,Z403,Z403⟩,⟨(R u96 Z1602 96),(R Z6034 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z6942 u55 55) u77 77) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3397,(R (R (R Z7535 u55 55) u82 82) u119 119),Z3397,Z3397⟩⟩,⟨⟨Z676,Z5078,Z676,Z676⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6228 u74 74),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 (R u83 Z2605 83) 113),(R (R Z7090 u82 82) u118 118),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3651,(R (R Z7765 u55 55) u119 119),Z3651,Z3651⟩⟩,⟨⟨(R u21 Z1050 21),Z5263,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u48 Z2038 48),(R Z6550 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7245 u74 74) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3870⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4431,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1445 96),Z5727,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2238,(R (R Z6834 u89 89) u118 118),Z2238,Z2238⟩,⟨Z3211,(R Z7444 u77 77),Z3211,Z3211⟩⟩,⟨⟨Z531,Z4924,Z531,Z531⟩,⟨(R u96 Z1648 96),(R (R Z6086 u55 55) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),(R Z6989 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3446,(R Z7690 u89 89),Z3446,Z3446⟩⟩,⟨⟨Z736,Z5122,Z736,Z736⟩,⟨Z1848,(R (R Z6306 u77 77) u89 89),Z1848,Z1848⟩,⟨Z2670,Z7134,Z2670,Z2670⟩,⟨Z3719,(R Z7790 u118 118),Z3719,Z3719⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5312,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u112 Z2076 112),Z6590,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,(R Z7272 u74 74),Z3005,Z3005⟩,Z3991⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4611,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5859,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z6865 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7470 u55 55) u77 77) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z560 u67 67),Z4985,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z1733 u50 50),Z6148,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2467 48),Z7020,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3515,(R Z7717 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z775,Z5158,Z775,Z775⟩,⟨(R u101 Z1900 101),(R Z6348 u77 77),(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2736,(R (R Z7167 u55 55) u119 119),Z2736,Z2736⟩,⟨Z3793,(R (R Z7837 u55 55) u119 119),Z3793,Z3793⟩⟩,⟨⟨(R u32 Z1221 32),Z5459,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2134 u97 97),Z6670,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3048,(R Z7291 u74 74),Z3048,Z3048⟩,Z4119⟩⟩,⟨⟨⟨Z346,Z4769,Z346,Z346⟩,⟨(R u96 Z1549 96),Z5966,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2333,(R (R Z6906 u74 74) u89 89),Z2333,Z2333⟩,⟨Z3335,(R (R Z7515 u82 82) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z616,Z5060,Z616,Z616⟩,⟨(R Z1761 u97 97),(R (R Z6190 u74 74) u89 89),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2487 112),(R Z7050 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3615,Z7739,Z3615,Z3615⟩⟩,⟨⟨(R u83 Z971 83),Z5213,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R u101 Z1955 101),(R Z6494 u89 89),(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7200 u74 74) u77 77),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3849⟩,⟨⟨Z1307,Z5502,Z1307,Z1307⟩,⟨Z2176,(R Z6733 u77 77),Z2176,Z2176⟩,⟨Z3104,(R (R Z7348 u89 89) u118 118),Z3104,Z3104⟩,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z4275,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1327,Z5511,Z1327,Z1327⟩,⟨(R Z2186 u74 74),(R (R Z6753 u74 74) u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3115,(R (R Z7358 u55 55) u119 119),Z3115,Z3115⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4779,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1561 96),Z5994,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),(R (R Z6912 u74 74) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3352,(R (R Z7521 u82 82) u89 89),Z3352,Z3352⟩⟩,⟨⟨Z626,Z5065,Z626,Z626⟩,⟨(R Z1786 u51 51),(R Z6198 u74 74),(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u113 Z2508 113),(R Z7072 u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3620,Z7753,Z3620,Z3620⟩⟩,⟨⟨(R u83 (R (R Z988 u67 67) u81 81) 83),Z5237,(R u83 (R (R Z988 u67 67) u81 81) 83),(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,⟨(R Z1976 u118 118),(R (R Z6516 u89 89) u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2930 113),(R (R Z7208 u74 74) u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3857⟩⟩,⟨⟨⟨Z187,Z4367,Z187,Z187⟩,⟨(R u83 Z1406 83),Z5658,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2226,(R Z6790 u77 77),Z2226,Z2226⟩,⟨Z3180,(R (R Z7409 u77 77) u82 82),Z3180,Z3180⟩⟩,⟨⟨Z471,Z4866,Z471,Z471⟩,⟨(R u96 Z1607 96),(R Z6046 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),(R Z6950 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3420,(R Z7549 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z693,Z5095,Z693,Z693⟩,⟨Z1821,(R Z6240 u82 82),Z1821,Z1821⟩,⟨Z2645,(R Z7121 u89 89),Z2645,Z2645⟩,⟨Z3672,(R (R Z7778 u55 55) u119 119),Z3672,Z3672⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5269,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2047 48),Z6562,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2989,(R (R Z7252 u74 74) u118 118),Z2989,Z2989⟩,Z3876⟩⟩,⟨⟨⟨Z263,Z4519,Z263,Z263⟩,⟨(R u96 Z1457 96),Z5745,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R Z6843 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3258 u119 119),(R Z7450 u77 77),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z539,Z4939,Z539,Z539⟩,⟨(R u96 Z1653 96),(R Z6102 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),(R (R Z6997 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,(R Z7696 u89 89),Z3456,Z3456⟩⟩,⟨⟨Z742,Z5133,Z742,Z742⟩,⟨Z1854,(R Z6324 u77 77),Z1854,Z1854⟩,⟨Z2675,(R (R Z7141 u55 55) u119 119),Z2675,Z2675⟩,⟨Z3760,(R (R Z7819 u55 55) u119 119),Z3760,Z3760⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5381,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6636 u118 118),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3031,(R (R Z7278 u74 74) u118 118),Z3031,Z3031⟩,Z4051⟩⟩,⟨⟨⟨Z302,Z4731,Z302,Z302⟩,⟨(R u32 Z1520 32),Z5871,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6873,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3320,(R Z7477 u77 77),Z3320,Z3320⟩⟩,⟨⟨Z568,Z5001,Z568,Z568⟩,⟨Z1749,(R (R Z6156 u55 55) u119 119),Z1749,Z1749⟩,⟨(R u112 Z2475 112),(R Z7029 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3525,(R (R Z7724 u89 89) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5183,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),(R Z6368 u82 82),(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,⟨Z2748,(R (R Z7177 u74 74) u89 89),Z2748,Z2748⟩,⟨Z3817,(R (R Z7851 u55 55) u119 119),Z3817,Z3817⟩⟩,⟨⟨(R u96 Z1238 96),Z5471,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2146,(R Z6686 u118 118),Z2146,Z2146⟩,⟨Z3054,(R (R Z7302 u77 77) u118 118),Z3054,Z3054⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4315,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5591,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2200,(R Z6758 u74 74),Z2200,Z2200⟩,⟨(R Z3131 u57 57),Z7369,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z357,Z4816,Z357,Z357⟩,⟨(R u32 Z1578 32),(R Z6010 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R Z6916 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3378,(R (R Z7526 u82 82) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z633,Z5069,Z633,Z633⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z6214 u74 74) u118 118),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z7078 u55 55) u77 77) u119 119),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3637,Z7757,Z3637,Z3637⟩⟩,⟨⟨(R Z1010 u19 19),Z5247,(R Z1010 u19 19),(R Z1010 u19 19)⟩,⟨Z2010,(R Z6524 u89 89),Z2010,Z2010⟩,⟨Z2958,(R (R Z7212 u74 74) u82 82),Z2958,Z2958⟩,Z3861⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4391,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1425 32),Z5692,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,(R Z6799 u82 82),Z2230,Z2230⟩,⟨Z3190,(R (R Z7437 u77 77) u89 89),Z3190,Z3190⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4903,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1633 32),Z6066,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2401,(R (R (R Z6955 u55 55) u82 82) u119 119),Z2401,Z2401⟩,⟨Z3432,(R (R Z7558 u82 82) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z717,Z5105,Z717,Z717⟩,⟨Z1839,Z6272,Z1839,Z1839⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7125 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3701,(R Z7782 u118 118),Z3701,Z3701⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z5293,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u112 Z2061 112),Z6575,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2993,(R Z7258 u74 74),Z2993,Z2993⟩,Z3880⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4539,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1478,Z5785,Z1478,Z1478⟩,⟨(R u48 Z2255 48),Z6847,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3264,(R Z7455 u77 77),Z3264,Z3264⟩⟩,⟨⟨Z545,Z4959,Z545,Z545⟩,⟨(R u96 Z1657 96),(R Z6116 u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),(R (R Z7005 u55 55) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3489,(R (R (R Z7701 u55 55) u89 89) u119 119),Z3489,Z3489⟩⟩,⟨⟨Z747,Z5143,Z747,Z747⟩,⟨Z1859,(R (R (R Z6334 u55 55) u77 77) u119 119),Z1859,Z1859⟩,⟨Z2679,(R (R Z7154 u55 55) u119 119),Z2679,Z2679⟩,⟨Z3764,(R (R Z7827 u55 55) u119 119),Z3764,Z3764⟩⟩,⟨⟨(R u83 Z1191 83),Z5432,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2119,Z6646,Z2119,Z2119⟩,⟨Z3035,(R (R (R (R Z7283 u55 55) u74 74) u118 118) u119 119),Z3035,Z3035⟩,Z4075⟩⟩,⟨⟨⟨Z314,Z4753,Z314,Z314⟩,⟨(R u32 Z1531 32),(R Z5934 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,(R (R Z6878 u55 55) u119 119),Z2314,Z2314⟩,⟨Z3324,(R (R Z7481 u77 77) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z588,Z5015,Z588,Z588⟩,⟨Z1753,Z6166,Z1753,Z1753⟩,⟨(R u112 Z2479 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3559,(R (R (R Z7729 u55 55) u89 89) u119 119),Z3559,Z3559⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5189,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1937,(R (R (R Z6386 u55 55) u82 82) u119 119),Z1937,Z1937⟩,⟨(R Z2757 u50 50),(R (R Z7192 u74 74) u77 77),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3829⟩,⟨⟨(R u96 Z1245 96),Z5480,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2159,(R (R Z6698 u55 55) u119 119),Z2159,Z2159⟩,⟨Z3080,(R Z7311 u82 82),Z3080,Z3080⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨Z161,Z4335,Z161,Z161⟩,⟨Z1370,Z5610,Z1370,Z1370⟩,⟨Z2207,(R Z6763 u74 74),Z2207,Z2207⟩,⟨Z3153,(R (R Z7394 u55 55) u119 119),Z3153,Z3153⟩⟩,⟨⟨Z379,Z4848,Z379,Z379⟩,⟨(R u96 Z1599 96),Z6020,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),(R Z6937 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3393,(R Z7532 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R Z643 u9 9),Z5073,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1808,(R Z6222 u74 74),Z1808,Z1808⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z7085 u82 82),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3644,(R Z7762 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u83 Z1025 83),Z5259,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z2021,Z6534,Z2021,Z2021⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7242 u74 74) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4415,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1432 32),Z5707,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2235,(R Z6829 u89 89),Z2235,Z2235⟩,⟨Z3207,(R (R Z7441 u77 77) u89 89),Z3207,Z3207⟩⟩,⟨⟨Z518,Z4910,Z518,Z518⟩,⟨(R u96 Z1645 96),Z6080,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),(R Z6986 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,(R (R (R Z7563 u55 55) u82 82) u119 119),Z3437,Z3437⟩⟩,⟨⟨(R Z721 u77 77),Z5116,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1845,Z6288,Z1845,Z1845⟩,⟨Z2666,Z7131,Z2666,Z2666⟩,⟨Z3708,(R (R (R Z7787 u55 55) u118 118) u119 119),Z3708,Z3708⟩⟩,⟨⟨(R u21 Z1105 21),Z5305,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2071 112),(R Z6584 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2997,(R Z7262 u74 74),Z2997,Z2997⟩,Z3886⟩⟩,⟨⟨⟨Z293,Z4575,Z293,Z293⟩,⟨Z1485,Z5834,Z1485,Z1485⟩,⟨(R u112 Z2269 112),Z6853,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7460 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z554,Z4981,Z554,Z554⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6134,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2462 48),(R Z7017 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3496,(R (R Z7713 u89 89) u118 118),Z3496,Z3496⟩⟩,⟨⟨(R Z772 u77 77),Z5147,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1869,(R Z6342 u77 77),Z1869,Z1869⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R (R Z7163 u55 55) u118 118) u119 119),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3771,(R Z7834 u118 118),Z3771,Z3771⟩⟩,⟨⟨(R u32 Z1216 32),Z5453,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2130 u97 97),(R (R Z6660 u55 55) u119 119),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3044,(R (R (R Z7287 u55 55) u74 74) u119 119),Z3044,Z3044⟩,Z4107⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4758,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1535 32),Z5958,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2327,(R (R Z6897 u55 55) u119 119),Z2327,Z2327⟩,⟨Z3328,(R (R (R Z7485 u55 55) u77 77) u119 119),Z3328,Z3328⟩⟩,⟨⟨(R Z612 u74 74),Z5053,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1758,(R (R Z6176 u74 74) u77 77),Z1758,Z1758⟩,⟨(R u112 Z2483 112),(R Z7047 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3579,(R Z7736 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5203,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1950,(R Z6396 u82 82),Z1950,Z1950⟩,⟨(R Z2865 u55 55),(R (R (R Z7197 u74 74) u77 77) u118 118),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3842⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5496,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2167,Z6710,Z2167,Z2167⟩,⟨Z3099,(R Z7343 u89 89),Z3099,Z3099⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨Z182,Z4351,Z182,Z182⟩,⟨(R u83 Z1394 83),Z5633,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2218,(R Z6783 u77 77),Z2218,Z2218⟩,⟨Z3157,(R (R Z7405 u77 77) u82 82),Z3157,Z3157⟩⟩,⟨⟨Z404,Z4861,Z404,Z404⟩,⟨(R u96 Z1603 96),(R Z6036 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),(R Z6943 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3399,(R Z7536 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z677,Z5083,Z677,Z677⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6230 u74 74),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2615 113),(R (R (R Z7091 u55 55) u82 82) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3654,Z7766,Z3654,Z3654⟩⟩,⟨⟨(R u21 Z1051 21),Z5264,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u48 Z2039 48),(R Z6552 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2978,(R (R Z7247 u74 74) u89 89),Z2978,Z2978⟩,Z3871⟩⟩,⟨⟨⟨Z247,Z4471,Z247,Z247⟩,⟨(R u96 Z1446 96),Z5733,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2240,(R (R (R Z6835 u55 55) u89 89) u119 119),Z2240,Z2240⟩,⟨(R Z3233 u55 55),(R Z7446 u77 77),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4926,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1649 96),Z6090,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),(R Z6991 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3447,(R Z7691 u89 89),Z3447,Z3447⟩⟩,⟨⟨Z737,Z5124,Z737,Z737⟩,⟨Z1850,(R (R Z6308 u77 77) u89 89),Z1850,Z1850⟩,⟨Z2671,Z7135,Z2671,Z2671⟩,⟨Z3733,(R (R Z7791 u55 55) u119 119),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5342,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2083,Z6594,Z2083,Z2083⟩,⟨Z3009,(R (R Z7273 u74 74) u118 118),Z3009,Z3009⟩,Z3995⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4615,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5862,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2279 112),Z6866,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7471 u77 77),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z562 u67 67),Z4987,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R Z1734 u2 2),(R Z6150 u118 118),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2471 48),(R Z7022 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3517,(R (R Z7718 u89 89) u118 118),Z3517,Z3517⟩⟩,⟨⟨Z777,Z5160,Z777,Z777⟩,⟨(R u101 Z1905 101),(R (R Z6358 u82 82) u89 89),(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2738,(R (R Z7168 u55 55) u119 119),Z2738,Z2738⟩,⟨Z3794,(R (R (R Z7843 u55 55) u118 118) u119 119),Z3794,Z3794⟩⟩,⟨⟨(R u96 Z1229 96),Z5462,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2135 u97 97),(R (R (R Z6676 u55 55) u118 118) u119 119),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3049,(R (R Z7293 u77 77) u82 82),Z3049,Z3049⟩,Z4123⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4773,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1556 96),(R Z5970 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u101 Z2335 101),(R Z6907 u74 74),(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3337,(R (R Z7516 u82 82) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R Z617 u74 74),Z5061,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1762 u97 97),(R (R Z6192 u74 74) u89 89),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2500 49),Z7058,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3616,Z7740,Z3616,Z3616⟩⟩,⟨⟨(R u83 Z980 83),Z5216,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R u101 Z1957 101),(R Z6498 u89 89),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R Z2892 u118 118),(R (R Z7201 u74 74) u77 77),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3850⟩,⟨⟨Z1315,Z5503,Z1315,Z1315⟩,⟨Z2179,Z6738,Z2179,Z2179⟩,⟨Z3105,(R (R (R Z7349 u55 55) u89 89) u119 119),Z3105,Z3105⟩,Z4247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26857 ok26857)
