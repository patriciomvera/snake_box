import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28631 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 981877088682983464) (lf 548875) (lf 548875)) (node (lf 7449468943) (lf 9372062974519473537064) (lf 7449468943) (lf 7449468943)) (node (lf 65426780905495) (lf 141303753916454) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105593) (lf 8781596013080202592270) (lf 2105593) (lf 2105593))) (node (node (lf 44531361882121) (lf 1144030864524427348) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 9371846809433940754486) (lf 1515577) (lf 1515577)) (node (lf 14967070879) (lf 9002650693891923230728) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 1108016358136594452) (lf 3162407) (lf 3162407))) (node (node (lf 102814874558611) (lf 7379409281792660979736) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341883) (lf 1044923633363648520) (lf 8523341883) (lf 8523341883)) (node (lf 140203773255855) (lf 78069889089548) (lf 140203773255855) (lf 140203773255855)) (node (lf 3318163) (lf 1044919782924927002) (lf 3318163) (lf 3318163))) (node (node (lf 6641602578041397330052) (lf 8043735265026314502172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 141303619682324) (lf 57729259986953) (lf 57729259986953)) (node (lf 113643749955258445950812216) (lf 1044950569250865164) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 734173610343907344) (lf 134148203773990) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 110510650499205) (lf 954858789453594670) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703085) (lf 9297978763947629002798) (lf 7583703085) (lf 7583703085)) (node (lf 1108003719927611542) (lf 1157540566243360838) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3482023) (lf 1071939182068416532) (lf 3482023) (lf 3482023))) (node (node (lf 1243022086335823893) (lf 5829873768000938803216) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416622745) (lf 8043681238323460374586) (lf 12416622745) (lf 12416622745)) (node (lf 663585) (lf 7305586267904576503816) (lf 663585) (lf 663585)) (node (lf 3326251) (lf 7305649325995941199894) (lf 3326251) (lf 3326251))) (node (node (lf 51129237069837) (lf 9297996766251510611992) (lf 51129237069837) (lf 51129237069837)) (node (lf 516145) (lf 17247535116) (lf 516145) (lf 516145)) (node (lf 16577880275) (lf 135247849226252) (lf 16577880275) (lf 16577880275)) (node (lf 3309929) (lf 8560235090792355086362) (lf 3309929) (lf 3309929))) (node (node (lf 31338833174537) (lf 6641611579735509680158) (lf 31338833174537) (lf 31338833174537)) (node (lf 14966972615) (lf 1157559254720086038) (lf 14966972615) (lf 14966972615)) (node (lf 69827243630651) (lf 945833992576466958) (lf 69827243630651) (lf 69827243630651)) (node (lf 783715955561054232) (lf 1126030756914511910) (lf 783715955561054232) (lf 783715955561054232)))) (node (node (node (lf 122891) (lf 900819991971561526) (lf 122891) (lf 122891)) (node (lf 20535787574) (lf 7822347324439237607470) (lf 20535787574) (lf 20535787574)) (node (lf 104576584825608357357961242) (lf 1157559260223012968) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490065) (lf 891802890870751252) (lf 3490065) (lf 3490065))) (node (node (lf 118209782161559) (lf 6862999522521609830416) (lf 118209782161559) (lf 118209782161559)) (node (lf 1007675) (lf 9371873840927309676616) (lf 1007675) (lf 1007675)) (node (lf 1621361843598065704) (lf 74771354402824) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522881) (lf 1071939182068793366) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614550798358) (lf 8855148809891132719132) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 1157509776159227918) (lf 1548473) (lf 1548473)) (node (lf 1135043461982863572) (lf 1044919782924828684) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3211639) (lf 1071946878649942052) (lf 3211639) (lf 3211639))) (node (node (lf 8560118009301034107016) (lf 8043618172535514284062) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 50033618231379) (lf 1071945232335880218) (lf 50033618231379) (lf 50033618231379)) (node (lf 14020102025499227619420) (lf 6051225688587089690638) (lf 14020102025499227619420) (lf 14020102025499227619420)) (node (lf 900809546141335580) (lf 1108019656671526980) (lf 900809546141335580) (lf 900809546141335580)))) (node (node (node (lf 9961593105863934074890) (lf 981886984287633466) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134152768102564) (lf 9372026949020989390894) (lf 134152768102564) (lf 134152768102564)) (node (lf 8389369941) (lf 891787497707765768) (lf 8389369941) (lf 8389369941)) (node (lf 3277083) (lf 115454224400404) (lf 3277083) (lf 3277083))) (node (node (lf 101165808427158) (lf 6198808653873847435288) (lf 101165808427158) (lf 101165808427158)) (node (lf 4094074909) (lf 88519813898248) (lf 4094074909) (lf 4094074909)) (node (lf 2072749) (lf 9002902895471056437256) (lf 2072749) (lf 2072749)) (node (lf 3457359) (lf 9076870023447705403414) (lf 3457359) (lf 3457359))) (node (node (lf 270353) (lf 7822230220953321111580) (lf 270353) (lf 270353)) (node (lf 178126521409602) (lf 1157562552718147598) (lf 178126521409602) (lf 178126521409602)) (node (lf 140204444672215) (lf 134148203528204) (lf 140204444672215) (lf 140204444672215)) (node (lf 3416479) (lf 9224263839749136498724) (lf 3416479) (lf 3416479))) (node (node (lf 1417261) (lf 7379517376979811090472) (lf 1417261) (lf 1417261)) (node (lf 64327135158341) (lf 1098968479837356068) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204578889951) (lf 78069889286158) (lf 140204578889951) (lf 140204578889951)) (node (lf 954852741804097566) (lf 9076843034835289964626) (lf 954852741804097566) (lf 954852741804097566))))) (node (node (node (node (lf 1335443) (lf 783720904101576748) (lf 1335443) (lf 1335443)) (node (lf 104465417232526) (lf 9372026947921477763116) (lf 104465417232526) (lf 104465417232526)) (node (lf 135804653068499) (lf 115459526115396) (lf 135804653068499) (lf 135804653068499)) (node (lf 3195139) (lf 9076842997451894620174) (lf 3195139) (lf 3195139))) (node (node (lf 87970662170760) (lf 1135024764781297750) (lf 87970662170760) (lf 87970662170760)) (node (lf 8120639543) (lf 7896161326730020814902) (lf 8120639543) (lf 8120639543)) (node (lf 17114587343) (lf 74769340989448) (lf 17114587343) (lf 17114587343)) (node (lf 3309863) (lf 1126035154961088532) (lf 3309863) (lf 3309863))) (node (node (lf 120407194820755) (lf 8043492068447412797464) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341871) (lf 1107974028146950152) (lf 8523341871) (lf 8523341871)) (node (lf 1144046262788145326) (lf 1098956382188716044) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3473761) (lf 1125984577425555482) (lf 3473761) (lf 3473761))) (node (node (lf 810742502000967812) (lf 9150566931048665137180) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128106595147913) (lf 141304022384660) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905775554745) (lf 1126015363751493644) (lf 136905775554745) (lf 136905775554745)) (node (lf 819744752043212816) (lf 1044943972181000230) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 110511187435657) (lf 1135002774548742190) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702701) (lf 7822257252446690033710) (lf 11879702701) (lf 11879702701)) (node (lf 8120901719) (lf 1157559257941311558) (lf 8120901719) (lf 8120901719)) (node (lf 3178761) (lf 738675003700232212) (lf 3178761) (lf 3178761))) (node (node (lf 30238650343447) (lf 6346391609265000529936) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 8855419042361449857082) (lf 16711622809) (lf 16711622809)) (node (lf 17181687968) (lf 9076473698983914684424) (lf 17181687968) (lf 17181687968)) (node (lf 3227955) (lf 9076536757075279380502) (lf 3227955) (lf 3227955))) (node (node (lf 103364831715482) (lf 9372062965723380514840) (lf 103364831715482) (lf 103364831715482)) (node (lf 499761) (lf 115459526115340) (lf 499761) (lf 499761)) (node (lf 68727597867093) (lf 82465922400268) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342703) (lf 9224317877447106904090) (lf 3342703) (lf 3342703))) (node (node (lf 89464347826477860678582280) (lf 6715425577628246376478) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14966972559) (lf 1157560354231730198) (lf 14966972559) (lf 14966972559)) (node (lf 140204713140467) (lf 1125977980355641358) (lf 140204713140467) (lf 140204713140467)) (node (lf 900809545872900120) (lf 945864778902454340) (lf 900809545872900120) (lf 900809545872900120)))) (node (node (node (lf 24740957921293) (lf 963870381587324982) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094074917) (lf 8043735274921919152174) (lf 4094074917) (lf 4094074917)) (node (lf 138003676356819) (lf 1157562558757945448) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293461) (lf 1098968476816801812) (lf 3293461) (lf 3293461))) (node (node (lf 963857191877664914) (lf 7896044212248988041232) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 138001528610971) (lf 9150539936938691559502) (lf 138001528610971) (lf 138001528610971)) (node (lf 136904835670185) (lf 1071931485487153160) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227973) (lf 7748524306153106620438) (lf 3227973) (lf 3227973))) (node (node (lf 122606218076311) (lf 6862945485923151052828) (lf 122606218076311) (lf 122606218076311)) (node (lf 1515697) (lf 141296773939214) (lf 1515697) (lf 1515697)) (node (lf 1135043461982617780) (lf 90162503909388) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3375481) (lf 891802890871013412) (lf 3375481) (lf 3375481))) (node (node (lf 3959791627) (lf 9371783745845017919518) (lf 3959791627) (lf 3959791627)) (node (lf 120410953392339) (lf 1157560354500165658) (lf 120410953392339) (lf 120410953392339)) (node (lf 14020102025498824769596) (lf 7748326143371455447054) (lf 14020102025498824769596) (lf 14020102025498824769596)) (node (lf 981874339434151964) (lf 9002956972751445442630) (lf 981874339434151964) (lf 981874339434151964)))) (node (node (node (lf 113811198713999) (lf 1144016570873266234) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655847) (lf 7896026217641687826484) (lf 3825655847) (lf 3825655847)) (node (lf 6376087639) (lf 1098953083653816328) (lf 6376087639) (lf 6376087639)) (node (lf 3440925) (lf 945864778902454292) (lf 3440925) (lf 3440925))) (node (node (lf 17044376608779) (lf 6862891440528599253016) (lf 17044376608779) (lf 17044376608779)) (node (lf 8389107741) (lf 88519812939784) (lf 8389107741) (lf 8389107741)) (node (lf 62129856929871) (lf 9002956938666584981512) (lf 62129856929871) (lf 62129856929871)) (node (lf 3277139) (lf 738675003834531866) (lf 3277139) (lf 3277139))) (node (node (lf 1319057) (lf 8043600157037493141532) (lf 1319057) (lf 1319057)) (node (lf 1468220762355195970) (lf 141297579147284) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 140204310421687) (lf 115454224400396) (lf 140204310421687) (lf 140204310421687)) (node (lf 3539325) (lf 9224317882944665042980) (lf 3539325) (lf 3539325))) (node (node (lf 3020201997) (lf 8043618178033072422952) (lf 3020201997) (lf 3020201997)) (node (lf 64327135043605) (lf 10805084198) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445881521099734106334) (lf 1098956382188912654) (lf 9445881521099734106334) (lf 9445881521099734106334)) (node (lf 1080953531370700830) (lf 9224444009022999085138) (lf 1080953531370700830) (lf 1080953531370700830))))) (node (node (node (node (lf 1122313) (lf 927836092177694764) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410574) (lf 9371756733043346669614) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 135804116164759) (lf 134151224066116) (lf 135804116164759) (lf 135804116164759)) (node (lf 3260675) (lf 9224443971639603740686) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 1144050655733727352) (lf 10403111059) (lf 10403111059)) (node (lf 3825541145) (lf 8855401025763917086774) (lf 3825541145) (lf 3825541145)) (node (lf 778329) (lf 1071931485487005704) (lf 778329) (lf 778329)) (node (lf 3457321) (lf 7305604289999667413014) (lf 3457321) (lf 3457321))) (node (node (lf 981886983952629915) (lf 6862972505321892069400) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 88520752545804) (lf 17114325179) (lf 17114325179)) (node (lf 111225898279995991730552880) (lf 84664140333068) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3162467) (lf 1071941381092048922) (lf 3162467) (lf 3162467))) (node (node (lf 161631833489447) (lf 9372080982320913285148) (lf 161631833489447) (lf 161631833489447)) (node (lf 15570903176) (lf 141297310810134) (lf 15570903176) (lf 15570903176)) (node (lf 1153058410315284664) (lf 1126030756914511884) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 963859940119330832) (lf 1126008766681628710) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 900803498022609028) (lf 900818892459933748) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879686313) (lf 9150422825756193669166) (lf 11879686313) (lf 11879686313)) (node (lf 5973385241) (lf 1157555960211685458) (lf 5973385241) (lf 5973385241)) (node (lf 3293453) (lf 945840589646282772) (lf 3293453) (lf 3293453))) (node (node (lf 1252047977422454807) (lf 7822131135164449013776) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124059) (lf 9150666026733141884986) (lf 4094124059) (lf 4094124059)) (node (lf 1982626) (lf 7748326140072920563720) (lf 1982626) (lf 1982626)) (node (lf 3424565) (lf 945838390623125526) (lf 3424565) (lf 3424565))) (node (node (lf 17044242358287) (lf 6420178592157042720796) (lf 17044242358287) (lf 17044242358287)) (node (lf 1056825) (lf 130849265950732) (lf 1056825) (lf 1056825)) (node (lf 1675405039931916340) (lf 1071939182068416524) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3457393) (lf 9076870025646728658970) (lf 3457393) (lf 3457393))) (node (node (lf 128105521160357) (lf 7822230222052832739358) (lf 128105521160357) (lf 128105521160357)) (node (lf 1071978770998018190) (lf 88521021112346) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1144052860663513306) (lf 675618013994729486) (lf 1144052860663513306) (lf 1144052860663513306)) (node (lf 1080953530968047640) (lf 1126008766681628740) (lf 1080953530968047640) (lf 1080953530968047640)))) (node (node (node (lf 1171471) (lf 1116992771199623222) (lf 1171471) (lf 1171471)) (node (lf 7852171301) (lf 9371900848231422787630) (lf 7852171301) (lf 7852171301)) (node (lf 16846119123) (lf 1157560360539963508) (lf 16846119123) (lf 16846119123)) (node (lf 3326231) (lf 108856349081620) (lf 3326231) (lf 3326231))) (node (node (lf 1253401) (lf 7600959357463881646096) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261210) (lf 9372081013107238862932) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 136355079848104) (lf 891787497708224520) (lf 136355079848104) (lf 136355079848104)) (node (lf 3162439) (lf 9224263832052555104278) (lf 3162439) (lf 3162439))) (node (node (lf 8191075032088930599054) (lf 6862963500321660567580) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 2105521) (lf 1044923633766301710) (lf 2105521) (lf 2105521)) (node (lf 66528440148023) (lf 1071946878649925644) (lf 66528440148023) (lf 66528440148023)) (node (lf 3473785) (lf 1098968476817063972) (lf 3473785) (lf 3473785))) (node (node (lf 7181131823) (lf 9150566932148176764958) (lf 7181131823) (lf 7181131823)) (node (lf 1089990970954121427) (lf 90170758316068) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2089087) (lf 9224065669270903930894) (lf 2089087) (lf 2089087)) (node (lf 774708756708950046) (lf 9003083073541012045894) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 113261375783055) (lf 1080973872671359048) (lf 113261375783055) (lf 113261375783055)) (node (lf 7986405399) (lf 9371909858729212428340) (lf 7986405399) (lf 7986405399)) (node (lf 8523604055) (lf 5534662808028219293704) (lf 8523604055) (lf 8523604055)) (node (lf 3440927) (lf 1126008766681628692) (lf 3440927) (lf 3440927))) (node (node (lf 32437673615371) (lf 8043483061248158040088) (lf 32437673615371) (lf 32437673615371)) (node (lf 16980091067) (lf 725164211529007112) (lf 16980091067) (lf 16980091067)) (node (lf 69826438324303) (lf 9076870015751124008968) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539285) (lf 8560027925209495666714) (lf 3539285) (lf 3539285))) (node (node (lf 1315079681447624741) (lf 7822257242551085383708) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13826064583) (lf 10805084180) (lf 13826064583) (lf 13826064583)) (node (lf 1144050661371822262) (lf 135247849619468) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 3441023) (lf 9224443983734231646244) (lf 3441023) (lf 3441023))) (node (node (lf 12684992677) (lf 9150485872852442087464) (lf 12684992677) (lf 12684992677)) (node (lf 16376307922) (lf 115459526115366) (lf 16376307922) (lf 16376307922)) (node (lf 9445881518900173848766) (lf 945833992576860174) (lf 9445881518900173848766) (lf 9445881518900173848766)) (node (lf 783718705078321192) (lf 9224471046013926146158) (lf 783718705078321192) (lf 783718705078321192))))) (node (node (node (node (lf 40134926082057) (lf 819750800632234030) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719377) (lf 7822239238048180518958) (lf 3288719377) (lf 3288719377)) (node (lf 135804116066455) (lf 141303753916484) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 82465922400276) (lf 3326211) (lf 3326211))) (node (node (lf 29139004497941) (lf 6346364587667236257808) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639145) (lf 9372026953419035902006) (lf 12416639145) (lf 12416639145)) (node (lf 761937) (lf 5682272789415183171592) (lf 761937) (lf 761937)) (node (lf 3195179) (lf 9076491721079005593622) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 7896026202248525037592) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 17247289356) (lf 12819226783) (lf 12819226783)) (node (lf 16577896691) (lf 108856348934156) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 7748524308352129875994) (lf 3309923) (lf 3309923))) (node (node (lf 31338833174565) (lf 7600815249972386922526) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197523471) (lf 1157552657650221078) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827377979483) (lf 738668406630416398) (lf 69827377979483) (lf 69827377979483)) (node (lf 702645109250031640) (lf 1108000964973576230) (lf 702645109250031640) (lf 702645109250031640)))) (node (node (node (lf 1006739467) (lf 1080962877555081268) (lf 1006739467) (lf 1006739467)) (node (lf 16174686353) (lf 8855337970971087274030) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 1108000965712068690) (lf 1794139) (lf 1794139)) (node (lf 3375377) (lf 1107970178647539732) (lf 3375377) (lf 3375377))) (node (node (lf 100615582834835) (lf 7379454313390888255504) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341787) (lf 9372062984415078187066) (lf 4228341787) (lf 4228341787)) (node (lf 62129453998121) (lf 7305649318299359805448) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408193) (lf 1107967979624382486) (lf 3408193) (lf 3408193))) (node (node (lf 52228882915343) (lf 7600770212876601507868) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564857) (lf 141304022384652) (lf 1564857) (lf 1564857)) (node (lf 139104933028053) (lf 84664945688588) (lf 139104933028053) (lf 139104933028053)) (node (lf 3178869) (lf 90164517191716) (lf 3178869) (lf 3178869))) (node (node (lf 1044936280432255140) (lf 7379535385880762466334) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7583965257) (lf 945844442769276954) (lf 7583965257) (lf 7583965257)) (node (lf 1135045111048782010) (lf 8781325797102559870990) (lf 1135045111048782010) (lf 1135045111048782010)) (node (lf 783715955829489692) (lf 1126015363751493700) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 25840603750411) (lf 900822190994817082) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 9298140893534214635566) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1126021967331868826) (lf 74768132964360) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3473689) (lf 134148203528212) (lf 3473689) (lf 3473689))) (node (node (lf 84628054252200188107210772) (lf 9371927853336512643088) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124085) (lf 9372026973210245202010) (lf 4094124085) (lf 4094124085)) (node (lf 1007723) (lf 1107960283043233800) (lf 1007723) (lf 1007723)) (node (lf 3342663) (lf 9076743922658138800150) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 7822203199355556839452) (lf 1318945) (lf 1318945)) (node (lf 581699) (lf 1157555955648282638) (lf 581699) (lf 581699)) (node (lf 1684415537855774774) (lf 4563714060) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3219847) (lf 8560181053094384680996) (lf 3219847) (lf 3219847))) (node (node (lf 1342130966965370924) (lf 9372080983420424912926) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1089990970954113170) (lf 945846087204503585) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 115457138711704186634616894) (lf 7748371179367729233934) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (node (lf 837759151492251678) (lf 9224471024023693590598) (lf 837759151492251678) (lf 837759151492251678)))) (node (node (node (lf 9346855575561) (lf 1080977171206242382) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252682408119) (lf 9297996782744185028662) (lf 135252682408119) (lf 135252682408119)) (node (lf 8523603999) (lf 639585918440816648) (lf 8523603999) (lf 8523603999)) (node (lf 3178789) (lf 1126015363751493652) (lf 3178789) (lf 3178789))) (node (node (lf 10404224882845128286218) (lf 6346391613663047041048) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12684992669) (lf 88519813152776) (lf 12684992669) (lf 12684992669)) (node (lf 13503584176538449985582) (lf 78066667864076) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3359067) (lf 9224110711864247484442) (lf 3359067) (lf 3359067))) (node (node (lf 99517413531813) (lf 9297996768450533867548) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 127554154201108) (lf 44535120453701) (lf 44535120453701)) (node (lf 2039929) (lf 1071965570347876364) (lf 2039929) (lf 2039929)) (node (lf 100066497421366) (lf 108856349327398) (lf 100066497421366) (lf 100066497421366))) (node (node (lf 3288719375) (lf 9150512894450206359592) (lf 3288719375) (lf 3288719375)) (node (lf 52232641470535) (lf 130849265991713) (lf 52232641470535) (lf 52232641470535)) (node (lf 1056889) (lf 1125977980356034574) (lf 1056889) (lf 1056889)) (lf 900812295390167080))))) (node (node (node (node (node (lf 17314627594) (lf 1080956280485314600) (lf 17314627594) (lf 17314627594)) (node (lf 61026049777679) (lf 9372080988917983051816) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151126) (lf 141304022384678) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105585) (lf 9002956941965119864846) (lf 2105585) (lf 2105585))) (node (node (lf 82209907429036952849072140) (lf 981902377450422358) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655861) (lf 7896134305132256542774) (lf 3825655861) (lf 3825655861)) (node (lf 14967038159) (lf 9224011622776840503304) (lf 14967038159) (lf 14967038159)) (node (lf 3211559) (lf 1126030756914511892) (lf 3211559) (lf 3211559))) (node (node (lf 120407060603027) (lf 7600770210677578252312) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 1157552656710696968) (lf 4228309023) (lf 4228309023)) (node (lf 139654084813006) (lf 891790796242665484) (lf 139654084813006) (lf 139654084813006)) (node (lf 3375457) (lf 1071941381091803162) (lf 3375457) (lf 3375457))) (node (node (lf 810742502202319010) (lf 8043744272225569259548) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 57729259970569) (lf 135250735710228) (lf 57729259970569) (lf 57729259970569)) (node (lf 113643749955258445145505848) (lf 1071972167417741324) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 756694357259911184) (lf 135247849619494) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 92919001325701) (lf 963865988708352046) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288670225) (lf 9371765740242601426990) (lf 3288670225) (lf 3288670225)) (node (lf 1108007568553853078) (lf 1044943976006484038) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3514795) (lf 1098960780235292692) (lf 3514795) (lf 3514795))) (node (node (lf 1243039680132481045) (lf 6862891436130552741904) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622837) (lf 8043708259921224646714) (lf 16711622837) (lf 16711622837)) (node (lf 106390194915959185433296928) (lf 7748308125674411048968) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391789) (lf 7748371183765775745046) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663781805736280084) (lf 9371783742546483036184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516129) (lf 108856349040652) (lf 516129) (lf 516129)) (node (lf 16846315731) (lf 137447140917260) (lf 16846315731) (lf 16846315731)) (node (lf 3342697) (lf 8781596019677272358938) (lf 3342697) (lf 3342697))) (node (node (lf 57727112241161) (lf 6862972508620426952734) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 1107967979624341526) (lf 16040714439) (lf 16040714439)) (node (lf 69827243499579) (lf 1071934784021889038) (lf 69827243499579) (lf 69827243499579)) (node (lf 810737553325326360) (lf 1108019656671526950) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 221195) (lf 927841589735833654) (lf 221195) (lf 221195)) (node (lf 1482805) (lf 9150512897748741242926) (lf 1482805) (lf 1482805)) (node (lf 12765696389844770185242) (lf 1108013062487457896) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3522833) (lf 945846087204503572) (lf 3522833) (lf 3522833))) (node (node (lf 100615985488019) (lf 8043591143241168617488) (lf 100615985488019) (lf 100615985488019)) (node (lf 8254873627) (lf 9372026963314640552008) (lf 8254873627) (lf 8254873627)) (node (lf 136905372803273) (lf 891787497707978760) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 1098960780235669526) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798350) (lf 9150296715071022415900) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 738668412871671822) (lf 1548465) (lf 1548465)) (node (lf 1135043461982863540) (lf 1071941381091704844) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3252619) (lf 1098968476816818212) (lf 3252619) (lf 3252619))) (node (node (lf 3959808045) (lf 8855274911780210950174) (lf 3959808045) (lf 3959808045)) (node (lf 1522263958689046594) (lf 1098966830100152346) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 14020102025499227619388) (lf 693632410490978318) (lf 14020102025499227619388) (lf 14020102025499227619388)) (node (lf 927831143905607708) (lf 1126034055449444420) (lf 927831143905607708) (lf 927831143905607708)))) (node (node (node (lf 9961593105864873598986) (lf 981886979388497978) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134153036538020) (lf 9298276001523035996206) (lf 134153036538020) (lf 134153036538020)) (node (lf 6241820701) (lf 945830694041518088) (lf 6241820701) (lf 6241820701)) (node (lf 3293467) (lf 130849266237460) (lf 3293467) (lf 3293467))) (node (node (lf 828750302635278472) (lf 6346382606463792283672) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107765) (lf 88521021857818) (lf 8389107765) (lf 8389107765)) (node (lf 16913399980) (lf 9076689871766028861448) (lf 16913399980) (lf 16913399980)) (node (lf 3162451) (lf 9224443976037650251798) (lf 3162451) (lf 3162451))) (node (node (lf 1319071) (lf 8043591149838238384156) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 88520752545812) (lf 1630279) (lf 1630279)) (node (lf 140204444672183) (lf 135247849373708) (lf 140204444672183) (lf 140204444672183)) (node (lf 3441021) (lf 8781596025174830497828) (lf 3441021) (lf 3441021))) (node (node (lf 3288703013) (lf 8855256902879259574312) (lf 3288703013) (lf 3288703013)) (node (lf 46734814781461) (lf 1107975676205760545) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204578824383) (lf 891790796242862094) (lf 140204578824383) (lf 140204578824383)) (node (lf 963859941058854942) (lf 9224416987425234813010) (lf 963859941058854942) (lf 963859941058854942))))) (node (node (node (node (lf 10872832132) (lf 819749701120606252) (lf 10872832132) (lf 10872832132)) (node (lf 130854635831471) (lf 6862999539014284247086) (lf 130854635831471) (lf 130854635831471)) (node (lf 122609976631447) (lf 141301337702468) (lf 122609976631447) (lf 122609976631447)) (node (lf 3219847) (lf 9224416950041839468558) (lf 3219847) (lf 3219847))) (node (node (lf 96767761850510) (lf 1144031964036055126) (lf 96767761850510) (lf 96767761850510)) (node (lf 3825639465) (lf 8855392018564662329398) (lf 3825639465) (lf 3825639465)) (node (lf 14966972575) (lf 74771354255368) (lf 14966972575) (lf 14966972575)) (node (lf 3326247) (lf 6051225692985136201750) (lf 3326247) (lf 3326247))) (node (node (lf 120409073901723) (lf 7379454317788934766616) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 1125988426656464904) (lf 8523341855) (lf 8523341855)) (node (lf 139654017433774) (lf 1107963581577674764) (lf 139654017433774) (lf 139654017433774)) (node (lf 3490145) (lf 891797393312874522) (lf 3490145) (lf 3490145))) (node (node (lf 30239724216359) (lf 9298140883638609985564) (lf 30239724216359) (lf 30239724216359)) (node (lf 15570903238) (lf 725164212468531222) (lf 15570903238) (lf 15570903238)) (node (lf 136905775456441) (lf 1108013059601661964) (lf 136905775456441) (lf 136905775456441)) (node (lf 837759150552727568) (lf 1071965570347876390) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 110512261177481) (lf 1144009973803499566) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702697) (lf 7896044228741662457902) (lf 11879702697) (lf 11879702697)) (node (lf 5973401625) (lf 1107994370789785670) (lf 5973401625) (lf 5973401625)) (node (lf 3293449) (lf 84664945688596) (lf 3293449) (lf 3293449))) (node (node (lf 47830836387863) (lf 6641539514444890226704) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 9150566947541339553850) (lf 1531963) (lf 1531963)) (node (lf 876611) (lf 9224047651573859532808) (lf 876611) (lf 876611)) (node (lf 3277107) (lf 9224110709665224228886) (lf 3277107) (lf 3277107))) (node (node (lf 103364831715482) (lf 9372080980121890029592) (lf 103364831715482) (lf 103364831715482)) (node (lf 499745) (lf 141301337702412) (lf 499745) (lf 499745)) (node (lf 68727597867061) (lf 82467935666188) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375473) (lf 9076843004048964386842) (lf 3375473) (lf 3375473))) (node (node (lf 89464347826477860678565896) (lf 6862999530218191224862) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16040714383) (lf 1125988427595989014) (lf 16040714383) (lf 16040714383)) (node (lf 139105067032763) (lf 5682272792713718054926) (lf 139105067032763) (lf 139105067032763)) (node (lf 927831143637172248) (lf 1071965570347876420) (lf 927831143637172248) (lf 927831143637172248)))) (node (node (node (lf 9887652997286160605194) (lf 981884785264377910) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4094074901) (lf 8855392014166615818286) (lf 4094074901) (lf 4094074901)) (node (lf 16846151899) (lf 1157559260625666158) (lf 16846151899) (lf 16846151899)) (node (lf 3326229) (lf 1107975676205760532) (lf 3326229) (lf 3326229))) (node (node (lf 963870386017198226) (lf 8043618164838932889616) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 104466222637210) (lf 9150666037728258162766) (lf 104466222637210) (lf 104466222637210)) (node (lf 136355549880520) (lf 1098953083654029320) (lf 136355549880520) (lf 136355549880520)) (node (lf 3260741) (lf 8781541974282720559126) (lf 3260741) (lf 3260741))) (node (node (lf 105014031999119) (lf 7379454319987958022172) (lf 105014031999119) (lf 105014031999119)) (node (lf 1515681) (lf 88520216051726) (lf 1515681) (lf 1515681)) (node (lf 2023543) (lf 90164517175308) (lf 2023543) (lf 2023543)) (node (lf 3408249) (lf 945846087204765732) (lf 3408249) (lf 3408249))) (node (node (lf 7181131821) (lf 7600959365160463040542) (lf 7181131821) (lf 7181131821)) (node (lf 118211795902611) (lf 1125988427864424474) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980599029) (lf 8781343811501069385742) (lf 16980599029) (lf 16980599029)) (node (lf 981870486714081308) (lf 9076743949046417866822) (lf 981870486714081308) (lf 981870486714081308)))) (node (node (node (lf 113811198828687) (lf 927851485340483656) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228309031) (lf 9371765743541136310324) (lf 4228309031) (lf 4228309031)) (node (lf 6376087631) (lf 1107960283042775048) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 1071965570347876372) (lf 3490077) (lf 3490077))) (node (node (lf 32437673631771) (lf 7379400274593406222360) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 141296371073032) (lf 12685107381) (lf 12685107381)) (node (lf 69826572574799) (lf 9076743914961557405704) (lf 69826572574799) (lf 69826572574799)) (node (lf 3293523) (lf 738675005847797786) (lf 3293523) (lf 3293523))) (node (node (lf 1351843) (lf 9371765730346996776988) (lf 1351843) (lf 1351843)) (node (lf 1468220762757849154) (lf 90162369667092) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 135805995245751) (lf 127550328700940) (lf 135805995245751) (lf 135805995245751)) (node (lf 3359103) (lf 9076843009546522525732) (lf 3359103) (lf 3359103))) (node (node (lf 4094009357) (lf 7600959370658021179432) (lf 4094009357) (lf 4094009357)) (node (lf 102762974726248130400632852) (lf 17247535142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445881521099734106302) (lf 1107963581577871374) (lf 9445881521099734106302) (lf 9445881521099734106302)) (node (lf 1116982328389730334) (lf 9224471030620763357266) (lf 1116982328389730334) (lf 1116982328389730334))))) (node (node (node (node (lf 22541666230281) (lf 963864889196724268) (lf 22541666230281) (lf 22541666230281)) (node (lf 130854635823246) (lf 6863008546213539004462) (lf 130854635823246) (lf 130854635823246)) (node (lf 135804653068487) (lf 141303619682372) (lf 135804653068487) (lf 135804653068487)) (node (lf 3285391) (lf 9224470993237368012814) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 1144052854756982908) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 9371909859828724056118) (lf 8120639529) (lf 8120639529)) (node (lf 778321) (lf 1098953083653881864) (lf 778321) (lf 778321)) (node (lf 3506473) (lf 8559982887014198624278) (lf 3506473) (lf 3506473))) (node (node (lf 981886983818403986) (lf 6715425574329711493144) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819292335) (lf 141297310679052) (lf 12819292335) (lf 12819292335)) (node (lf 13577380161131920359472) (lf 90162369560588) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3195235) (lf 1098962979258925082) (lf 3195235) (lf 3195235))) (node (node (lf 161631833538599) (lf 6420223629252828135454) (lf 161631833538599) (lf 161631833538599)) (node (lf 1794255) (lf 88520752922646) (lf 1794255) (lf 1794255)) (node (lf 1153058410315186360) (lf 1126035154961088524) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 1080953530431176720) (lf 1044950569250865190) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 900812294115631236) (lf 927840490224205876) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11879686289) (lf 9297996778346138517550) (lf 11879686289) (lf 11879686289)) (node (lf 8120901705) (lf 1098993768604794962) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 1044919782924828692) (lf 3211535) (lf 3211535))) (node (node (lf 1252047979033067543) (lf 7895918111459421437968) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8254890043) (lf 9298239979323086733370) (lf 8254890043) (lf 8254890043)) (node (lf 1908841) (lf 9224065665972369047560) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 1044917583901671446) (lf 3359031) (lf 3359031))) (node (node (lf 34636696870935) (lf 6641539521041959993372) (lf 34636696870935) (lf 34636696870935)) (node (lf 401441) (lf 141303216979980) (lf 401441) (lf 401441)) (node (lf 1675407238955171892) (lf 1107967979624251404) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3482023) (lf 9224443978236673507354) (lf 3482023) (lf 3482023))) (node (node (lf 128104447385737) (lf 7896017198347805163550) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465225) (lf 88521021358106) (lf 5436465225) (lf 5436465225)) (node (lf 1144052860663513274) (lf 7305586271203111387150) (lf 1144052860663513274) (lf 1144052860663513274)) (node (lf 1144003925751349272) (lf 1071972167417741380) (lf 1144003925751349272) (lf 1144003925751349272)))) (node (node (node (lf 25840603766799) (lf 1135007172595253302) (lf 25840603766799) (lf 25840603766799)) (node (lf 7852171285) (lf 9150548926545760272430) (lf 7852171285) (lf 7852171285)) (node (lf 14698569883) (lf 1157562559563251828) (lf 14698569883) (lf 14698569883)) (node (lf 3375385) (lf 115454224154644) (lf 3375385) (lf 3375385))) (node (node (lf 13745439023113) (lf 8043735258429244735504) (lf 13745439023113) (lf 13745439023113)) (node (lf 137451571470490) (lf 9372026971011221946454) (lf 137451571470490) (lf 137451571470490)) (node (lf 1117024664621220008) (lf 945830694041976840) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3211591) (lf 8560235088593331830806) (lf 3211591) (lf 3211591))) (node (node (lf 8191210140627843104918) (lf 8043555121041219354652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105505) (lf 1071934784021995534) (lf 2105505) (lf 2105505)) (node (lf 69826975031351) (lf 1098968476816801804) (lf 69826975031351) (lf 69826975031351)) (node (lf 3506553) (lf 1107975676206022692) (lf 3506553) (lf 3506553))) (node (node (lf 7181033483) (lf 9298140884738121613342) (lf 7181033483) (lf 7181033483)) (node (lf 981902380739747986) (lf 90164517175329) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827243729007) (lf 738668406764765198) (lf 69827243729007) (lf 69827243729007)) (node (lf 783715955963707422) (lf 9076870049835984470086) (lf 783715955963707422) (lf 783715955963707422)))) (node (node (node (lf 927837191354318991) (lf 1135017068199903304) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65424633159703) (lf 9372026952319524274228) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054815) (lf 5682236760618164142088) (lf 6376054815) (lf 6376054815)) (node (lf 3473695) (lf 1071972167417741332) (lf 3473695) (lf 3473695))) (node (node (lf 50029859659787) (lf 8855139800492854706200) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685058221) (lf 738665108095639560) (lf 12685058221) (lf 12685058221)) (node (lf 69826438094895) (lf 9224443968341068857352) (lf 69826438094895) (lf 69826438094895)) (node (lf 3359063) (lf 8781388854094412939290) (lf 3359063) (lf 3359063))) (node (node (lf 160531650773029) (lf 8043618171436002656284) (lf 160531650773029) (lf 160531650773029)) (node (lf 14362935495) (lf 108862456250388) (lf 14362935495) (lf 14362935495)) (node (lf 1117028513516011702) (lf 137447141310476) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 3473791) (lf 9076897052742051069988) (lf 3473791) (lf 3473791))) (node (node (lf 103365905588388) (lf 9298059825442386935848) (lf 103365905588388) (lf 103365905588388)) (node (lf 16376307922) (lf 141301337702438) (lf 16376307922) (lf 16376307922)) (node (lf 2105473) (lf 1071934784022282254) (lf 2105473) (lf 2105473)) (node (lf 810740302842593320) (lf 9224480053213180903534) (lf 810740302842593320) (lf 810740302842593320))))) (node (node (node (node (lf 1188989886728896521) (lf 837765199141748782) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7583703087) (lf 7896026214343152943150) (lf 7583703087) (lf 7583703087)) (node (lf 1108007568553951430) (lf 137449758998596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3350935) (lf 82467935666196) (lf 3350935) (lf 3350935))) (node (node (lf 46731190542357) (lf 6420151563962208682000) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 9298276005921082507318) (lf 12416639129) (lf 12416639129)) (node (lf 761889) (lf 6051207670890045292552) (lf 761889) (lf 761889)) (node (lf 3244331) (lf 9224065673668950442006) (lf 3244331) (lf 3244331))) (node (node (lf 33537051025429) (lf 9371765728147973521432) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 4563673100) (lf 17114325167) (lf 17114325167)) (node (lf 16846332147) (lf 115454224007180) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 8781541976481743814682) (lf 3342691) (lf 3342691))) (node (node (lf 22542605918217) (lf 7895963155152276619294) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322848423588720590862) (lf 1071945232067444758) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69827377979451) (lf 78067875872782) (lf 69827377979451) (lf 69827377979451)) (node (lf 734173610880778264) (lf 1126015363751493670) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 1812045835) (lf 1116991674574110772) (lf 1812045835) (lf 1812045835)) (node (lf 3959873589) (lf 9150485876150976970798) (lf 3959873589) (lf 3959873589)) (node (lf 67626206978075) (lf 1157560358258262098) (lf 67626206978075) (lf 67626206978075)) (node (lf 3408145) (lf 1125984577425457172) (lf 3408145) (lf 3408145))) (node (node (lf 118207768879251) (lf 7379481334988652527632) (lf 118207768879251) (lf 118207768879251)) (node (lf 8254906427) (lf 9372080998813587701818) (lf 8254906427) (lf 8254906427)) (node (lf 66527500509225) (lf 8560027915313891016712) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440961) (lf 1125982378402299926) (lf 3440961) (lf 3440961))) (node (node (lf 52231030431771) (lf 7822131141761518780444) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564849) (lf 88520215658510) (lf 1564849) (lf 1564849)) (node (lf 139104933028021) (lf 84666958954508) (lf 139104933028021) (lf 139104933028021)) (node (lf 3277173) (lf 891802890870767652) (lf 3277173) (lf 3277173))) (node (node (lf 1044931881915941000) (lf 7600896314765679738910) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436416017) (lf 1157540563290570778) (lf 5436416017) (lf 5436416017)) (node (lf 1144052310303523002) (lf 9002686725987477143566) (lf 1144052310303523002) (lf 1144052310303523002)) (node (lf 819744752848519196) (lf 1126027458379579460) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 43432789794827) (lf 927843788759089210) (lf 43432789794827) (lf 43432789794827)) (node (lf 103366442524836) (lf 9371927869829187059758) (lf 103366442524836) (lf 103366442524836)) (node (lf 6241869909) (lf 675614712372756488) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 135247849373716) (lf 3490073) (lf 3490073))) (node (node (lf 84628054252200188107210760) (lf 9372026932528314974224) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124077) (lf 9372063014101892137072) (lf 4094124077) (lf 4094124077)) (node (lf 2072817) (lf 1125974681821151240) (lf 2072817) (lf 2072817)) (node (lf 3424585) (lf 9224317875248083648534) (lf 3424585) (lf 3424585))) (node (node (lf 270367) (lf 8043564128240474112028) (lf 270367) (lf 270367)) (node (lf 680003) (lf 1098966829294845966) (lf 680003) (lf 680003)) (node (lf 140204444672243) (lf 108856349081612) (lf 140204444672243) (lf 140204444672243)) (node (lf 3244411) (lf 8781541981979301953572) (lf 3244411) (lf 3244411))) (node (node (lf 1342130966160048138) (lf 7379481348182792060968) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 1744981) (lf 945846092506480676) (lf 1744981) (lf 1744981)) (node (lf 115457138711704186097745982) (lf 8781388847497343172622) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (node (lf 837756396606275614) (lf 9224480031222948347974) (lf 837756396606275614) (lf 837756396606275614)))) (node (node (node (lf 26939175854093) (lf 1135020366734786638) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107989974287310998) (lf 9371783759039157452854) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14967070935) (lf 7305550239107557474312) (lf 14967070935) (lf 14967070935)) (node (lf 3195173) (lf 1108013059601661972) (lf 3195173) (lf 3195173))) (node (node (lf 10404368998033204142090) (lf 6420178589958019465240) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091037) (lf 891801246032773128) (lf 16980091037) (lf 16980091037)) (node (lf 140203907735759) (lf 693632409685573644) (lf 140203907735759) (lf 140203907735759)) (node (lf 3391835) (lf 84666959052826) (lf 3391835) (lf 3391835))) (node (node (lf 95119098552453) (lf 9371783744745506291740) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964805) (lf 141302814277652) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528440393833) (lf 1098987168514752524) (lf 66528440393833) (lf 66528440393833)) (node (lf 102265520676922) (lf 115454224400422) (lf 102265520676922) (lf 102265520676922))) (node (node (lf 4228243495) (lf 9371909852132142661672) (lf 4228243495) (lf 4228243495)) (node (lf 65426781003847) (lf 141303216980006) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056881) (lf 8781541969884674048014) (lf 1056881) (lf 1056881)) (lf 927833893154439208))))) (node (node (node (node (node (lf 1204357) (lf 1116985077504344104) (lf 1204357) (lf 1204357)) (node (lf 131403519221903) (lf 7822230229749414133804) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215052822) (lf 108862456250436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162371) (lf 9076743918260092289038) (lf 3162371) (lf 3162371))) (node (node (lf 82209907429036952849072136) (lf 1080981569252753494) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655849) (lf 8855364996966898057270) (lf 3825655849) (lf 3825655849)) (node (lf 17114587351) (lf 693629111150739464) (lf 17114587351) (lf 17114587351)) (node (lf 3227943) (lf 1108019656671526932) (lf 3227943) (lf 3227943))) (node (node (lf 120409073885339) (lf 7822131139562495524888) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341879) (lf 1071945231127920648) (lf 8523341879) (lf 8523341879)) (node (lf 139654084812974) (lf 945833992576417804) (lf 139654084812974) (lf 139654084812974)) (node (lf 3408225) (lf 1098962979258679322) (lf 3408225) (lf 3408225))) (node (node (lf 774711505958748292) (lf 9371909845535072895004) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99135754527527676485877768) (lf 141303753916436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 113643749955257345633878072) (lf 1098993765584617484) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 783715955024183312) (lf 137447141310502) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 110511187370117) (lf 981880387217866798) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583703081) (lf 7379535394676855488558) (lf 7583703081) (lf 7583703081)) (node (lf 5973401685) (lf 1071965573770756166) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 1107967979624251412) (lf 3547567) (lf 3547567))) (node (node (lf 1243039680132513813) (lf 8043483056850111528976) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416524441) (lf 9371873833230728282170) (lf 12416524441) (lf 12416524441)) (node (lf 2105567) (lf 8559964864919107715080) (lf 2105567) (lf 2105567)) (node (lf 3162419) (lf 8781388851895389683734) (lf 3162419) (lf 3162419))) (node (node (lf 85837127663781805736230924) (lf 9371909843336049639448) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1056831) (lf 108862456250380) (lf 1056831) (lf 1056831)) (node (lf 1126035163149394130) (lf 693636807732150284) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3211631) (lf 9002956948562189631514) (lf 3211631) (lf 3211631))) (node (node (lf 57727112224777) (lf 7379481342685233922078) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165199) (lf 1107974029086474262) (lf 13893165199) (lf 13893165199)) (node (lf 13946306041455445884986) (lf 1098956382188765198) (lf 13946306041455445884986) (lf 13946306041455445884986)) (node (lf 819744752580083736) (lf 1126034055449444390) (lf 819744752580083736) (lf 819744752580083736)))) (node (node (node (lf 15944059559947) (lf 954863187500105782) (lf 15944059559947) (lf 15944059559947)) (node (lf 3825639461) (lf 9298086850338686091310) (lf 3825639461) (lf 3825639461)) (node (lf 12765696388745191374874) (lf 1157560359734657128) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3178773) (lf 1044925280483049492) (lf 3178773) (lf 3178773))) (node (node (lf 118209782210711) (lf 6863008529720864587792) (lf 118209782210711) (lf 118209782210711)) (node (lf 8254873627) (lf 9372062992111659581512) (lf 8254873627) (lf 8254873627)) (node (lf 136905372803241) (lf 945830694041731080) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178821) (lf 1107967979624628246) (lf 3178821) (lf 3178821))) (node (node (lf 86441664369572614550765582) (lf 9297870667660967264284) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 88520215805966) (lf 1548449) (lf 1548449)) (node (lf 1117027414004367540) (lf 1107970178647539724) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3277175) (lf 1107975676205776932) (lf 3277175) (lf 3277175))) (node (node (lf 3154485259) (lf 9150422816960100646942) (lf 3154485259) (lf 3154485259)) (node (lf 1522266157712302146) (lf 1157559254988521498) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 114852675792889672658288700) (lf 693632412504244238) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 954852741669879836) (lf 1126035154961088580) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 96217938927759) (lf 1080966176089964602) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675520925860) (lf 9372062977818008420398) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8389369885) (lf 1044909887320064008) (lf 8389369885) (lf 8389369885)) (node (lf 3375389) (lf 135247849619476) (lf 3375389) (lf 3375389))) (node (node (lf 101165808427144) (lf 6420169582758764707864) (lf 101165808427144) (lf 101165808427144)) (node (lf 4094009373) (lf 134151224172660) (lf 4094009373) (lf 4094009373)) (node (lf 1957999) (lf 9224263824355973709832) (lf 1957999) (lf 1957999)) (node (lf 3195219) (lf 9076897045045469675542) (lf 3195219) (lf 3195219))) (node (node (lf 1319069) (lf 6863008536317934354460) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 141297310679060) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905775308983) (lf 137447141064716) (lf 136905775308983) (lf 136905775308983)) (node (lf 3473789) (lf 9002956954059747770404) (lf 3473789) (lf 3473789))) (node (node (lf 3288702989) (lf 9150404808059149271080) (lf 3288702989) (lf 3288702989)) (node (lf 64327135158293) (lf 1107975679092113444) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310388959) (lf 945833992576614414) (lf 140204310388959) (lf 140204310388959)) (node (lf 981874339568369694) (lf 9003083080138081812562) (lf 981874339568369694) (lf 981874339568369694))))) (node (node (node (node (lf 11074084997) (lf 837764099630121004) (lf 11074084997) (lf 11074084997)) (node (lf 130853696299150) (lf 7822230230848925761582) (lf 130853696299150) (lf 130853696299150)) (node (lf 135804116164807) (lf 141302814277700) (lf 135804116164807) (lf 135804116164807)) (node (lf 3227907) (lf 9003083042754686468110) (lf 3227907) (lf 3227907))) (node (node (lf 792721505079378056) (lf 1144034163059310682) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 3825639449) (lf 9150539923744552026166) (lf 3825639449) (lf 3825639449)) (node (lf 17114587295) (lf 891787497707831304) (lf 17114587295) (lf 17114587295)) (node (lf 3375401) (lf 693636808537489430) (lf 3375401) (lf 3375401))) (node (node (lf 837756402579759250) (lf 6641602569237720039448) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325111) (lf 88520215609356) (lf 12819325111) (lf 12819325111)) (node (lf 1974385) (lf 1125977980355592204) (lf 1974385) (lf 1974385)) (node (lf 3514795) (lf 945840589646626842) (lf 3514795) (lf 3514795))) (node (node (lf 1324087980348211239) (lf 9371927859933582409756) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 13490503816) (lf 738678859641421846) (lf 13490503816) (lf 13490503816)) (node (lf 136905641238713) (lf 1126027458379579404) (lf 136905641238713) (lf 136905641238713)) (node (lf 900809545336029200) (lf 1098987168514752550) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 110512261243017) (lf 819754099167117364) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702673) (lf 8043618181331607306286) (lf 11879702673) (lf 11879702673)) (node (lf 5973385289) (lf 1044950573076250706) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 84666958954516) (lf 3178765) (lf 3178765))) (node (node (lf 47832447000599) (lf 6862900443329807499280) (lf 47832447000599) (lf 47832447000599)) (node (lf 499771) (lf 9298140900131284402234) (lf 499771) (lf 499771)) (node (lf 23757406274) (lf 693629113969360904) (lf 23757406274) (lf 23757406274)) (node (lf 3309875) (lf 82467935797270) (lf 3309875) (lf 3309875))) (node (node (lf 12617777309) (lf 6198817663272125448220) (lf 12617777309) (lf 12617777309)) (node (lf 466993) (lf 127550328414220) (lf 466993) (lf 466993)) (node (lf 66528305913909) (lf 891795194289242124) (lf 66528305913909) (lf 66528305913909)) (node (lf 3408241) (lf 9224416956638909235226) (lf 3408241) (lf 3408241))) (node (node (lf 97318121808009) (lf 7379508364282998194206) (lf 97318121808009) (lf 97318121808009)) (node (lf 131406606491847) (lf 1157562553255018518) (lf 131406606491847) (lf 131406606491847)) (node (lf 140204578857179) (lf 6051207674188580175886) (lf 140204578857179) (lf 140204578857179)) (node (lf 954852741401444376) (lf 1098987168514752580) (lf 954852741401444376) (lf 954852741401444376)))) (node (node (node (lf 1206988890464952330) (lf 1080963977066709046) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 7852236853) (lf 9150539919346505515054) (lf 7852236853) (lf 7852236853)) (node (lf 14967070875) (lf 1157560360137310318) (lf 14967070875) (lf 14967070875)) (node (lf 3211543) (lf 1125990074983677972) (lf 3211543) (lf 3211543))) (node (node (lf 963870386419859607) (lf 9297996761853464100880) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 137451705696443) (lf 9372026966613175435342) (lf 137451705696443) (lf 137451705696443)) (node (lf 136355549880488) (lf 1107960283042988040) (lf 136355549880488) (lf 136355549880488)) (node (lf 3293509) (lf 9002902903167637831702) (lf 3293509) (lf 3293509))) (node (node (lf 122606218043535) (lf 8043537106642709839900) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105529) (lf 945844441963970574) (lf 2105529) (lf 2105529)) (node (lf 69827109511255) (lf 891802890870751244) (lf 69827109511255) (lf 69827109511255)) (node (lf 3424633) (lf 1044925280483311652) (lf 3424633) (lf 3424633))) (node (node (lf 7181017099) (lf 8043735266125826129950) (lf 7181017099) (lf 7181017099)) (node (lf 120410819158163) (lf 1157562553523453978) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980598973) (lf 9002704740385986658318) (lf 16980598973) (lf 16980598973)) (node (lf 1144003926019784732) (lf 9224317901636362715206) (lf 1144003926019784732) (lf 1144003926019784732)))) (node (node (node (lf 95668115996815) (lf 963880282359513160) (lf 95668115996815) (lf 95668115996815)) (node (lf 3691307031) (lf 7822257255745224917044) (lf 3691307031) (lf 3691307031)) (node (lf 8523604059) (lf 1125974681820692488) (lf 8523604059) (lf 8523604059)) (node (lf 3359007) (lf 1098987168514752532) (lf 3359007) (lf 3359007))) (node (node (lf 50029859676187) (lf 7600761203478323494936) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 725157614459142152) (lf 12685107373) (lf 12685107373)) (node (lf 69826572574767) (lf 9224317867551502254088) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342675) (lf 7305649328194964455450) (lf 3342675) (lf 3342675))) (node (node (lf 1351717) (lf 7379535384781250838556) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 90170758299668) (lf 118211393167559) (lf 118211393167559)) (node (lf 140204310192311) (lf 130849266237452) (lf 140204310192311) (lf 140204310192311)) (node (lf 3383707) (lf 9224416962136467374116) (lf 3383707) (lf 3383707))) (node (node (lf 11068316686594672459788) (lf 8043681228427855724584) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16376307922) (lf 108862456250406) (lf 16376307922) (lf 16376307922)) (node (lf 9445881521099733975230) (lf 1125977980355788814) (lf 9445881521099733975230) (lf 9445881521099733975230)) (node (lf 1134996726899245086) (lf 9224480037820018114642) (lf 1134996726899245086) (lf 1134996726899245086))))) (node (node (node (node (lf 40133852274697) (lf 1144008874291871788) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450033) (lf 7379517380278345973806) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 135247849619489) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293443) (lf 693636807732150292) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 5756068777307456864272) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 9298140897932261146678) (lf 8120639513) (lf 8120639513)) (node (lf 778273) (lf 1107960283042840584) (lf 778273) (lf 778273)) (node (lf 3522857) (lf 8781343815899115896854) (lf 3522857) (lf 3522857))) (node (node (lf 981886983952621714) (lf 6862999526919656341528) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819292319) (lf 88521021014028) (lf 12819292319) (lf 12819292319)) (node (lf 16175194345) (lf 2550300684) (lf 16175194345) (lf 16175194345)) (node (lf 3228003) (lf 1107970178647883802) (lf 3228003) (lf 3228003))) (node (node (lf 1384489) (lf 6862945487022662680606) (lf 1384489) (lf 1384489)) (node (lf 1786062) (lf 945844442500841494) (lf 1786062) (lf 1786062)) (node (lf 1153058410180968632) (lf 675618010907705358) (lf 1153058410180968632) (lf 1153058410180968632)) (node (lf 1144003925214478352) (lf 1071972167417741350) (lf 1144003925214478352) (lf 1144003925214478352)))) (node (node (node (lf 900812294652502148) (lf 954862087988478004) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879653521) (lf 9371783754641110941742) (lf 11879653521) (lf 11879653521)) (node (lf 5973286937) (lf 1157559258746617938) (lf 5973286937) (lf 5973286937)) (node (lf 3244303) (lf 1071941381091704852) (lf 3244303) (lf 3244303))) (node (node (lf 1252047979033116695) (lf 8043492064049366286352) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 67624059232283) (lf 9372026955618059157562) (lf 67624059232283) (lf 67624059232283)) (node (lf 66528037642313) (lf 738665108229881864) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 1071939182068547606) (lf 3350935) (lf 3350935))) (node (node (lf 52228882915351) (lf 6862900449926877265948) (lf 52228882915351) (lf 52228882915351)) (node (lf 96718788214909369626001440) (lf 134151224066060) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 139104664576181) (lf 1125982378402168844) (lf 139104664576181) (lf 139104664576181)) (node (lf 3506545) (lf 9224470999834437779482) (lf 3506545) (lf 3506545))) (node (node (lf 128105521160329) (lf 6863008537417445982238) (lf 128105521160329) (lf 128105521160329)) (node (lf 7583965263) (lf 891797393312587802) (lf 7583965263) (lf 7583965263)) (node (lf 9372081034555501002938) (lf 7748308128972945932302) (lf 9372081034555501002938) (lf 9372081034555501002938)) (node (lf 734173611149213724) (lf 1098993765584617540) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 43432789811215) (lf 1144014371850010678) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538661720085) (lf 9371909855430677545006) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407855771) (lf 1157562559697469558) (lf 138003407855771) (lf 138003407855771)) (node (lf 3408153) (lf 127550328455188) (lf 3408153) (lf 3408153))) (node (node (lf 31337759301653) (lf 8043744265628499492880) (lf 31337759301653) (lf 31337759301653)) (node (lf 137451705688218) (lf 9372062999808240975958) (lf 137451705688218) (lf 137451705688218)) (node (lf 8255299691) (lf 1044909887320522760) (lf 8255299691) (lf 8255299691)) (node (lf 3260743) (lf 8781596017478249103382) (lf 3260743) (lf 3260743))) (node (node (lf 8191210140627843104910) (lf 9297933718055750565916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 1071945231530573838) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1684415537923154006) (lf 1107975676205760524) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3539321) (lf 1125990074983940132) (lf 3539321) (lf 3539321))) (node (node (lf 7181131787) (lf 9371927861033094037534) (lf 7181131787) (lf 7181131787)) (node (lf 1089988771796639890) (lf 891802890870751265) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827243663423) (lf 738668408778031118) (lf 69827243663423) (lf 69827243663423)) (node (lf 810737553727979550) (lf 9224444002425929318470) (lf 810737553727979550) (lf 810737553727979550)))) (node (node (node (lf 113261375897743) (lf 1144024267454660680) (lf 113261375897743) (lf 113261375897743)) (node (lf 93696104730989123407757334) (lf 9372080995515052818484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8523604047) (lf 6051171642093026263048) (lf 8523604047) (lf 8523604047)) (node (lf 3490079) (lf 1098993765584617492) (lf 3490079) (lf 3490079))) (node (node (lf 50031738740763) (lf 9371648634557661675544) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 738678858701897736) (lf 12685058205) (lf 12685058205)) (node (lf 13503521126143666798638) (lf 9224470989938833129480) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3424599) (lf 9002749782979330211866) (lf 3424599) (lf 3424599))) (node (node (lf 160532187643941) (lf 8855274910680699322396) (lf 160532187643941) (lf 160532187643941)) (node (lf 14362984647) (lf 115459526115348) (lf 14362984647) (lf 14362984647)) (node (lf 1144050661371592886) (lf 945864778902454284) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 3506559) (lf 9224471005331995918372) (lf 3506559) (lf 3506559))) (node (node (lf 1433647) (lf 9371846801737359360040) (lf 1433647) (lf 1433647)) (node (lf 1999061) (lf 127550328455201) (lf 1999061) (lf 1999061)) (node (lf 1056895) (lf 1098956382189158414) (lf 1056895) (lf 1056895)) (node (lf 819747502097350696) (lf 9224480056511715786868) (lf 819747502097350696) (lf 819747502097350696))))) (node (node (node (node (lf 84122371432581) (lf 900815593925050414) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288703017) (lf 8855256906177794457646) (lf 3288703017) (lf 3288703017)) (node (lf 999917328870719638) (lf 141304022384708) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3416479) (lf 891795194289242132) (lf 3416479) (lf 3416479))) (node (node (lf 46732801155093) (lf 6862873421732043227152) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622839) (lf 9372062982216054931510) (lf 16711622839) (lf 16711622839)) (node (lf 1056857) (lf 675614713446580232) (lf 1056857) (lf 1056857)) (node (lf 3260715) (lf 738672804811276310) (lf 3260715) (lf 3260715))) (node (node (lf 51129237069845) (lf 7822257240352062128152) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325151) (lf 10805084172) (lf 17114325151) (lf 17114325151)) (node (lf 16443662547) (lf 130849265844236) (lf 16443662547) (lf 16443662547)) (node (lf 3178857) (lf 9076689881661633511450) (lf 3178857) (lf 3178857))) (node (node (lf 57727112241189) (lf 6862963501421172195358) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879407095822) (lf 1157555956185153558) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 68727732002875) (lf 78069889138702) (lf 68727732002875) (lf 68727732002875)) (node (lf 756694357796782104) (lf 1099009158747635750) (lf 756694357796782104) (lf 756694357796782104)))) (node (node (node (lf 106507) (lf 1144013272338382900) (lf 106507) (lf 106507)) (node (lf 20535754804) (lf 9298059828740921819182) (lf 20535754804) (lf 20535754804)) (node (lf 67626341195803) (lf 1157562557281550418) (lf 67626341195803) (lf 67626341195803)) (node (lf 3440913) (lf 90162503909396) (lf 3440913) (lf 3440913))) (node (node (lf 100615985504407) (lf 7822203192758487072784) (lf 100615985504407) (lf 100615985504407)) (node (lf 67624193450011) (lf 8855365006862502707272) (lf 67624193450011) (lf 67624193450011)) (node (lf 1621361844068098120) (lf 9002749773083725561864) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473729) (lf 891795194289618966) (lf 3473729) (lf 3473729))) (node (node (lf 86440483642843358226989070) (lf 7895918118056491204636) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564833) (lf 725162012908371982) (lf 1564833) (lf 1564833)) (node (lf 136905641074869) (lf 891797393312530444) (lf 136905641074869) (lf 136905641074869)) (node (lf 3309941) (lf 945846087204519972) (lf 3309941) (lf 3309941))) (node (node (lf 1044936279962452104) (lf 7822257243650597011486) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7583965201) (lf 1044923634571608090) (lf 7583965201) (lf 7583965201)) (node (lf 2072701) (lf 9076473702282449567758) (lf 2072701) (lf 2072701)) (node (lf 837759151358033948) (lf 1108016358136594500) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 43433863667727) (lf 954865386523361338) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675520925860) (lf 9150666020136072118318) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8389369947) (lf 693629111150673928) (lf 8389369947) (lf 8389369947)) (node (lf 3522841) (lf 137447141064724) (lf 3522841) (lf 3522841))) (node (node (lf 84628054252200188107194376) (lf 9372080975723843518480) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 9372081028500401651824) (lf 8389107771) (lf 8389107771)) (node (lf 16980517037) (lf 7748524298456525225992) (lf 16980517037) (lf 16980517037)) (node (lf 3490121) (lf 9076843001849941131286) (lf 3490121) (lf 3490121))) (node (node (lf 270365) (lf 9371729701549977747484) (lf 270365) (lf 270365)) (node (lf 178125716103234) (lf 1157560353694859278) (lf 178125716103234) (lf 178125716103234)) (node (lf 136905775538391) (lf 115454224154636) (lf 136905775538391) (lf 136905775538391)) (node (lf 3375485) (lf 9002902910864219226148) (lf 3375485) (lf 3375485))) (node (node (lf 1342130966965354506) (lf 8855220874082240544808) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 48933972369477) (lf 1071946878649925665) (lf 48933972369477) (lf 48933972369477)) (node (lf 115457138711701987074490430) (lf 9076536752677232869390) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (node (lf 900809546275553310) (lf 8781695129655400267858) (lf 900809546275553310) (lf 900809546275553310)))) (node (node (node (lf 44531361898509) (lf 1144027565989544014) (lf 44531361898509) (lf 44531361898509)) (node (lf 135252279746710) (lf 8855337975369133785142) (lf 135252279746710) (lf 135252279746710)) (node (lf 14967070927) (lf 7748272096877392019464) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 1126027458379579412) (lf 3309861) (lf 3309861))) (node (node (lf 10404369013426366930954) (lf 6641539518842936737816) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564735) (lf 945844441561317384) (lf 1564735) (lf 1564735)) (node (lf 140203907735727) (lf 738668406630367244) (lf 140203907735727) (lf 140203907735727)) (node (lf 3490139) (lf 891797393312628762) (lf 3490139) (lf 3490139))) (node (node (lf 99517145063557) (lf 8043681221830785957916) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259987013) (lf 141303216979988) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528306077753) (lf 1107994367903711244) (lf 66528306077753) (lf 66528306077753)) (node (lf 139648916504643) (lf 127550328700966) (lf 139648916504643) (lf 139648916504643))) (node (node (lf 3154436111) (lf 9150566937645734903848) (lf 3154436111) (lf 3154436111)) (node (lf 47834326425623) (lf 141303619682342) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105599) (lf 9002902898769591320590) (lf 2105599) (lf 2105599)) (lf 954855490918711336))))) (node (node (node (node (node (lf 1335429) (lf 1144006675268616232) (lf 1335429) (lf 1335429)) (node (lf 131404458745999) (lf 8043618180232095678508) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038389123694614) (lf 141300532297796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3187075) (lf 8781695092272004923406) (lf 3187075) (lf 3187075))) (node (node (lf 82209907429036952849055752) (lf 1117010366271782998) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 9150512902146787754038) (lf 3825655833) (lf 3825655833)) (node (lf 14967038111) (lf 738665108095533064) (lf 14967038111) (lf 14967038111)) (node (lf 3260711) (lf 1126034055449444372) (lf 3260711) (lf 3260711))) (node (node (lf 102815008776339) (lf 7895918115857467949080) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228243487) (lf 1098966828892192776) (lf 4228243487) (lf 4228243487)) (node (lf 131957436039342) (lf 1071934784021839884) (lf 131957436039342) (lf 131957436039342)) (node (lf 3440993) (lf 1107970178647638042) (lf 3440993) (lf 3440993))) (node (node (lf 810740302977712260) (lf 8855419025868775440412) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 99135754527527676485861384) (lf 137449758998548) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905775554793) (lf 1108000964973576204) (lf 136905775554793) (lf 136905775554793)) (node (lf 810737552788455440) (lf 945864778902454310) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 92919001391241) (lf 1080959579020197934) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703057) (lf 7600896323561772761134) (lf 7583703057) (lf 7583703057)) (node (lf 5973401673) (lf 1157555959406379078) (lf 5973401673) (lf 5973401673)) (node (lf 3383707) (lf 1125982378402168852) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 6198817656675055681552) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 8043735281518988918842) (lf 16711622825) (lf 16711622825)) (node (lf 1826977) (lf 9002686722688942260232) (lf 1826977) (lf 1826977)) (node (lf 3195187) (lf 9002749780780306956310) (lf 3195187) (lf 3195187))) (node (node (lf 10738704538) (lf 9372026936926361485336) (lf 10738704538) (lf 10738704538)) (node (lf 499769) (lf 141300532297740) (lf 499769) (lf 499769)) (node (lf 2007157) (lf 738672804676943884) (lf 2007157) (lf 2007157)) (node (lf 3285391) (lf 9076743924857162055706) (lf 3285391) (lf 3285391))) (node (node (lf 57727649128457) (lf 8855220868584682405918) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 1107967980363235350) (lf 16040845519) (lf 16040845519)) (node (lf 13946306040904549089338) (lf 1107963581577723918) (lf 13946306040904549089338) (lf 13946306040904549089338)) (node (lf 837759151089598488) (lf 1126035154961088550) (lf 837759151089598488) (lf 837759151089598488)))) (node (node (node (lf 24740957888523) (lf 963870386754863158) (lf 24740957888523) (lf 24740957888523)) (node (lf 3825639445) (lf 9371873826633658515502) (lf 3825639445) (lf 3825639445)) (node (lf 14967070931) (lf 1126027460996972648) (lf 14967070931) (lf 14967070931)) (node (lf 3277077) (lf 1071946878649925652) (lf 3277077) (lf 3277077))) (node (node (lf 819742003801809042) (lf 7822257235954015617040) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 138001394393243) (lf 9372081006510169096264) (lf 138001394393243) (lf 138001394393243)) (node (lf 132506789159081) (lf 1044909887320277000) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195205) (lf 1125982378402545686) (lf 3195205) (lf 3195205))) (node (node (lf 87421577519247) (lf 9371657643955939688476) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105533) (lf 78073982926862) (lf 2105533) (lf 2105533)) (node (lf 1135041812513849524) (lf 1125984577425457164) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3342711) (lf 1125990074983694372) (lf 3342711) (lf 3342711))) (node (node (lf 7181033517) (lf 9297996769550045495326) (lf 7181033517) (lf 7181033517)) (node (lf 1522266157846519874) (lf 1107974029354909722) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 14020102025499227422780) (lf 7305604285601620901902) (lf 14020102025499227422780) (lf 14020102025499227422780)) (node (lf 963859940924637212) (lf 8781596043866528170054) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 113810124972175) (lf 1116994973108994106) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 9372080992216517935150) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1071931485486940168) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 137447141310484) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 6641530511643681980440) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 137449759055994) (lf 8389107757) (lf 8389107757)) (node (lf 69826572574827) (lf 8781596009781667708936) (lf 69826572574827) (lf 69826572574827)) (node (lf 3227987) (lf 9224480004834669281302) (lf 3227987) (lf 3227987))) (node (node (lf 1319065) (lf 7896026204447548293148) (lf 1319065) (lf 1319065)) (node (lf 1468216364308684866) (lf 88521021014036) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 140204310421719) (lf 108856349327372) (lf 140204310421719) (lf 140204310421719)) (node (lf 3506557) (lf 9076743930354720194596) (lf 3506557) (lf 3506557))) (node (node (lf 4094009381) (lf 9371765736944066543656) (lf 4094009381) (lf 4094009381)) (node (lf 64327672045637) (lf 1125990074983677985) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204310257855) (lf 1071934784022036494) (lf 140204310257855) (lf 140204310257855)) (node (lf 981871586225709086) (lf 9076870056433054236754) (lf 981871586225709086) (lf 981871586225709086))))) (node (node (node (node (lf 11006967941) (lf 837764093187670060) (lf 11006967941) (lf 11006967941)) (node (lf 1071961176731410574) (lf 8855247898978539700270) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 118211661586583) (lf 141303216980036) (lf 118211661586583) (lf 118211661586583)) (node (lf 3252619) (lf 9076870019049658892302) (lf 3252619) (lf 3252619))) (node (node (lf 96767761850504) (lf 1144046257687216240) (lf 96767761850504) (lf 96767761850504)) (node (lf 8120639541) (lf 9371900852629469298742) (lf 8120639541) (lf 8120639541)) (node (lf 778333) (lf 1044909887320129544) (lf 778333) (lf 778333)) (node (lf 3424553) (lf 693636810550755350) (lf 3424553) (lf 3424553))) (node (node (lf 981871590655615122) (lf 6715398552731947221016) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325103) (lf 10804690956) (lf 12819325103) (lf 12819325103)) (node (lf 13577380161132323012656) (lf 82464848642060) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3539297) (lf 1044919782925172762) (lf 3539297) (lf 3539297))) (node (node (lf 161631296618535) (lf 9372026939125384740892) (lf 161631296618535) (lf 161631296618535)) (node (lf 127556839325832) (lf 88520752676886) (lf 127556839325832) (lf 127556839325832)) (node (lf 1153058410315284712) (lf 1108016358136594444) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 927831143100301328) (lf 1107994367903711270) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 756688309946753156) (lf 837768497676632116) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686383) (lf 8855274920576303972398) (lf 16174686383) (lf 16174686383)) (node (lf 8120901717) (lf 1157552661676752978) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 891797393312530452) (lf 3244301) (lf 3244301))) (node (node (lf 47832447049751) (lf 7379409277394614468624) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124059) (lf 9371927876426256826426) (lf 4094124059) (lf 4094124059)) (node (lf 1990819) (lf 7305604282303086018568) (lf 1990819) (lf 1990819)) (node (lf 3326259) (lf 891795194289373206) (lf 3326259) (lf 3326259))) (node (node (lf 1302559) (lf 6346391615862070296604) (lf 1302559) (lf 1302559)) (node (lf 466977) (lf 141302814277644) (lf 466977) (lf 466977)) (node (lf 68727329169461) (lf 945838390622994444) (lf 68727329169461) (lf 68727329169461)) (node (lf 3441009) (lf 9003083049351756234778) (lf 3441009) (lf 3441009))) (node (node (lf 101716168319113) (lf 7600869293167915466782) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609439662223) (lf 738678859909857306) (lf 122609439662223) (lf 122609439662223)) (node (lf 138005018534075) (lf 675618011981463566) (lf 138005018534075) (lf 138005018534075)) (node (lf 963859940656201752) (lf 1107994367903711300) (lf 963859940656201752) (lf 963859940656201752)))) (node (node (node (lf 1206988891270258698) (lf 1116992774085738550) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3557072917) (lf 9298113871936450363438) (lf 3557072917) (lf 3557072917)) (node (lf 138003676356763) (lf 1157562559160598638) (lf 138003676356763) (lf 138003676356763)) (node (lf 3277079) (lf 4563714068) (lf 3277079) (lf 3277079))) (node (node (lf 963870386419851410) (lf 9371783738148436525072) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1126004373065261210) (lf 9372026969911710318676) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 131957033337000) (lf 1125974681820905480) (lf 131957033337000) (lf 131957033337000)) (node (lf 3342661) (lf 9076689879462610255894) (lf 3342661) (lf 3342661))) (node (node (lf 122608365592719) (lf 6641602571436743295004) (lf 122608365592719) (lf 122608365592719)) (node (lf 1450145) (lf 1157540562485264398) (lf 1450145) (lf 1450145)) (node (lf 69827109511223) (lf 945846087204503564) (lf 69827109511223) (lf 69827109511223)) (node (lf 3449251) (lf 1071946878650187812) (lf 3449251) (lf 3449251))) (node (node (lf 3959808011) (lf 8855419026968287068190) (lf 3959808011) (lf 3959808011)) (node (lf 133605092909203) (lf 90162503909409) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153060609606975676) (lf 9076491716680959082510) (lf 1153060609606975676) (lf 1153060609606975676)) (node (lf 756694358199435294) (lf 9224416980828165046342) (lf 756694358199435294) (lf 756694358199435294)))) (node (node (node (lf 113260302041231) (lf 981894680869027912) (lf 113260302041231) (lf 113260302041231)) (node (lf 7986405415) (lf 8043618184630142189620) (lf 7986405415) (lf 7986405415)) (node (lf 6376087583) (lf 639585915219591176) (lf 6376087583) (lf 6376087583)) (node (lf 3408159) (lf 1107994367903711252) (lf 3408159) (lf 3408159))) (node (node (lf 50031738724379) (lf 7895909108658213191704) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 725162012505718792) (lf 12685107357) (lf 12685107357)) (node (lf 62129856700463) (lf 9076842994153359736840) (lf 62129856700463) (lf 62129856700463)) (node (lf 3391829) (lf 7748371185964799000602) (lf 3391829) (lf 3391829))) (node (node (lf 29140078370853) (lf 7600896313666168111132) (lf 29140078370853) (lf 29140078370853)) (node (lf 117661570236615) (lf 10804838420) (lf 117661570236615) (lf 117661570236615)) (node (lf 1144050661371822294) (lf 134148203773964) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 3408255) (lf 9076870031144286797860) (lf 3408255) (lf 3408255))) (node (node (lf 11879686309) (lf 8855337967672552390696) (lf 11879686309) (lf 11879686309)) (node (lf 1745106) (lf 141300532297766) (lf 1745106) (lf 1745106)) (node (lf 9445881521099197104318) (lf 891790796243107854) (lf 9445881521099197104318) (lf 9445881521099197104318)) (node (lf 1144003926154002462) (lf 9224480049914646020200) (lf 1144003926154002462) (lf 1144003926154002462))))) (node (node (node (node (lf 40134926016521) (lf 810743601377476654) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719401) (lf 7600878309163263246382) (lf 3288719401) (lf 3288719401)) (node (lf 135804653068439) (lf 135248588226628) (lf 135804653068439) (lf 135804653068439)) (node (lf 3318163) (lf 738672804676943892) (lf 3318163) (lf 3318163))) (node (node (lf 115459056910483) (lf 5829855753602429288464) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416639157) (lf 9150666024534118629430) (lf 12416639157) (lf 12416639157)) (node (lf 761945) (lf 1125974681820758024) (lf 761945) (lf 761945)) (node (lf 3162411) (lf 9002704744784033169430) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 7896017195049270280216) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 90162369667084) (lf 17114325175) (lf 17114325175)) (node (lf 1153054011731804336) (lf 4563566604) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 3260771) (lf 1125984577425801242) (lf 3260771) (lf 3260771))) (node (node (lf 26940786663461) (lf 7379454321087469649950) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 1157540563022135318) (lf 1695823) (lf 1695823)) (node (lf 2056315) (lf 693632409685622798) (lf 2056315) (lf 2056315)) (node (lf 734172511369134104) (lf 1098993765584617510) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 900812294652559497) (lf 963869287243235380) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686377) (lf 7600959373956556062766) (lf 16174686377) (lf 16174686377)) (node (lf 8120901657) (lf 1108000967859552338) (lf 8120901657) (lf 8120901657)) (node (lf 3293455) (lf 1098962979258581012) (lf 3293455) (lf 3293455))) (node (node (lf 87421443301523) (lf 9297870661063897497616) (lf 87421443301523) (lf 87421443301523)) (node (lf 516155) (lf 9298276008120105762874) (lf 516155) (lf 516155)) (node (lf 66528037642281) (lf 738665110243147784) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 1098960780235423766) (lf 3375425) (lf 3375425))) (node (node (lf 34636696870927) (lf 7379409283991684235292) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564861) (lf 137449758998540) (lf 1564861) (lf 1564861)) (node (lf 134706483601589) (lf 738675003700232204) (lf 134706483601589) (lf 134706483601589)) (node (lf 3539313) (lf 9224480007033692536858) (lf 3539313) (lf 3539313))) (node (node (lf 828759099802157192) (lf 7896026205547059920926) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436465169) (lf 891801247240732698) (lf 5436465169) (lf 5436465169)) (node (lf 1144052860663316666) (lf 8559964868217642598414) (lf 1144052860663316666) (lf 1144052860663316666)) (node (lf 711654507528044572) (lf 1108000964973576260) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 43433863553039) (lf 1144014369366499382) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987297813) (lf 9150566940944269787182) (lf 64324987297813) (lf 64324987297813)) (node (lf 16846119067) (lf 639585914816921608) (lf 16846119067) (lf 16846119067)) (node (lf 3424537) (lf 130849265991700) (lf 3424537) (lf 3424537))) (node (node (lf 84626873552489231146975240) (lf 9298140877041540218896) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 9372081014206750490710) (lf 1548349) (lf 1548349)) (node (lf 909419) (lf 1071931485487398920) (lf 909419) (lf 909419)) (node (lf 3293511) (lf 9002956946363166375958) (lf 3293511) (lf 3293511))) (node (node (lf 8191210140627843072142) (lf 6862972507520915324956) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 565315) (lf 1071934785297694734) (lf 565315) (lf 565315)) (node (lf 1684412239320891446) (lf 1125990074983677964) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3187075) (lf 7748524313849688014884) (lf 3187075) (lf 3187075))) (node (node (lf 1342104577880981514) (lf 9372026940224896368670) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1089990970819895442) (lf 891802896977936420) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 115457138711704186634747966) (lf 7305649321597894688782) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (node (lf 819744752982736926) (lf 9076897071433748742214) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 1187857) (lf 963883580894396494) (lf 1187857) (lf 1187857)) (node (lf 104465954168982) (lf 8043618185729653817398) (lf 104465954168982) (lf 104465954168982)) (node (lf 6375989279) (lf 639585916427550728) (lf 6375989279) (lf 6375989279)) (node (lf 3522847) (lf 1108000964973576212) (lf 3522847) (lf 3522847))) (node (node (lf 50031738707979) (lf 6198817661073102192664) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091061) (lf 74769341095944) (lf 16980091061) (lf 16980091061)) (node (lf 13503584177088541343790) (lf 9224479997138087886856) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3490135) (lf 9076536759274302636058) (lf 3490135) (lf 3490135))) (node (node (lf 160532187676709) (lf 9150422815860589019164) (lf 160532187676709) (lf 160532187676709)) (node (lf 1646665) (lf 141301337702420) (lf 1646665) (lf 1646665)) (node (lf 1144050111280234678) (lf 1044943972181000204) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 3539327) (lf 9224480012531250675748) (lf 3539327) (lf 3539327))) (node (node (lf 3288719399) (lf 8855364989270316662824) (lf 3288719399) (lf 3288719399)) (node (lf 1761367) (lf 141302814277670) (lf 1761367) (lf 1761367)) (node (lf 1056893) (lf 1107963581578117134) (lf 1056893) (lf 1056893)) (lf 837761900606865448)))) (node (node (node (node (lf 92918464454789) (lf 927837191689322542) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288702993) (lf 9150404811357684154414) (lf 3288702993) (lf 3288702993)) (node (lf 1108007568553951382) (lf 945864784204152902) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3449251) (lf 945838390622994452) (lf 3449251) (lf 3449251))) (node (node (lf 46732801187861) (lf 8043465042451602014224) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622761) (lf 9372080996614564446262) (lf 12416622761) (lf 12416622761)) (node (lf 1056849) (lf 675614715459846152) (lf 1056849) (lf 1056849)) (node (lf 3309867) (lf 738672806824542230) (lf 3309867) (lf 3309867))) (node (node (lf 33537051025421) (lf 8043618169236979400728) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 8657600524) (lf 516153) (lf 516153)) (node (lf 16846348531) (lf 134148203380748) (lf 16846348531) (lf 16846348531)) (node (lf 3211625) (lf 9224263834251578359834) (lf 3211625) (lf 3211625))) (node (node (lf 26940786663433) (lf 8043555122140730982430) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929432590) (lf 1098966829831716886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727731871803) (lf 891790796242714638) (lf 68727731871803) (lf 68727731871803)) (node (lf 774708756306296856) (lf 1108016358136594470) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 1812062219) (lf 837769597188259894) (lf 1812062219) (lf 1812062219)) (node (lf 20535787572) (lf 9371846805035894243374) (lf 20535787572) (lf 20535787572)) (node (lf 67626072694811) (lf 1157555961688080488) (lf 67626072694811) (lf 67626072694811)) (node (lf 3457297) (lf 90164517175316) (lf 3457297) (lf 3457297))) (node (node (lf 118208171548823) (lf 8855220860888101011472) (lf 118208171548823) (lf 118208171548823)) (node (lf 483355) (lf 9150512912042392404040) (lf 483355) (lf 483355)) (node (lf 1621357445551554600) (lf 9076536749378697986056) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506497) (lf 945838390623371286) (lf 3506497) (lf 3506497))) (node (node (lf 86441664234464075638292494) (lf 8043492070646436053020) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105535) (lf 725164211931660302) (lf 2105535) (lf 2105535)) (node (lf 139104664330421) (lf 945840589646282764) (lf 139104664330421) (lf 139104664330421)) (node (lf 3342709) (lf 1044925280483065892) (lf 3342709) (lf 3342709))) (node (node (lf 1044936280432255112) (lf 7896044219945569435678) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1728595) (lf 1157552657918656538) (lf 1728595) (lf 1728595)) (node (lf 68727732084797) (lf 9224047654872394416142) (lf 68727732084797) (lf 68727732084797)) (node (lf 837755297094647836) (lf 1126030756914511940) (lf 837755297094647836) (lf 837755297094647836)))) (node (node (node (lf 9961448981879765196810) (lf 963872585778118714) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134153036562613) (lf 9298239972726016966702) (lf 134153036562613) (lf 134153036562613)) (node (lf 6241869853) (lf 74771354189832) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 108856349327380) (lf 3244315) (lf 3244315))) (node (node (lf 101715094462601) (lf 5829873772398985314328) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 9372081032898448162936) (lf 4094074925) (lf 4094074925)) (node (lf 1974445) (lf 8781541966586139164680) (lf 1974445) (lf 1974445)) (node (lf 3359055) (lf 9224416954439885979670) (lf 3359055) (lf 3359055))) (node (node (lf 270361) (lf 6862999529118679597084) (lf 270361) (lf 270361)) (node (lf 1459212463588810818) (lf 1125988427059118094) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 136905775538359) (lf 130849265991692) (lf 136905775538359) (lf 136905775538359)) (node (lf 3391869) (lf 9076689887159191650340) (lf 3391869) (lf 3391869))) (node (node (lf 1342130966965370890) (lf 9150368779262130241576) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 51132995625029) (lf 1098968476816801825) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578889967) (lf 9224110705267177717774) (lf 140204578889967) (lf 140204578889967)) (node (lf 927831144039825438) (lf 9003056058540317540434) (lf 927831144039825438) (lf 927831144039825438)))) (node (node (node (lf 26939175854089) (lf 963886879429279828) (lf 26939175854089) (lf 26939175854089)) (node (lf 135252682399894) (lf 9150485880549023481910) (lf 135252682399894) (lf 135252682399894)) (node (lf 17114587355) (lf 8781289765007005958152) (lf 17114587355) (lf 17114587355)) (node (lf 3326245) (lf 1099009158747635732) (lf 3326245) (lf 3326245))) (node (node (lf 10404369013426501148682) (lf 6862900447727854010392) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341791) (lf 1044909887320236040) (lf 4228341791) (lf 4228341791)) (node (lf 132507191861423) (lf 78067875823628) (lf 132507191861423) (lf 132507191861423)) (node (lf 3539291) (lf 945840589646381082) (lf 3539291) (lf 3539291))) (node (node (lf 99517413499013) (lf 8043708243428550230044) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 134151224066068) (lf 40136939708425) (lf 40136939708425)) (node (lf 113643749955258445950943288) (lf 1126008766681628684) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 734170311808974864) (lf 130849266237478) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 7449468967) (lf 9372026945722454507560) (lf 7449468967) (lf 7449468967)) (node (lf 65426781003799) (lf 135250735710246) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105597) (lf 9224263827654508593166) (lf 2105597) (lf 2105597)) (lf 963862690173468712))))))
set_option maxRecDepth 524288 in
private def p28631 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a6454f85f306a60d1c53589e70526089486783cb0b0a1d2c3a6861d0c3e1d7c397851309321724174896a879717f43008a9d10aa0d4c1a68429085e10cc21b8a93151e2a0448d83cb01ca009400550cf8bfe17f43008a9d153e149c29483f5151d431e1a98351011d4316367867f02ed42ee33e86cd8e021b32535c6030bfe138c2fe8601153a2a7c42a834d068e0cfc85d84b10a46420c535852b18a6431253dc5fd10aa431c53d90bb8a3a12c253dd0c70bfa180c54c8601153a12dc4f385ff153e21541a684e3210629ac29584b12176148c6298a7aa197139410750c78c0617fc86384e30bfa180c54c8601153a12dc4f3834d068e432c866c17904c91976312865ca19717f43008a9d0bfe2a7c535852b186a0fb46098a8f21930f8c5c050c78c0617fc27183ef0bfa180454e8603153212dc4f385ff069a0d1c2a4817904b543161668a7aa18703bc2cf8bcc98a70b0462950c186ba1b1625686c5217f1d5c38850bd86a60d1c096496b825a25aa85dc347067e148c16646e9878e184600186e90e4e184285cc147021d18a600d86810eae18a282ed05503251a2e345905d06d142de1369058a16b103c1ba50b3812a002a858c25702ed42be0f089caa15b17f424484a8a15713142ca4955a1560b7416d8954a15725441738978a1530cfc252815482030404005412982ca04a2853c4a30bb24234381476b8ed61db43ae50a58692428e19c8208a143146c258509f963a2c841aa509d8a3e09ea84dc6b90669400e26b89cb895a400c0ed49a59396015c02a89a49397272c0298a36a11f423c19a509982d606da84bc5190ae142561368e5aa127147c2b750918c4a1c3a385c61f0e991bbe3b086ee8c47188c38584a2a11f1adc846c76d0ed519363ac864ca1171b9c32fc7430cbd42262648594a10f08c4179817903e51ac63a786b0a10b147c258508382f20bcc12e5081861a0b2a83fc7270d39038e0b380e28d0b018c342907d8e8618d22eec5f508e2177283dc5df0aed41e62fa84750bb941de2fa85dca0eb0cd439887330d7941ce3a1875a8de71db437950718e561b7e3b686dea0df41540c747138e2612b2327c7270c9d41b62528353067e042422c809302a541ae1a983510115182e30185fd06a20cfc30585030a0a41a61d58208a0cf415c1b346d78e021b5a832c04103fa077a350d0390d01186e30d86a0a0c7185434f50618c361a2a82fc68b06d6417630d86d88c671d64319505b881e033a82cd04b0325411e1379047207d415e36b87010d11184e355861320a718440014a978c06180425c84bb152d1b4e36987590dc9182e2ff85fd068e0cfc30582cb0b6d406e1b086078d8a181c302c6050005406636287570d493fe61f88a8e951b30c41ad8c4b0c0217f41f68c0f07c20f0c546854d151d19fe30d867e98a3135c8054c2983e6138a1e2c35b07891a5e0bb90390d2d308626b8ff88dc740a43714bc980764062558c34d068e097a548c003203605da322c7570c8903f601d811901f92a1627984ed15092a1e13783fb20a12a0e1ad852b0a5208fc42b83c494471c0437546838d0612b2424c35b0a5e1c5e25683c50d071c5c30bc7270dd1182e22884a50c0618042ff85fd069a0cfc829851b0a3e16bc13c8a23177630ec6188c3504de2a1c20d8c2110920e4c541857b185e132c2668377032a064434186890c16185c35386d7047a0da4295854d153d2a1e61d826f18620cfc1a6827906a22a1c1d28211169e080c15f8a12950f30ec137833f069a09e4301860106e20ddc6058357150615ec61784cd032a064434086830eae182c36286a706be14b411e4a838c0618042fe8a9d152e13ac5434a23867e0d3413c84391562288c5e28c4b07262f2462886030bfa129420d8c2907f62a4454984eb15052f2654d82bf20a12a6e1fb837494472ac41ad833f069a09e45e484391536184c3658a2306b6303c1f08360944710e41a8833f0416288a54dc35b0c0217fc35586e9047a2a6c1e24a2386b618042fe84d703fe12b45118a1f0e2e153430986e9078d2f266268bc909ae0afc8185055895a1a0c3ac8712956309bc5e482bf04de3144626835b0872180c30085fd20aa0f1437486eb0c26185c38b86ad047e415c55c8ab109ce12b282bc6030bfe17f429584ad1576139c559505587ca2e12829c5ff0bfa0d1c19f82cb0b6541461ad83c70482215e37587010d5921461018192909318042fe835b10a2215c424854d1875413e1378ba8a09b09bc818c4ad2062090254dc52d0a5e2a6a825c6830c161a9c120504982320292823c193208b3ff43535043847a1a9c820c60b0d0606425d4c26d175140fe1378240a07b1c5c256503b8d4a40e63ab8678a06f40d481884aca06b094411f462d8eae18b2819c253095a08fc818c717205f1c9c355460d8e861832816c55314c940ae3068002a0531d5c36250278c0217f4206856ea04b0afc1205023832640468088682a04312b438c86158c2e1854001501f82ea4076001901b8cf21d5c30250198232013a80bc04303bd40561b590138da6404630586098c12000a807c713201b1d64369500b895a400c0ef469b8e861a6a307c60f20131c542565007881e0f627fccff9200b12b4801c69b0e861c52800c1931fff1a647fec7590d053fee02181ff09ae077a7fcc04303fe077a7fbc1ff187d) (q (ReplayFast.packedGroup 6 0x17fc2fe860315ba0ba4232860115b60d4c1a6807d01ce01fc008813d159e04fc217815d052a026c06e8667024501fe30185fd00fe04f4567407f8bfa18043018adb06a20d3403d80a701c6249c14a843706a6023c46d85ff15ba05742f98529013601fc30e86550e9603742c2801509660e44561413d8bfa180c03e813d15b2114c1f7413d8c0617f409e846915a601ec05384a508d62b3419f835308de275c0ab83a5083a0efc2ff8add08ca01f4073849300a2019c46d806b14c208641e486270df211142cb8439012a045c089834705990f2603d80a70bfe17f43018add05d211940ae834d0c72199404281230022034c0718926827b17fc2fe860315ba04f455a859f079104f609e8347067e0b321e4c07d01ce17fc2fe860315ba0ba4232860115b617cc1a6834708861be4313875d0b8a149c295825f14e504f621c807b014e17fc2fe8603094a0d4c1a6833f0b62147c291827b083e0f2c56980ad027d01f603d80a70c0617fc2fe84a506a60d3419f815313ae01f456c80ed0922249c05483cb027a2f3484e85b0827b17fc2fe860315ba0d1c19f85970b3e43e203ec07b014e17f43018353069a04fc2fe860300fa04f4567809b16d101f62fe8603067e129403d80a706a6054c4eb8347026a03ac55a83c9159e1244493809b00fa165c168449180f6029c87843c98bfa180c03d80a706a60d3409e813f81c2249a09ec5fd0c060cfc252807b014e0d4c0a989d7111e02ac0548ad307960f2420f856b096102de17484650b8a29ac2c0407d8bfe17f43018add05d211940ae860115b617cc1a983510a5210bc2e2875f0c3a195438284a307262b341db83b311b62b0c04790cf005200444ff89270526037203dc07b0c3a1d7c2ff85fd0c062b74232860115b617cc03e80b70a4e2ac205bc6030bfa01ec30e875f0bfe2b7417484650be6172203fc5fd0c061d7c2ff8add05d211943008adb0be614a42e4407d92d629ca03dc5fd0c0605743008adb0be60d4c1a886550e9601ec4938437052a036c06c80110136023c56788db002a2b0c1c883f50a4e12cc2c2407b86a60d34070874b0bfa18043018adb0be60d4c1a8807f15a610a403d88db011e04fc013802913fe134c1498b2f16f6160c08c807c80f717f4300860315b601fc569807b052602dc4ff407b8bfa180c03d8a7300fe2b4c2fe86030be61d2c3008adb08520d4c1a6834701ca04f400690ff04ca149c2c2413d869a17f4300860315b610a444785f3068e002c880825f0a4e160205bc353069a03942fe86010c062b6c21487050bfe2b74232815d111e17cc016802315860eec251847313ae02dc005407f8bfa180c35c85ff15ba0ba40ae860115b617cc05f80c113ae0f2c1448303066a17f4301807b14e619bc0ae860115b60d4c1a8834d01ca01fc24888db004e022c09f84d300a22dec59781190279124630185fd0446087c4ff9087141101fe30185fd005200b446d822313fd01ee35c866f0caa17fc2fe860315ba0ba40ae860115b617cc1a98351051e43844939103092210a42198ad3158643c405f80c113ae0f2c1818335028a014404588db00fe180c2fe834d0642088c03d89ff028a00b44eb80bf01c501fe2fe86030c022b6c8818433158610a456984910caa4384493828f0d7219bc2ff8add05d205742f98b13017e03044eb83cb06060cd40a2822300fe27fc0168aeaa20717f4301860115b619548708927051e17fc56e852b0e96223c2f98353069a16042c280e501c243fc880800a827f009c01489f480fb1c1433785ff0bfa180c56e846502ba180456d85f306a60d442a883cb017a275c23984a3027e014403e808b11b544062fe86010c062b6c05d80b915a615441e550ff804a008c4fa50e1851e057421b809901b1425e0af90e08d4718042fe909683db0cd435c861d0d4607b235dc33501b61aec32bc74f0cad43f612d8548a1f71aec19a50f9859e2ad287bc15f01ba021c87ac6570e9e18f2879c20117f51ace3b686b2a1e30d4c1a680e0a1df0a542c080dd21db1d4c32dc70d0cb543ae8748bef06fa3fde7fb8bf697df2fbc0ff8c26a1d3303c0ff8beaa1cf0ba4092496b8a5625aa86ac6030bfe138a4fac6030bfa27d425a90d493eb180c2fe89f515854396251863f8cae1d3c38346218c4218fa871c72b0cdb1db433650e181ba199c09250df8ab21a9c3a0c7590e81437630085ff0bfa14642b785710a860fdc13382430786436e42b823ca1b309c41e550d78c0217f41a6833f04ee09e428c84190add435625d89fe830f05ac0c349f5896e27d2869c9290aa224925d4cba91801434685d81748c871894321500fa01e12b22a4c6010bfe150c2a4851d07dd433e1a983510056023a7fcc26f07952a7e36283608e231c4425646678cce1d8432a47318c421cc254ec43715252a663018601099a00b42654a8f86a20d340dc81bf1503003400546958c4a1a5253dc0910015246e81486d0879717f43008a9d0796246c21783ef151d279e11383bd0a2525ae17185c892370f2c2fe8353068e3fe44b58a7b0bfa180454e8603153217fc54f85f306a60d3423282e90b922a4c3af832d05260a5430e89e712361cb40728513005a0ee45404ff98bfa180454e85ff153e149c2948ff895270ba423285850b9229ae3a5861f8ec21d7a1e5c6030bfe29ec2fe8601153a) (ReplayFast.packedGroup 6 0x17be2fe85ee8bdb17f42f645eb8bfa17aa2f4c5fd0bd1173e2ff85ce8e9705a43a5468b82ce1a2a347c74f0d1d261612086ab03b91b0619a84a321221b0235bc6b706691b0e19a86c30d811d6e12081df0d5741fc3554715828e01ba375c091028e0452109c4ad20621c6438a87010e861bac3ad8985078d0836106833b0425269e26a89a689e30d6433b44e984ce090203dc4f109d201ea085c395021601d22d3c4d50ba6169a53cc26f189929d680686a68d0b1a140c94367a0260d9a31bc7010c6d291e200836a947717fc2fe8a27148e291450b859b13ef28ec601460d807e183225bc60313ee29d425d84b7157929d63018601159612e455f4a7388a60e52538c52914a128261ac836b0aae1b543a2c7270e89279622289e486a70d4c252833f02aa02440ab49fd88ae182a4eec60113b927de301860113ed277e802906493bb277450489df096a276a4f6c9fd096a27b2535c1fd21e5294e1ac836693c30d641ab8c068cf305dc25690bf0cf1264619f834d04f227ec52989e11321280e5018b6092f725ec4ae85ff079625ec2cd8a94931b0d644c648d18c0617f44684a6186b2419c0c9460f8eae19e40b945a78b4e183c3ad4683887e1a0a4eec6030c02277252acbfb04da2e72529cc031892278451dc26d175928de2cd905894370ff44ff49fba09e2e441388ba893eb18042fe807b13ea27ec25c8ac4941312dc25c8a3a93bb29744ee84bb1471280e19f834d04f22d645a48b5d0ba63fe24c8c991188928060488147019d27fe1ac901493cb180c30085fd144e28d45188a2f1426153c2758c4c8d071a0c1e349e18c0618044f08a9714fa12dc53f49e3805601ba4f0c6030c02278c4f284b513c127e682a819093ef27dc4fc84b513d527ee30085fd13ea28024ebc26d2061269e2e984f88ea318042fe8750932330fc5cc85d321b11d463a889910a9e153450d49918bfa18043a883cb0aa229524c7c14700e91c963ac8724931b417c0c9471b8e3612b24c2c5530b4d25ee2ff83cb14ee166453c495d8b46167c0be4947a15e138a45fc4eb117e01544d3492989e613bc03d48d1946e2b042768abc8c6b2694468460d8262018c001860d0c69249e0ae809b05220372492c015043e012487b48db85f204b23afc5fb044a12e428942338466022a3a8ca1f205a294a3a6cfff03b11d2e11c808c8a2317ec28846b98a7e173a351c5ff054614ec2c8412d82ca04b2348c2e90b8d1a2e060829b01c1190624184a8824b05741728049024918fe2fb84610a5e1722312c295086e128c31f80d882fb17fc2fe90bd132205f42ff85fd069a0d1c1fa8ad10c82027c31246418bfe17f40be83f515a2180456f834d068e19045c046778d160642320c52d0c4b097c53a45498a42409a219c09b08c6425a1e6c70d0c810a4e11383bd010505f60be84b30a4e17fc2fe860115be180c2f98293079a24ac14a84370b0a1d343a7872f0866433c2664433896601ec2ff85fd0be6279c46e43cd82fa2a64149812b07190a4e300817d0c06132a0bec353068e04b42fe85ff0a9229d43008adf112601ec1a98351069a0a4c072839112562b1c25a8b7b0c4a2c0c00c80d314062e640e0809302fa002a149c5fd0bfe180456f807b052612d42198ac685270a4c2ff85fd1322189444983cd012a2a3a149c5ff0bfa180456f852705260a5421b85f30b0a1d4439986910022152453a807b069a0d1c5018225035605b412d4293852610ce095838a85270d4c1a685fd0bfe24ac07085270c022b7c03d85f3158e0ee425a84330c4a024c33b8a03044a0a4c2c2874d0e9e1cbc28946778bfa17fc49588930046002a312c5ff0bfa0fbc3128ad08a93090c2a4462596f630341f18c2e8c3b119487386b90b9105fe20780c88257435409585270c0217fc2fe85f3094a0d4c1a8834d068e07cc0b5812d02fe002c048809511b6038433b88f5125224ac23282e90b921d7c30e874b124e0f2c3518289083e249431284290b01249e095834706a207cc0b5817f001602444a348db82560d1c1a881f302d605fc0058095012218042ff834d067e2e5c1ad892704ce1a8c8278b908cef0d1c1a881f3025605ac0bf800b0122025446d8353025a149c03d86010bfe17f42f984a5128e0f2c35180ad083e2b5c56a89850cee026425b8a71210e27ea4a3c34706a207cc0b5834d067e199413d48db8c0217fc1a6833f16ca2ddc1ad88db124f0f2c13d851921ba0f6c2a048db84ce09c43518b848d731d9c335c70d0cd519de14a8a9c8ccf0d5c86046658a3212c232ac6030c021332312c6010bfa434a0bfc17f0a9104ae0958347067e0b2a09fc13f131a25ec07a8946827f04fc4e480ed155d0f365978bbf02322dea095c6010bfe17f4252812b0c4a1164222851d10d216d42a18541079a002c0bf90d48c4b17fc2fe851b0b6516d61a383510c4904ae2da812a8c4b07cc86a45b58bfe17f428d85b482570d1c1a9812b0bfa0d4419f8625088a2abc313808b2152233c4e480ed168201540298aa500fe0e8c1074627874a0e52312c5fd12f6111615f844489a717fc2fe85b68923189433b444585822f321e4d0750a2504fe07780eb13a904f60bc854880ff17f403f895c82470b140ee407f8bfe17f45338a5b218628d203ecbf704de311203dc6030bfa0d4c1a3807b025a263a03dc07b014e))) (q (q (ReplayFast.packedGroup 6 0x185c28d8a8c94b7152428f85191862313c62583e114b30d8436786cb0d5e185c120895d078929562ea804d17f6099c30085fd14f2295420c8574947f215c1e24a398c0217fc2fe8a5b14ae29644fac59b150527861a6833f04f5272e820867a928f40440c848d1840207fc5a4470f83fe272a368c7310ee51b2630185ff06a20d1c0b58c28898324a430186010bfa29742758a64896f0fdc5e6404d9642251c1c585d50c0617fc27181e10982013436884d7096e43ac5938b2e896f277449484b6809b0e2c4f08c0f184e30fc599803d06fa0d744ee89f5096e1b243668475061218bc256804d09b20edc02b85db073a1b843b944c183c21302368c6030bfa23444948a3909d628fa260c19513c213045998b1909ae439a260c1950c0217f43688c0f184e30fc5fd837d06ba1b1c8068ffd0e1e0da40c884c107ee099c2a8857518991b460ca86d117ee135c7fb8b608da30654368892900f62c9e4f08b2697df00f40ed4b27807a272a590c6030c0217fc1a883470996138c266838d036607ca4a3c5d513c2251c6078c27187e2ccc1be803d0c0d251e30185ff09c6175488481e1032a0e5c4a386d193c21b445938bef007a400a368c6d121d60df426b8b2117d62d8601e8b61031d1b4652986d10db240a4830910f06ba43a2887c18f06ba2faa4a3c9e10baa251a884c5d5072e44246078c27187e44361be8c06a217246c52951098baa27841cb9109128f3fdc26b8b2f007a180c2ff8946a2130e2c2ea89dd21d643a45f78c0794a6301c36850c186fa43022eac6030bfa14122bec227077a0ba4232815d0ece1cd42e385c90a1e144c2be85d50669441e14e859282ab0c640aa5105805a0a94072510386ee133a800d0011ff5440618990ff853609e287cc07500de43ce116808e8aaf15e42ab50f187f60daa877ca7504792da615f8b68a1cf07fc837509b8c3e426a870c62f205543761378190a1b709cc0c850d987ee43561ed83d487a30fdc1ed83d0a1a7115404a8c0c95b3078456c50c3872e0daa85fc271048103ee829866101f52cae5958b2906a942be5dd8bb906a93d460f08f51030942ae1f08532a15309bc11e509d83b607840c29091832a063a844c41b0191421e1f08e58a107061c0c2824303c208f435581daa0ff090c0c3507584de0644601c1951806061a5d4c3ff1751419e1fd8368a0bf0f0c1bb83f706e5413e1fb836aa04b09c4812503b8d9a0d8280cd019047d40b680e8172a04f116c1b05015853a1642809c1dd04ff1aac11f427d84fe0ce413e5005857e40fa7a8c19520dd39261be835c9c7f09c48184449889212a2622d0391721303629183d8980f40a41ae46078c0e0d72601c24304792f3636b8368977f3c4c1f28e2c975b0f941e146378c6e1a7a589c27116252ea613980b4973b0a543604b91833605ca25ec57b09792e06139819296f7193405a4b6984de1d6a5b2c67506692d867ff81da96bb07f40c94b5988720f1a5a0c2ab0dd52c4e128823c96070a6c0644aeb833641ba56ec1fd03b52b6e1be836895b306540c24ad78af614c24b5c96b09591b4e36983c295ab1854356823c95a30b1c5684ad384a608f2568c2c906a92b3e2d484b0959b0bec0964acb8e121a92563c243047d2b161f083e51c7d2b0e7a883e31c912b060ca8172957f093c54c4abd87ca094c55ad0db07852ac60fa850d0a0d2abe1f188be954b01e4815862f00992a761288a99847a2a5e81d8176952b0afc549c23f03ba2a3e12181e1031129fe38987410aad25ae51183c2924f1824492d00d06d122fe1e1876d8dc60d823b0c16b214115562e885548eb30d6c81047578a1e1d3e39887048e8708ec0bb473b8776249239cc4f3117d02de2fb80b68c4b057c312461d82ba1872399c5f715251c9e2fc90ee886710c4219471f8862249a348c5f70d211c762fc896a8e1b18048554701853209da37ec60121110d861ab83608b0b17e42c245838bf2160a2bfc5f90afd17662fa85d88bb717d42ed45d78bea175a1afc35706bd0d761ab835c8b0317e42c045c38bee170a1b4c35906d1021e0b080868107058404145138bf6144a06ec15f01b903660af80d881af057c06b40db82be036a2e2c5f70b8917262fb85c88b8317dc2e045c78bee171a287c5fb0a1d1bde38686fc8dbb1c3437b46b58e1a1b7233ac70d0ce9000e35a80028d5f1ad435746518d6a1942325c6b50c95198e38086628c931c0432446318e0218c2315c7010c551b8639986e08deb1d3c37a46db8e9e1b6a37dc7610df51be63b686f88e331c9c39d46618e4e1982323c7270c8d18be3a1862e8e1f1d6438f47098eae1ce2383c7570e3912b638c84ac89471c3c25147058e12128a381c70709451afe38284a28d7b1c0c25143358d7e0cd230cc6bd0669000e30c800287870d6c1e143c786b60f1a0a0c15b0281050e0ad8142810b0584042436b86b20daa0a2c15b02891d7e1dc875e8d7317fc35c423382d208ca31fc2e30c7d0a4e0b0829293cf17ec4f34a7d853e420a047c169011d02260b48088811b05a4046408b82d2022a093c165024d055e0b1815682a7058c0a945178c06145a072c16701c903860b380e08b2b18042ca45f18bfa17c22c9c6010b25164630085908b1f18042c7418582d606120c0c16b0301060e0b58182831305ac0c4415182c605420aac16302a9) (ReplayFast.packedGroup 6 0x7be0f881ef05a529761e186e306bd296e2e585b294af0ff41e14a5586fe301a528c22d00d2022a527c3e11465293623d82d4835f00340d78184949700340d7818694930e0c1ae42f3830a0bcc0c34a4586fe0d72521c47d09060f62520c37d06bd28fe2288c0c9417282c8834a3d85de04140944a3b84620bb41694a3987d20d7a51bcbb102322dba519ca2106c128a637683c2944b01040014a218dc60f1250fc377006d2876166810c9433066c0c78c450d0119de1ac8676942f13fc1178516942b121c0a84651816a0dac32886d88aeb13642ba4a1384da251a508c50300d21412507d0151417157c2584a038126104429083d48dfb0a9c37e49fd813210ac06c40bd817a03824fdc485062e15b42f649d385520392320c41906e9112628a8506809b013422444a9809a2b421aac04d0c810b5602684a885a701341aa426385a60cdc16a426184c60d0413046558caa274a4fbc0ed12f127d601c861493cb2b640ec49e1946628d42cc8a2c8e7b14cc1e28a230e792776357823e933f43441af499d832a061a4c8c357204125ee23c830b214d257618585da92b3094c300492f84ce0fdc55e4929a11a176a468c09508aa043a45ec92f133e03bc4ce48498346063a3a8c2c503bd19de20082730ced1ce6136823c8da7186c0ee46c9a03a2e42350c41904f1195655680eb131518de31980608c070f841af4601a07a40bc11e45ff8d9a0d7a2fec04100c117ce1ac90208bab18dc03145b5937e26d405688fe8b5f40a41b0457d8b3227222bac2c1206115ae1388a7e8a93152c2ec45258e121c42273c26f1319134e0ce818e8983418c5f744a584ae05d2222ca3f047d10b60ce81730d42063a1a9c51b0a850d460ca907e867f1b44287404d867e01321a6c6d306d50cfe30185fd06a20cfc10590690a050d1e26b8bee82fb43141ae404d809a1b24258413d89aa4082095c203031d042e01f8614816f1b141af407f905613ac413407d82d612c203dc1ff03250136026807b0baa43a2026c07b009a18042fe807d02fa299403f85490a3202da03fc07b183201f403d807e816f304c1f68a7080ff2fac1a6833f04f23fe203ec07b14aa180c30085ff069a0cfc03f851b0a46147c13c8beb18320fb4609826f00fa287c2948a2080ff01ec026834d067e01fc13390d709ce09e42a48375183a2fac6058c13072628e44ae905880ff01ec026807f0216106405b8c1c821701ec30085fd0ea215d460c40b794aa01ec2e98c1880ff01ec52a85ff0c06013430085fd00fe152428c8575016e04ac4fb813d14be042c52e413d93ee180c30085ff09d604f45318a4506da132c51e84b517ee09b45cc413d89d618042cc810b14ae0e4c521412b974209b45fe410b8b3227d45cb826d17e502de30186010bfe287c50e8a2109d6285c1b684cb142a12d46248c2f188216644fa407f8bfe27ec510807f0ba6307203fc9fb18aa28dc600407d951613b450c407b80fa180c2ff804d0c0217f42f98347067e042c03d85970a460fb403f8393074a16dc83582cb01ce04b405b8a51149629345278959149222f422f857d08da1bdc22140b7816e432461a40b787c20fa45bb407f80f6148c085807d14aa01fc2d7839480ff0fb409584d308ae01fc05b8a2680ff01fc1f082bf177504ae30185fd14a2292c2758a4080ff0afc5e2407b8b6a042c2ff860300fa295427184af009a17542fe84a5068e0cfc166865514fa04f40bd906b0a4a152c2a483ed085a01fc1ba856b0832055c51d8929098210e405b8c5300f605f42958a1080f701ec30185ff0e7213ac5a78a5f1092283a05bc6030bfa04ac51a407f868e0cfc16686010bfe0e4c00590bd06a6044403f8445145a282c5148a331462255c147852d085e166405b442d868e0cfc16686030c0217fc252837306e215ac20c839302ae42f40888445144a282c5148a2f146628c44ab8a13050614b421684b50e651496257852511a20dcc1e7800a91a30d1c19f82cd069a09e4468839306da002c3a8809318aa27ec4bd48d1868e0cfc1668a7313c919561a3833f0b6a0b34085807d009a17541a6865513ba14944c888d093bb27841b9837113ba15ac20c839317ee31245cc826d12f527861a6834713230e44006825f030d24a61b6839491a30dcc20789908c171a24366835c89cf15ac4f0840f0a49042e026810b027a234452a413d874a01c4867837082172954494807d0bfe01342ea85fd0caa04f4291851f14d6139c4fe860b0b6e23441d2810a89cf0fb43008bf718022ff45f98b490af60f841d28ac8827b17fc30184e306a20d1c09e81f2879700e4552413d94aa12bc02688d1074a01c403a8395218e41b4540412b89d628ba03ec5190a3a146c52a804d00fa30ec61e85d3025501f603e834d068e43f203ec5ff0c06146428e851b14aa138c02685d500fa04ac09e837507ee2abc5c485d3170904f686b8347067e0b341d28a0314d604f44ee836d0ea231545c283ef05820f8c514407d86ae078403e8347067e0b3430185ff21ae0f2c52d8a13143a2884273859b0e362ce430d8bee94b70f2c3018a6b150a0e945014a5989ce12b203ec07d027a19524c2c2c1007a261252ac5d5009a303c52a8bfb06ae0d3419f8a5b189a09e452c8c310a46313c16084d9209929666078a5907c62df252cc3bf181e0d8452c86cb189e)) (q (ReplayFast.packedGroup 6 0xf40b1816502220acc6008bc317660d5c38781e103d22ebc0b585a917822fbc36683610d730fa45b345a98a2a12c427185a90d72140a387c16302ca04441598bb306ae2ec460085bf178214541ca86b997620d2c1a7833d07562cfc104850503fa177c2c884cd099606541bb860b031d16fe26b870e8ad3402434d8adc8567235c0b1816502220acc5e588d30ad2058c0b2811102d20b044e088cb00a6312c59f83ab154515a61608a2c85670d142b485cf056515a60b1816502222f2c4698569094e0cf4407857b8cca17b22b4c57b11b90ace0b1816502222f2c2538169067a059c15986b90bda0b0445685bf00fa159c2b480cd119223140578b8a8b7f2f0c1a58169068a2ebc12e825111810ace46b88d302c605940888bcb094e05a419e82b30bda16fc46388d9167d231e46e8ae30962156c46348dd8582206a463c2c109ca058c0ac816502ce268c488895708de015422f8a2709f6231a2dfc16302ca04445e1834b068a16fc03e8baf11ba2cfc029825d058209444d548dd82c605a446cc3ab00e516fe0b181670ace15a406682c1171616d48358053167d15ee0b48163176201b40fe8b3e856713942bd816302ca04445e18ae30696236415985950577145428242b38432058c0ac81670b7e0aec159859f1256276456f846f00a623740a145bf8432058c0ac81671392248c55d8ab908de014c18381430b7e237614a8b648af7058c0b2811117860d2c2e885a308da16644f089c70612014c0a186750eea41dc2a585910af5235e469816302ca04445e584a7068a0cf42f7880f0b9e235a46cc9e10b3e299a46bc16302ca04445e082c113c207fc5d8457b82c605940888bc115c605640b38aad12f2248455b845f0af610dc5de87570a2a2aca469c34f067a082c1a7833d0412233e1d58394919b089c28748c7945e28c421b8757844e0ef43ab48c3886e2e7244fc5d30ab1203e0b1816502222f2c35c889f1186231c16084d9007a077434d807d068a0d3c0f9880f2011231e0b1816502222c52461c16302ca04445e582c10d722c540b2889f00921ef4258489f82c6059408885190a3a0b0444f833d068a0d2c1a790af02ca2c545d9804907de2d9c1f18970913f058c0b28111178e136458a898504de2ec235cc16302ca04445e586b902d2058c0b2811102ce0b0444e88a32006230235cc34502c605940888bcb02d2227c46681670d720b0444e88a3202a231a44fc16302ca04445e58169068a059c452889f119623642cd88d711861ae480a88d29187059c0b4889f02ca22940b181112006230a466c8cd0b3e166446748cd919a168c46e506b82d2058c0fa806ca0d311742cf8442a0c706cc0c2504187f60d324eac3fb09cd15f62be859f0b3627522bec57d1381312e0fa816902c60e5c625501581362d9a625c0731895400e04c8b669897015c59f495d82ca058c0b388df0f6a10ac21b893d183a250a149c65d0c86312a09dc47912b9047609d83bd044e1b0419a811d02420f3432d82930262036209dc22702750af61138437052a0ba4801813b827604e409a8335079a196c15e500385d211941de8227086e0a5436084a3026e04cc3218293023218927fcc86102c627040b2830b060604fc6298a769fef196c1e6843518993076253834b067a158460e859098ab04fc629c4a7067a158c60e9014989f0d3c19e820a989b00541dd8c4b81ba04640434c4980220e3a622c53d13011c0e38186f5080531060b1816501ea03bc2cf8944987f05a40b188ad044e270a61ec16302ca2714076897693ef058c0b289f6931705a40b188ad077a0edc4e184fb137526260b1816502ce23a407688fe857b0a4c08c80d8856b05a40ac816502ce25cc4c58989114a23c44c382b5057a17dc14a8227077a1b0c39b850e93a3262407589d0987702a41438b65028930d60b181650b3227de4fb89c6986307fc5b44ac587f62eb252ec37106ea0ddc1fb8a5c95872b145614c2f8c220f12614c1e902e52b760208adc97eb057c0ad83fd0161012e0ae8161007a012a57fc2a101c92bde5fa8aff033a2bda5fac19b034a2fd2613c20109ae13d25f1c25117c5307685085ec98330314243815298270a8c29e8594981f00fc0014c0d8086000a605c51f0b7517562ea81de9803146c2e585b897fb147403e4bfba0a6191c81780a501de08fa5fbc00521712fce24685ec97df135c2564beb86aa30325e6c3e307892a7e1ab8a9e8e2f0d6c38b4bc587262e624a7c20b00d924360b28167121a026c4a74bbb961e00e459d46a18696058c19e8167018e1a840644ba18bbe140a5ccc16902c601bc5864b7987c62de25cbc2ab047d2e4601e8b1097130ffc8284b0d807a01045864b8587fa09b48284b7d86ee06542684b7782d2058c0374b61a0ae294a5a7c16902c60e940374b49969a114c59f4b3986ee00c2599c34b068a0d3c19e8b2b08a62c5254bca97047d05fe0b18167012605fa597c5870a852c9e0b4816300d92c861a58345069e0cf459583e316392c6623c830b02852b4617485c48bff17fc3564ac98c260902552d02920720d7c04e8174951b0e5c0374a8b882209e21c1c38306fa2bea542c43f078d2a0e0a38091025a0432540c38906e129fe119802e94f30a5c0c34a7186fa294a535c295086e036c87a808494cb0a542c04a63891a055a52fc43f0789) (ReplayFast.packedGroup 6 0xec40bf83ee8277020c0b28163127e05a4452805512fe014c4ad82b3056a04fc0bc817112e6139427f813b067e231a15ac16502c6020c49f8169114a0ad44bf82bd00a6256c2808c4e857b020c0b282b512fe19540928163091e25cc16e85f702e224fc17f816711e205a445287c902b230ec4b48c530d720a5430c83350c4219d4042814500220054055897d13060db41c642b582ca020c32a812502c6123c4b982dd0bee05c449f82ff02ce23c40b488a50f92056402a8c3b12d2314c35c82950c3218843708085002200544be838d06c60e6a0bcc165010625cc16282b2824b059404189730caa0b742fb817102c624fc17f816711e205a445287c9056605640bc859b027e04944bf805508ee30ec461896918a61ae2092c597094e0cf40b181650566195404189730b3604fc2f685ef09ca1f2409282b50433156c258417982ca020c4b982dd0bee05c40b1893f05fe059c47887c905660d2c0ac85c70eba1d9c3b4908d0d860a1c14a828d12d21ae44b18c53027e11e42ec86230a9610c4622859082e30594041897302c624fc17f816711e205a445287c90566056424f8499077a0edc463897f09be136c32a8955024a171c3b486c305220a1c14a894d12d21ae42628a0a824b0acc253816302ca0cf42cb859b024304fc27d85ee823f17bc2f8811d8a3e16e2041c2b3057e020a08dc3450d4614ec60585ce81d32b3c2dc408385660d2c0b4816302b2059419e816710c2270448f88cb01d2046c08f81250d7217e421b8171180215ec09f830b08f2047455481790966020c5518a17145a199410c8053187609e42d4408382b20acc0b189c102d2232c0b3891f024a1ae42fc8437023e03a40b2817110c230042bd813f06160474554847902360edc02a8083043e281c26e865508ca188c3b385c88107186436086210242020a0b8c167123e049435c84370bf2047c07481691196058c4e08861056605640b2834502e22aa415e811d155a0c2c2e78327959e04fa170c5ef210a17c20b8c11b02d2232c1708171140e012459a42e182d2232c10f84df140d05e62fc87330b0a2ab43aa84dd0d86087c5034125823e046c07481691196059c48f82b3069605647fc812515ca165425983c915521c3426189e9006e004c583412585663fe408f811b01d205a44658167123e058c4e0886102b20594600857b027e17d40928aa9044e0474361849708621da455385c90a722ab2092c16302ca0acc4308c010af6230409f411f823603a40b488cb02ce247c0b189c110c20acc0ac816506620a1c14a828d0b521ae45378c53027e11e4092853b0a7a195455384650862026c2e4861d0ece01243118a07077a047a092c167123e0a5435c82870b522184507411b82ce247c430852702360a1c14a85a9141e1ae208dc3450a4e046c55685cf02ce247c430812501360c9a092c169119605e4503821f01d2059c48f82b302b20b8424e8497086e049435c866b1ff20cd2170c3450a4e046c55685cf10c20b842318327954e0fb429184b085c305a44658167123e05e4503873b1542012410f852701d2058c4e082b302b2049484b86690cd6004c32b89e901b21bf409986b90bf20cd208dc11b0d7214a4553852707e9046e2938169119605e4503821f02362aa42fb80e902ce247c159834b02b216547fc870d098627a455082911fee0cd20bcc52702d2232c1a5834509c219540b88223044e27a4554870d0d7214ac8668a6e82e3138432a811b023f137c554411b88ca17dc07481691196059c48f816313822184159834b02b2059415e83bd0d7216547fc84b313ce1cd439b8731079a1b0c462828713d216a437e8c53154204fc21a84790e0903a61598163138203a40b488cb02ce247c193832905ca047c170811b05d2281c5378aad09ba2aa40bc801302e227a42938a7c82f305a446583bd02ce247c04390f7079a10c421b8735154e1ae428984b3182505c65038a6f02d2232c0b3891f10c2218c00989e90c2a05e433e8171096214d45f043c9844e0ef41e446bf89b630d22e0c3bd0e9e279a040c16302ca0acc60088d307d603b43ec857b027e11b42fa8169115a117c4c4852702b214e429d89bd135610c404d828d01010fae15988d313123004293816902c605640b287bd114624d42bd846f027e17d42e085390a7625c44af845b08620a3404e8081970e10fc1f586f10dde2c3c32e86bf010203722e0c16302ca24d4185846f02d2228c4c4834b02ce27dc61a845d0b821d743b2908d0e6217642ed854b09ca164c25989e712ea1314261880f1291234e600852705660d2c0b4816302ca059c07780f511421ed446f857b027e168c236830111a6251416e85c30eba1d9484687310bb2176c2a584e50b2612cc4f38941098a130c407892c91a7058c0b3816511be14e429d893b1266232604e8b86918f058c0b2898701d6273a460c665118123160098291010e047c36148c18696164c0b488cb02ce247c28a84c5098627a4407c03700262c2c58485d3160915ee253833d0af51ae615986b915551956159816302ca1952387c3010bb11b1e1a583450136026412f83f114d91ae60b1816513a116a6159816302ca29dc4da80ed12c90ace0b1816502222c540b1816502220acc6008bc30b522ef45d983570d720d8436386cd201a2fbc5e08395072e0e8c5388bb68b53)))) (q (q (q (ReplayFast.packedGroup 6 0x10f40b2893508be1f641a2872d0c3e020634889f7159e173a027c08305660d2c0b4816302b205940b3804f01da117c07788ad0fb223fc4e2808701021bf42ca870d137212cc09a89c3187e10d42fd89e70e6a3fdc311828708da31542d44081810e020c159804f01da058c07789c50fb2117c0b2834f0a4e30042bd8081027e27dc2368c3505d217243ae908d02360c8461f85db098a139428b411b8a4e013c159808301de03b40b189c5010227dc174845f0b921d94398875d211a059460087d90af604fc61a846d010e05a4456834b02360c7c2ec854b0b2612cc26281350a26270a08dc527009e0acc04180ef01da058c4e2808113ee0ba422f85c90ece021c0b1816711fe1f640b488ad06963fdc4dc84c90235021e04182b3009e03b40b180ef138a059c47f87d902d222b422f8165132a004c0438527180215ec040813f13ee30d417485c90ec6195c38f89bd0a7a26ac04c8b86810f0acc041804f01de059c0b180ed11fe05a44568013044627143ec834b02ca16442ca8135026e021c02488bd09c212c44fb855b0abe157428f857d0b6a03345d5413782c605a4456816711fe004c31e86570e3e0fd44de4135877a0eec4e184c31371013e04182b3069605a40b2813b07d604e42ca8135009e2624451813702f20ef41dd8975098625b20bcc16902ca228c4a48013044605e4042413782d2059445189490026088c1488163126a0d2c2ca84b302b20d14028813100aa04dc4b7821112ea17ec4f383c90e6a1cdc32d869501ae06ac0b6825504ca257a108c4a702d2059c2618515006e0ec457781c188320dca0bcc16902ca228c4a480130446058c49a846f06961654259815902ce0f3432187350a2625d4261803712da2b8421a84a302e3116c1fa8970809f0d2c04183eb0b2a12cc09c854b056605a40b18165068a059c07a88a10f6a237c0b8892d0522088c009804f1282130c28a8037126e2c145838435077605e434981ab035205b40e080850c7a195c06e825704ca24ca0e0c16302ca0d3c19e805104060844498417982ca05a40b188a10776059c46f8435094e0f3435a8085070a01441b18399076224e2027c16302ce0594159808301ea237c0b488a10026088c14887b701ee05642fd83bd13ce1cac39a8737211a0f3434a80870356414c81586470c5e013c4ae813f0b461c3a027c65b0522188c06e845b209205bc02741358566020c09d834b07d61654259816302ca04d437e81c101ea1ed40bc41c182d2058c0ac81651312228c3df893512ea25b4079846f0bf60ef44f38435002a1cd435a8623070e116c80d41798696020c1f5859509660acc0b4816302b205940b380f701ea22843db88df128224dc2fd83bd13ce10d400a87350e621ad41c380030d9e05c4813870482e3020c159816302ca11b4234813f183a24f209dc16302ca30f407a89428273020c1a583eb0b2104d6041834b02ca04d44bb83eb0e1904d604182b30696058c0b280f51286234c386411b8cca164a041c083023605940b488a5043e254c1598973044e137c4634125826204e487280da82370594041897305660abc0b181650566020c092811b00a224fc0b488a500a6256c02a897f02f204fc2fa8135027204c44b982ff02ce23c41a5815902e2070435c813b0d6e43ec84686570bb2036c2a584310b2214e44c041c1886e0a5435d4179869e0cf4280820e82e304d40b2808302c624fc0b488a50236014c4ad82b302720144092897301e20bfc0b388f10f961f240ac8013002a25344be861502e21ae42fc82950d6e43ec846870b02f20c9c1a7833d2196176a09ac1650106058c49f82b3024a25cc07887cb0f920d1409a411b824a059404189730566058c49f80f10f961f241a2811b026b165c2e7857b027e1684810411b82ca020c4b982b30562059c0b2808311e204940b488a50236004c4a6801512fa05c435c82950bf225cc1598163127e03c43e5861505fe1f240ac83350d6e43ec33a908d0e1605e4567813482ff01f40e0413582ca020c4b98163127e0bfc0b388f105660d2c0ac833d027e302c23c81451876029c09a417982ce059404188f1129a25f40b886b9052a10dc390897302c624fc17f87cb0f920acc1a285cf0a4e15ec2c2813f08f2176c52c84be82e3059c0b2808311e21bf4600853b0a72258c4648980823704940b88165010625cc0b1893f05fe05a4452834b02b202141e6811b02f21ae42c8813b0d4630044b18ae705b20cd20bcc16502d2020c452817102c624fc0b388f106960cf453580a7015204d613d8968823705940b48083114a05c40428639211a0f344b98163127e0bfc0b388f10566152c08d86b914d602a4055813512d2260c2ec856d027d046e0928165010625cc0b1893f05fe1f240ac813b02f20cd416c89630432046a0bcc16501061f2415981630bea0c9c573413b82ce059404188f10f920a1c146896912c6314c08d412582e2059404189730566058c49f80f105fe05a44528125091e05e415a813f0b6e04ec19880850c7205fc84685488663059c0b288f102d222943e58015057b181c60d417f82f2059404189730caa0b742fb8163127e0bfc0b388f10696056431d83cd0c3e0cd42e182950a4e164435c413b856a16dc0b18165056604940bc80830caa11844c0893f02d222942538051026201545d5897f0276) (ReplayFast.packedGroup 6 0xc2421580ad0aa6062c06d82750d66194a040c47f0bdd013e14a85828093129c0b18165067a0acc041804901de03d4043813f01d2013c247849308d624e4040894505ba171c3b28731023e05940b481631142139427d88cd128102060b181650566021c09f8083009203d407787b5159e0d1404040e982c6059407780f50f6a0d142cb8c41010315ec2e7404f8566012415c816302ca0acc043813f009e020c02480ef02ce03d446f84370f6a05a445085f9094e0cf40748737023622f416d821f0102126422e894509b6250408e850e81031da40b1815902ca128c2e380811289046e0b2816902c622840ac811b09460ef426f89408237058c0b2812081d3013c1598083009203bc0b1816702ca03d446f829502d222842fc8159023622f4074812188ba13844a240e9856605940b18083009203d40ac804f0bf203bc0b488a102ce237c14a811b117a021c09f84370f6a129c19e80e9128a13744a08757023b139456785ee82370b6c10f86c281d3013c1598083009203bc0b1816702ca03d446f829502d222842fc815905ba1b0c11380e8810f013c1598083009203bc0b1816702ca03d446f8295086e05a445085f902b2168c2368301010e251422e82dd0b8e1d9c3b486230d860ef4074c21f02f22502043c0490602020c23685a3009e0acc077816302ce059407a88df052a05a445085f902b2136c2708941117a089c16d83c90d8612cc25a8777126e176c2ec84eb0a9a0e2c49c836d127902060b2816902c622841de84db1281012602785f901060acc0b4816302b205944c48437052a02042938c01010e03b422f88ad0fb215ec09f846d009200541dd813501d2188c194821f0ece172445e84dd13ed012604182b3010e03b40b18165010230043ec857b027e11b40b488ad08be013c4c48295086e17e408d80e909be22f41728049212e02644d58433096214dc4de40e982c605a44568159138630fc1de80e88237058c4dc8169115a10dc2fc80110026265409b8390810f020460082b3010626240b4816302ca228c3df893501e6021c00a811b08760af208dc0830566058c0b2893502d2228c4c4808701e61efc30a80150026020460087bd0af604fc185846f0a4e013c14a84370bf2056408d811d0ea61d5431186c3077a25d426f84db12a904763908295086e17e40ac8585097e29643ab411b82ca05a445182b301062624043801512da004c4a4822712ea131c090408782c60594159808118021ef42bd813f010624d423781691146013c4c48295086e17e40ac811b024a25d4043821f09be2542043c16502b226240b488a302c624d4237812512ea0c2c08e86bf010d049611383bd0239046e0b282b30102300404187bf08b610ec60d8361181a1b3a040c2b30106046c04080ed02ca05c208dc16902ca020c159808101da228c08d8975077a089c237804f13120a5421b85f902b204ec2e084a3129212cc3218121024a0212090c34b069e00440df411b82d2059404182b3010203b4451846f009e262414a84370bf2129c0b18159067a05fc09089490236188c3b3813912a2087c26d813313ee25542cb85990d8204fc18385ef09fa255a09cc17f02ca0d2c1a284dd13ee1c74866895e826705fc0b284df09b625542e389f68237020c159808101da0594090894902d2228c0278989052a17e40b183b7077625bc4b684df098e254408d821f027e0c2c09c808682430acc04180ed02fe05a40b288a308de013c4c48295086e17e4253816302b20cf409d83b712de136c4fb81330b2e1664090413381da05940b488a302b22624237817f0276136c4fb84df12aa004c11180870b8e04cc3b1865701b505fe22e84db13ed04ee0098223023b049425186430109021e0b281590932137c26d895513ee1b0c3b485c681030acc041816902c605944568935010204fc09d8139077a270c26f84db117a16dc0248b368103058c043899502d222b402780830566129c19e8081077a262c4e185f10bde136c08e40819312058c0b488ad0026088c0b2893508be1f6414a84370bf205641a282930ed2128c21e8080810f058c0b488ad056605940438c3f043e05e626f88bc810f020c0b18165126a117c0b488ad009e0acc4c48295086e17e40ac8087027e11b409a89b9026e04e409d83bd076e270c4dd84df09b6285c45e89f713460b942e38309213504ee159808302c6059409f813908da24d422f804f131210dc2fc84a7069605641a2833d02ce188c3b3869113ee173c60585bb0a461b1c31280a704f6107c2da4139868a165c2e78c34826f058c0b488ad02b212cc2638136826b00541dd80e98526128a043c08302c6059449a845f0fb205a4456804f0566262414a84370bf2056404380e9096604d409bc5c1138504d6253833d0a2a0b82074c16302ca24d40b488ad02b20d3c07489c30a2e046c272898b09fa26ec35e84a313461b7c321865d0526015c1cf8c4d00220d8c1c789b881d3129c1a58159069e0cf41de87570946139414985f10bde004428f817e810f058c3ec82b30106262402784a7067a124c2358469137626fc043811b138604d42f885ef0ace03a209ac16302ca24d40b488ad052a10dc27283a3119a1cd439b8ff7052631244dc411b869e13ec28b408782c611a44df84930fb2129c19e84b3010e144c4e185150be2159c258408782c6)) (q (ReplayFast.packedGroup 6 0x29c602181ff1ea216fa537c00514d70d5c52c4a6992da3d8c79e826d00f5299e0488f2694cb09b43008a6386a2064252cd0090e361a6c35782dc8b470b0c2d14a47858242fa522ce9904da3c1a520c2710ae928c61bb835c8b4f0b0c2d34a2f8d360a42516c2bf04da07fc8004a2784da408a510ca210122024c78c4a219d2202547644a17857e157a507c2531eb91c26352870915ad27160ce89c494170d5c5f74a07940e02440498f22940f3a5404a8ed48abf094c1ab855e93fb08046e949f79ce6024c71046e3878e1b8c1ae49e9855609024f3cbf1070e3e524f0c3e30c4527661368ad493a30e1c72349cf80860afc4e5c26d159127261ab8612938f0e1c1d18b98938b404409549c3875e0b524e0c413075e0dd225dc3e106ae094425d49bfa0aa2d724dec117014926ee20983ad06e926e622b85ba897712ec30249b58d1206424d4c3572035268e07f898b815e09024c4c66101fd168655783610d9e192c35785a0930f0afc7fd498596fe0e1a1b6cb4f06d9188e37686cf0c4525fe1f1897d8d9a288c311437387c60d5c1b980b692f709b4428497983fa41624bbc1ff20b125d6138889e92e70d5c3df436d874a0db24b8c3e5078925be0ce902c92db25b404a80931d1525b677780911d4525ae7a580931d3d25a674f80911dd5259604a80911d7d258e70d80931cc1257670c80931ca523c64788e1892b724d40498e9692af024478949559e1a024c747495381ce025a4a8c73b0481253672980951c551aae15f872d0d5640d205bc3e3016d252602185f2928b0f8c15c494387c20ae24a0c941012a024c74949419e420244769472d80861cb249ec04f21da036a498c93d1262024c70a493d81ce0254498493b86b2430249cc3e9203524de0488efe926b3b5c0488f24926700f40f48a909263387c0488e30925b0e5c82747278e4e0674340903902e924ae2ef85ba924707a485849218076000a48fc03d0be5246e75283ab1b591d9e11a808a8d7300fc35c46f78dee1d9a48bc3e307c2347a489c6530c7924460f48a9691e3024471548dd808618523b4c65d0ed123661f08a9e91af093c68f48d38d2a1cda466c3e11481232e01d86149193411411e48c78cc61ab2462c6ad047d230e12985b68b470fa42d148c188fe116245fc1c9000522f60fe90b68c1b080c30645a384a6168a158c20102620ac2452c4570729228e100860c82eb093c0ba4863849e203e136819b139605d23e5c03f20411f261be82b48f7f010481046bf88a21afa3ded07d00c51d9615f89dc82170d64085475d84de3c523abc2bf1e2d1c9e0ce87268eab0ff43a9c6d71446125c334474f90ae0f1a39dcb7b0d4d1ce61ac8c0e8e6b0df431c86d50c2e0ff424b8c068e67000c3768bcc8e5b0afc0ee472b9c2e0244714472784da0642390c2670872414238fce23012238da38ec3590e191c3e05880b5050e0372386c0030e0b1b6437684988e03034405146fd9c421bc60488e348ddf442c52246df86fa32ea363cea501223bca27fc3e109fd03c637290510c9a03c405a46c184e2437a35fc395072e443235dc25301451ae60018bfb0dda0f1235ac37f1471129633f84a48c770dfc1f0863a8d670dfc52946a3a01e19a2349c3e5185d1a4626b90208cd708b4169466987fa0daa32dc0431c6519561f083e31cd9194e1cb84688c8716f42d8463d87c60c9a31dc35f123618e61fe83688c4b303438d4623a0be0d7a30ec39508f6116230ccde907c23792303c005071200d22ffc2eb04b917c626c87108bdf0d5c05b45d590ae0f0a2e7d0c506c1172660685c189ae1c6a194c043065116e61bf82b48b6f0afc11f45b586aa0e522d4c2bf0b4717fc11f45a1847a166e05680a28b33177c2d845838d9e0d7a2beca69135202ac489457b80860afc2afc613047d14de29b89b30152245a2a4c2bf1b5514de05780ad11f914d61fa83d48a5709441278da48a1f17fc81a44ff94420d7a25dd03920521c240ba835f097614c227dcacb0a65134e26b84d91c2111861bf835e86e70ddc2308372896b0fec15c44a389ae379a24fcb5b07d22cea19fc33f05c2380a19fc3e1067d12760498d9489330dac24bc39716b20e52236c37d08d3442c1af446388a22fac1ca4173833a0d5c2318173038e074c81641738e36408433f81c502e5118e0ce84d320de1a243408615207207340b9446187ee0ae222fc38906e510f612887388877010c15f84358c2640d2219c23f086340ec35643eb88b201221e6c25107350f261fe88be87370b0c21f8444870f0e8c1b6c375149a0e5219fc3e91b410cc60218dc8865313648104327872a10e4519431f87fa303451442e586ee0ad2170c3e107c6369216ec04315290b6e0af88c2857b057c61d42b986b625aa15ac3570c0d0ace0b083c8856301042ea42af82b625ea142c04316d1020e14280828527010c618429186ae40aa10dc15f0e4d047610d811c851b0d640014275853229e2132c28d13f909561ac8a46809f10dc02741bd88ca2b420ddc1bd069206ea10fc43714c90866049900684230a6c05e417f8a3e41ea0bcc4650d2105c61898700827f0c5460c413b863a2fca09cc31d14c504de1548594826b0aa407041338a2a1332092c33b069209da090c2290411047e10d8510823b13bc288411b845603a61898208810f0d241a1825a8107) (ReplayFast.packedGroup 6 0xa4a1cdc0b706ae1efc1b68567014e268c1cd89e10d5e135c51289771c1e1d841388ad31c190e6e2b380a713461efc05b839a82a328540a883a106e90e6e26c84d71cae00147408e830c0e1d841cd49a38012107a2b3c7bf06da02dc1ab89a314ba2b444f083a30acd214613788508acf1abc26b8a250ace40147074a5d93461bc43df49f7a0222142378c00909620db405b84d909ae1bc415f89f715c6368c509c26f12f127de1c383a3067a0d3c5c38395041216b428549a38f7e268c56883a309b2135c5f98fa100860afc3b0855f1f39268e3df84d716b2395a3dfc9a315421efa4efc03d1a191efe1b987be93bb0d5c71f47bf86ae0db43df49a386e6268c4ee8a6f04de0d5c1b689bf175d27761b980b713460db41ab8b6d1b4e0afc4ef49a386e60d5c0028a5911e11db63b68bcc933f40bc6018a128c0f0ffc1e1826d16f502ee555845f036602ec30343cd8c2a1a243568b6e816f00241e680b7210a271c2c140b7816e002484283cd15a20db41d1835713c225de26c84d7144a38424adc3a315a1254e28c8bfa8b47093c11e86af13c1160e26c84d71fd102de05b80a70b06168c00484b10a3e254c5e58b7509aa0e1c5e34941826203fa45fc3e1206a1d9635786228de70b0c21f804305230d5c14890530dd2197c81789a28d4b08040ef45a386da26445dd850f06ea104c16a4583879a136400484b10a32147c5c38e8707c22974287c3a105a90f3600484b10a320db41ab871b153e289419f439b87c239fa077c26d01dd04f61608ac881df0b044bb40b7827a30fc0e083770c8203bc05b8357001212c428f851907360b0c1e6836d0746143c127823f0d5a1a94366903906be05d41f4819d03363f7c1c48ce88a1f27dc6d043cd92ba3e5c1f4850e87370ddc7cd8e791fd6093c1f4899f033a066c7f1838919d904f661f81c106ee024407780b7001224c449b824f0cca3c941f4899f033a066c4a08389196103be05b8357001212c428f85190736168c32081c10b060f34077836d0746369409e8e7e8b070ddc1b6858309ff093c3b243eb8de610121e6c3e107990e6e00484b10a32147c05b83eb012207041bb88bf12b60e6c27f495b86ee3cd41f08251133e06740cd8f2d071232ca45fce2b1e0a312c78443eb82da0fac45f836d09fe093c1f18ad113c20fcc13083a30cfe1abc0ba823d041a062c50648bf86ae389c37ec24f13c216a633f86af02ee22fc11f43eb9d7638641cdc24f13b903be12783e3073502de05b8357001230fc04881c106ee03bc258851f0a320fac2d4836d12b60b0c1ab84d90dfa010c2af8e0292b73684373c4d90df916a673c8feb04a60fa42d443eb92623ca44ad825307d20d7c160901881df30fc0e083770c8202dc1ab80090962147c28c836d07462b9c07782c3087e0fac6228bcd0dce1bb432f8c0f01fa3422622c3571cfe31146d240ef8b060f8c624825313c20d7c32586af0d96029411f861701de2f32624c357000a3dd47f88a7189ae29c22c1c3571d0e36a41f08c0f0b052b9e1b6809106ae2b9c27f8c4918970f8c12989e106be1abc365823f0c2e1c645e6859f215531266e68f2f188b135437e4ae781220d5c71d8ae71ba11d963b289e093bb0b044ee89e0987f02dc1ab85a3186a3b6c26c86fd06da36d22d1c953186a0db42d184d9001212c428c8c1d09fd1bf616089de8b470d5c6df8ae71c4d13fe38f83e1153e271c26a86fc87d710fc27f42cf867a0d1416783ea816f30d40048c3f188a19040e083770962146405b8f9b12ba168c7cb40b7874602dc62489e107c6192c1af86cb0c2e297c7d2825320923592624ce5d09aa395a05bc357016e236472c4c4592a630fa4fbc9f7027b00fc09e4c4189ae13647414c3f986a00242588519188224dc4788f09187e3c12620c0090962146461a8091126e23c475b8ebb187f27841298c3d8d5e30ee160823e986b00248424c31874a190260ec3e3153d30661008dec8ea3010c3a84c138d5e42a2605c2711489299e5338ed8980f09b41388f9897f70fbc5674937926e3ac25f9ceb501223c0a5f0c2c3217d2f2e73c80951c752f1e73980951c692f0673b80931c492ef601f813116d2414a5d7cd950122365a5d5c0911c751d0e0ff90090e261c4434d8ffd207207643a18192973b10fc5ccc2c3131300fc098898920a51b8e1b8837506ee0fdc3714b838a820bdc12d4b7b8dca1bb47fe86af16df06441a890a896db38e40488e2496d3193c05a45a7887e169a44fd03d0e8a227a5adca251bb92d665b7838685630afc15842dd8d3e0b723dfc7bf1b352ab61f18aac966f3aac0488ef895cb146456746f195ca02443788b67070d2b9e51289e095cb002420f8e2095c73a045c1838695c341dc56fc14515bb12443bb4ad187c629722b3cdb90122372a20fc3a3070e0dd4258833d069e129c5a78209083e159c2854acf8b0e1512565c26d13c21abc5694abb981a188a55cc1ff21392ade30e83749567161c2b74aad84a61682555c1b307122a8c3034aa99e52024476d49c78746271c1728370951f2a3c11f4aa787de1512534c4e520aa29a2551c13509a10b7635682dc954300141ab8a6491bb090446e86ac879f0f3c2584a958c2642fa53ec71304e63ff403d4a7985823c22531c26f0e2618047fe8a6294ef26740c849d196da2742532d05514c9))) (q (q (ReplayFast.packedGroup 6 0x166e06f80d5001210cc1f1856b87c24284736455980861d92236cf8f057e0ffc13890bf0e122ef435784391bc617044678f8a88d328b47e84433808626a2109c1ff031e12e427a40df8866084c2ac862501aa10cc10985590b3628541f1863d072e11b406a8433042615642cd856b166e28541f18009000a0e5c234837706fe1b8c0488f2d196606cc01a818705e6034406f824304be028c3328649148e3cda371c0051dbe32ac0d98aa3006915ae21982130ab228541f1824f0dc6307449b867f0ad51b8e21982130ab225fc50a46259d760244784459b9e3e024476845598b3615642c2c3e3079115ae0e681768ab3084c72e82130ab23934002835704da1b8a2acc2130866166c00483570c4a0f841ee8e870cca1cd4744827107fa156426b8e830e1a075402090511b5210e4467455984e20ff438990210c0215ac806864d0e8209142c28669016a15643a4805b0cda2c62312c3c90b37084c06a88d91ec239c41f1800906ae166c7c8826d0c49166e15c859b07fe094c7ed86651fb1236606a82131ce223647c8459b8e220ae430086450b35277634d902f152527460ff86a88e9b090c11d8a768d531d34121823f0d4e1aa47fe869b13ca063a3a6c187031206540f0874d031d272677680911d41271e6d980911b8d25de75780911df9215e76580911e35168e42b8bcc8427168c10948d984da0f8c1278753886208f2109c4d906ae10cc4bb8753095a1b5c16088d913922db41fd89c70425272600486648ea725dc1fe84d906ae1d4c25648d98866236438f49c78872430c1ca497781aa10cc26c82c112ee1bc44ee8e6e92ef035426c80090cca236473646f19c5e024470e443388661bc41ab899f12ed268e1fd83c2933f010c4bfc3e3135125de15f8043000a393472e8a591882414c30a902f0d3e08fc121818903c2075c0fa81fd1b520eac26f850692b70eac2244433857e1bc41ab895b1cba0f8c127843292b70afc021800920a610ec817823f200a093c74486651d0d24de367836092430d5c4904935875618f2487c14d00dd243628c85870a81232e76689cf1f191c261388b888247010c091468389b21a0a37ec357063d1bc602186e589b226422d1c4d9183913fe26c84d71fa906c626c8ed081ab0efc02c40bb846a023205bc4d709b23b8a059c515099d01660d88059016e301c05983570176093c55f823d0d5a1abc30a81cd0e3502ee27f80590362029c04b80e706ae02ec7b184d714d102ee02c80bb036202dc60384ff06ae001453280d509ae01042d144ff89fe06c2371ca650c4b03542c9c1d503a641622afc5cb12fd0e862a18a4b0b2506c605d80b300b202dc1ab81b10c4a135c1d08583140e169c2af46258dc6189453341b1817602cc02c80b706ae271c0d884d70b063d8c50387610abf010c15f855e836300140d886e384de15d43128959126a169c55441b19ece296453340bb8166016405b83570176093c0d88c07047a1abc2e089e68363016405980bb049e0d5c49b82bf047e1abc2e08f9500b202cc05d824f0361107e0ca9102874302cc1278059036305b41c3834f068a0d2c59481f304b60fbc0f480e3921a281205dc05907423cf402c80b71f32029c13e8c070166002400286e31f2602ec66280d3083e279c1b684d71bca083402082012106243c0d880e28dc70d5c2ba8f9b0ec23e5c12983e90e122b4a1d0c0590dc63cf402c80050742279a2afc55f1fc91b8e02c89368d8f0d5c46545a386da38021cdc243032a410a06ac357000a267c82940b381aa168c363839b01651b1e02c8357178e135c1b6871b144a36822d1c0b309ff029c4d1439b80860afc4e490be81ab016405b8e768167016405b8bc112620d5c15f895d0de2413202cc6e307c613fc1cd80b706ae1b1c053826d012e039c02c85a30df9016613683ff07861b94376864d1ffa1d043578003175202cc5c081910ab242a485f815b05fe035402c82170bea2c641258b648dfb1b1c1368acb13c23dcc35785a704820b047bb46c786ae1bf44ad86c713c21abc80246c7938e2974363495b86ae27841b68b5a917f0d5c4e74743853209e2371c35709fe274437187430baa09b40538575134627f44ad474389fe1b8c13689d106ae22fc26b81ff0e8618040b7906e917f1b8c05380b70012107c74046e393a213fc05b8357148209bc45f86e30b920db44bb4a478d5a42a245fc3570aea28542d3871f04a222fc54e81cb0c01290627f80b706ae2db4378862493fb135c53e49d189fe02dc1cd8e4b13fa0ffc13683570aea39342d38ac30572135c4e849fd8e56392c15f90050d521a6c7fd89d08bab0ffc1f085d5162525fe1f785468ecb0ffc13890530dd2193c81780b501ea42fa27fc39b016e13fc3b283e306ae1bf47a2827107fe2af41e18f430dda169c3578a471e8d1d9627f839b016e0d5c71e8e5b0eca39642d38a411cb91d961f087651625227e26a889e92b739fc74185a78012428227fc95b0b4e0e6c53584ff1e8225fc15f84d70d3e405c1b689fc94d72fcc52ec4d706e5256e4ad85a787361b8c05b8357001223c471e8e571cb6135c02182bf0b4e402481b836d09621a6c72c81df0a363062371c3a3072a10e43714a159756389a509d08b01f91db61f183a5072a10e43b6497795c6368c3dfc2bf1425159e2e585468743135c535429389ae) (ReplayFast.packedGroup 6 0x2f6428e854690af126c24a859f078211023b2c1c30fa51d8e3ee800a8d632c6c0f48bd284b31d8c35882588eab1f4400547538fb2002a3a8c2ef05951cf639e80e08e93070c47d473d8172002a39dc0c300151cae0af815d02c2056c46f801d11411c9601e860884ff0afc13f872c855b0d6c30a419f931615aa06fc1fd00820d6c03c85690c2a40ac06f86890d3e41f45ae818f03ae17f402f826904d6067c15f82ad0afb11dc19a8675028114de29b857c8e3f00fc4a0470f8e4a269a386c7091ef63e041f28e4e8e131c248438e528e130fa41f18f968dfb0b6414586b68df308e404546f3862608bc16946f181ca031a374c4d1099608dc84c46e3862a09e2355d0ad07291a46175825a8d070a7c15184d08cd320c44198365106d19760fe82011f29192601c89f68c4b0b04659455f8486157a30cc3a51149181e1d583268bab0d5c078c26d01e2164c30342bd86060af22bdc3590c2915ae1ad86e8856717ec159436786b20d9a157c5f5055d15664b289548247136409144bb89b21d4208ec3b5023911b60fe8dda88d307fc26b905c87bf04bc08a43dd83fa0104513431f889a0e52078d02101bf272c0e88a26816b03c439a80df01e202d41ab831f07c639521cdc189073606121d1c16b0cc90ca60fa900a85230bb416541518b9616c207bc51f00f903ce720800d191903c607888bf01e6010c1ab876502a20d5c6f580f7181e1bb432e83e31cb505460218b4f070e0d5c3b280f786ae1a447cf40f3917e03c41ab846c81e322fc0a880f706ae03cc8428291065200fc6078b9d0c2a1bb45058fa10cca19741f080f086530d5c1948dec8523037c02d835707be0a441fb86831e8d03ce0b580f2852305ac1d2800b06e200341c8415181ee0d5c45f8f3b02d60ca4842866881ef175407b836d117e0544021836d06ae0a44607861513c2282c72b42918d22379a0a8c3a30bbe0e1c285833d069e082207bc5d5117e037c7c4804309763e3415f851f06ae172c3488f8b0bbe03dc2d88de30872262207bc3ab0c7a3942079c0e7014e0db40a889cf17a2374c1c38131041a11a47a040f19f4a2e746f440df81e2037c05a83fd06ae1924021831f057e185437483db07c21ab421f8fa3047e0f747d340b586ae02d2078c0df06ae0a4428c8043063e0afc30a83db0d5a2b1c56740b587fa09b405a80f101ee03cc4a840b584da0ff482986e9016a272a148c0df05220d5c1f0831e85230d5c37e83e3139e396206fc0df06ae15ac2ac88bf057e010c5ff8357052210e41b68395070e37ac1cb88a31f3d15ae06f8357139e11b206fc0df0ba910ce0d9800d030d037e06f90850866147c1ab856b07b62b3c121857a8ad70d5c55d443381ce029c1b68151077e10cc1f183e1130a0d5c10689cf1f3a1864098846984021f4a06fc46901be0f6c2e5890c81bf11a405383bf0b0e147c2e580df04861d4c13385710ae6178420e446988d2177c28f80a7210a05ac35583e1014e1aac2b58f3b057e18946a6456b84a215ac15585bb0b6610e42de873c8d570d5c4654679890615da234d08502d611a433c8f8b1e76135c35581e91ab519e61ab843b145a3d6a234c4691f19175637985d501ce0efc33c83a3156d19e61ab8669939e3e4232ec3a315360f0a312c3570076272a2eac357064a1bcc7ea8043000627847414585945a37b21efc3a506e903d61d2837081bf146459740d587f60f7c31e405b81aa161431e839707c641042c2805b01ea0f8c81d835717de175431e863912fe0eac01e80411a1503562c283e301be40ec344863d01ea016c06a8357186a18945f788570756271c4bb864f84de2d7231ccf3101223b82312cecf01223c72309c515099517261f1824f126e19fc3578177047e072c60e458581ea016c47880d501ea016c37885850e56037c0028357186a2db413783fb0e1a164c531458581ea016c47880f500b6037c004908516da1614850871e8b430a341fd8a288b37135c0f4867881eb010c4bf80f48acf010c309900487bf0e5c1a640f587be03d406f83df0ace16842e48009210a39ec1be859b1a4117260048357210a396c15f8043001242140028a711d0212c428a85ad072e0eac6d381fd083e1a643538a8f03ad107e8068ffd14a6107c0c745ad872a16b428145a180124214725459b80760ad22b3c3df0ace03d61fd80f48b0b0f841288c13126d159e06f82bf0b0a169c2b3458587c215ae21890348acf00248428e8488d71b3c1f0836087bf035472880d50baa39bc06f8009200a1ab42b5903a87bb090c1e4c51b0acd0c961ab85c880b716842c285d500b616841fe80df06ae0f24386875507c21ab419281d5217d0c9600490a11d09016e2d083fd128a16841fe859b01be165c1ab82b9207a12b481083df07ba193c30b86d717ea0f1c334863908d60ecc1bf84430dfe1be432e84910d7a1c3c192805b0285181e1368713204240c47fe81cf0325175661a80de8b43037c06a83bf0baa181c1f18aad0b422abc12183ff186a3f5c2afc51b0abd181e06f80d500123904842862501aa39bc00283e10c0e39422eac0df0012428437180df186a1752371c3e3049e16822eac0d51cde175473640f586ae1b8a05ac64f01ea02d22cdc3570b360ff4371c0430e1919261fe82710eca03c407b80f30e7642fa078c3fd01e20f1a312c7611cd9)) (q (ReplayFast.packedGroup 6 0xf843118c0f169e2cea24ac16302ce02441e3c0c70192099c1fb83c382c605941e3816302ca1bb4357824105560432062c36f02c6059c0628091092a094c06380c904ce0fdc24d83c30dda1abc12082ab009210e45e2856a892b02441b7816302ca059c06380c904ce0fdc11e86ad14460f1e1e38439021d055e0b18167018e24bc06440c586de03145db8bc307ca0d6c1a2833d05962d3c0248157087230ba062c3f106de058c1a2833d02ce12540628099013e241407582cb1239031612983f1068a0cf424d84a108720312250c16506b626041e28bc50c21126e1f18c10892b0d141a5825f07e203b41f183e5182103b60b1816512c226c407680eb08890dbe1b78c1e8863094c5dc8165068a0cf40b382cb057e2454536809b12bd0e166048c3316ea2b4c1f4843087070b3c0b18165068a0cf450e42cf894e0b3a1b7c6a100b230221a9c34b02c60d140b380c70192099c2b283f708322fc460f8353001a096c553435382d2059c0178031032a0ddc278433386960d141a7833d15d22c941bf909e865f0ff42008c368657148425843239ffe2d7216dc16302ca0d1419e809511a2287213ac52300f908ce1ab8938837f42c41f490bb06c105ee1ab816902ce0ad4302837720722b0401b41238476064a083c51f0b3101b60f0816302ca0d1419e8233020e0e4c024832300920aac1ab834b02d2058c1a2834f067a016c090809515fa2cac1e5803d0c2a2d3434f806d03ea075a090c049068a0cf4165410784660d141a7835703c20d2c0b48163067a041c02d839500de0484091845115fa2d341e58b2a82472f1421c8357094e1164049817b167e2d7c517812282f705ec1e58b0b15e22e64577417b96222c5415f89888243039c04a8b4916660f2c57e4107868a0d3c0f984a702c6059419e8107072a01f428e851b059a09d2083c16902c606fc037834f068a07cc0bd823309be0d2c03e8107099e13341c685910aba0dd2083c33d024208cc26f84e106960e442ca8371027a041a0dfc34f068a07cc0b5800a820f0d2c1a781bf020e0b6a191c10f0595041e19e8121020e2d145a881a315d9041e0b48163020d0b6e0b4816302ca059c4f7890b132e252c4f989f11172276c2fd8227052a119417483bd060e0b6c159846f08ee27b41c989ea82072fb457c8103168909d60868458846708cc0b48163069e0cf45868b7700da0eac1054233869e0d140f9800d02d2059c108cb39056906060248345067a0b320abc04300822cfa09ec38316020dfc611410387320dfc0814139894e0ec41c6816902c630945828b5506fe041e4d2810311760174457410382d2058c31a410188720aac02440c58596012205ec6cf0d961b343578719095a08fc2ce853280470a84070401f803e0a6c05e802281870d941c2402382b60574011801f0e561ed414d873c80cf1a3c3978512804312841998323092a13ac28886d10bb5007e011815f02ba056c46f831500ce007c01081570272122c0ae815f11da23d40b088950df2022c11988f3046a08b447184eb0a122cc40f4818517b90086011806702ba057c0ad88df003e1e5c39d401f82ba057c0b088950022007c01086f911c223ac47984b90466238c09e81e9099e2cb2033c15d02be008c3cc879702c222540ad88df00ce23b408080c3018a051c00588ef001a0084475836f06ca2ed45918bd5008607a4870804a820305740af802302b6237c18a827702ba057c0118161112a056c46f806511ca040447181c311d20c543cb8341053a0a5c14c88e711c205bc84082cd020e002c0068b6b04a62f7c2e58352820304041a0810282b312041ca410182ba057c011815b11be0c5413b402382020604011831504ee051c093410191b604040af8161025a0d0c17780e9011605620c0c3410259056644d889903862272081c34903e6003413a41018422008a05cc7a70015008e0ad815f004602e446d88f88173040c006815b02be008c3cd81270172040447f859f0e9102e60f08103001a09d40b0815b02be008c44b879b024e05640c082f5017223ec0e1810111fd040e0ad815f00461e6c093832b093623e4197812d05de0bd447f88fd038623ec2cf810311ed167e53d817089370be40f9432f82b6057c0b08897003e23dc0108901000a056409682ef05ea23fc08a88fd038605bc47d8a5112062934483836f06ca2f52195c343025904f6199832f09721d7c46981aa81730c4c3354023959a008c00e813d0536056c070812d01720be43aa413d8046007414d8127027a0bd4070825b02d629ea09ec1e1004600a4013801d0d160a6c093815b030204b4177813d135a26cc4d581c3134229444d7836f0655040e081816f16d6094c1608bdf18022f9a09ec2ef03c206040ad826709361f643ed8995020605bc5b58b1704a600f45ef8c01027a2f9a24dc2ef066e07840c081c30582126c0b78b6b17ce094c5ef82790a36150c2b185b28937056c4cb8993133629441b7899906570d9459181e917a9008e345829b024e05840ad88b3025a0be417782fb05ea22a445688ab0656038424d800d00460fbc45390d302de0b045f3449b82b605843c08a7a8657056c0b088ab116e1e04073849b065622c429786b1020622d42cf88570b8b1bdc2e241038206002a358c15b02c222ac45b88b10a5e003401186b1114e05bc5b58bdf07c6) (ReplayFast.packedGroup 6 0x7ba076c0371499039601b8bea81c700dc51d404d806e0132069c0370951031601b8354814300dc8564073806e0b52036c03705a501260a38a0101920a6c07240478d5a42fa022c78903161e1201bc045099a00da022c073018a129c01b82db00921074073804502f60d2c0b2833d02ce016c1c28b7507de011c13d832f186e09c44b3891901362a22023c037008a016c16d8b2907de2dd4036834b02ca0d14332839b04be30cc071823307d2011c4b04073878e00da024c03702c60594024810f07260dc41bb816302ca00dc0878bc501d9012601b82db00b2011201bc103006e0d1419e82cb06e20e4c024403782f6048408c804500da0d5c01b80f900e606140c1800d04862bec5b9841b01a6414c32380a080e703e40b58037164a0484022819502ae01cc61540f9806e2f5c08c8121006e03e2081c11905ca011207cc04502d2059c07c819517da0ad40cd8a1f15f503e60228b2518521b1c33e407382f62fb43638273136900de0908119008a01b409e818100e6040c09c816902ce05ec08c804506ae000c36c86cf033e0ddc01b81950c2a19f43048ffd041e09541cb8b7721b62d1451b80f8841f30a45f2419f86ba011209cc00d20c5040e08c804502d2059c0ab8007042101ce08c8121027a0d2c1a7838d00e6040c332858706dd040e0bd804506ae185435680c5094e0d2c0b18165067a108c076837f1612100413d8271217e26dc075896680e701cc0bd804506ae046430a86ad020603b41bf8b09160e2c4c57a41038232048409e817b008a0d5c4d4838d06960d141a7833d02ae426416584cf009214541c98b77041e127c09c83990c1a040a039c119024205ac0398157896214840ab407382f601141ab86091ffa000c36c816902c603b41bf8af916122e04139840104aa07d45de839700e62bb20c0c04503020ccc15a4181808a0d5c00186cf018a129c0c08005000e2c3c1198361166a0f6c59086650a3a108c1ea4181808a05a40b38b3906b904f6022835700061b3c72482b5008a0d5c30a86ad2056197c09e901b07b606045bc8c2c83030e2c0c0817b018a129c0cf84230a420f5c21c839308a22ddc6238b51058a1c7a0cfc17b07aa28fc2908c4717c2310a0c0c16902ce0014018412182422ddc59f804506ae05ec1ee8bb082430e4c0904119808600f458a40ed856a0116022803d163901160bd816302ca2c74022835b086230245a782db16962ecc0988118808b011421c8049055605ec4e58be8808b011460480ed0302067c5a58b4f0862011460482db17662f142288b270c2a306c0fa869f0975067e0228c0902f6014416d8bb30262067c27882ab07461144024419f808a302416d8163068a0cf43f3845107460b443ed411982321eda022cb1d077e0314253816902c6067c5a78c05083a01bc0bd83fd02d205941c9856b1306011446a419f9696067c1c98598833f2c7401c817b077e0124155819f0ad9166658e803902f615ac1fb83fd06ea30122b6c16502c624fc0b3890916e20fbc04d89cc833f0d6c829902f033d046608c8b7081f305ec829866101f10406009805e81f304c407c810101f515161ab8002870b0e1460f443186b20d5c60243a397660b1460d40fb826203ea1cdc253049e30cc1d18bda8707198c07e417b818a2e440628b110a8a2cf45c9835707060f2c577817b018a2c442a28b3d17260d5c1c183cb15de10c45cf8b8d02d60034332806d07350e0e0628b930ada2e340628431173e1d845fe838300b62e522b6c0c503d22c42266c009078d0e6e0628b8f099a0e6a2a2c0c502d2058c2a28b9b0abb0eac037454582d2058c1a7833d09ca253a1e3c16302ca0f1c0874509872e29ca218c50905b603145c98545172a016c5198439086114260628b930a122d8c5c5803b046515160628b9307d22d8a284c0c5162113c60628bb3169626245c944cd818a2e941378b8e8973066c31481908943064c82b836889370d6424ad011031d10c60b18165021d106e5b9811916490c8e1919064878f114c22b8382878703f432f902a81db0d1419e845101d90e1616d8bb686a709bc56940c5818a024c1a58163067a059c0648a8b018d0b3e49286a681db012416d82ca819b0d6449340c5819a03140b1816701da02440638267070903b606280cd07e20d141a5825f06a503161e180cd06960d14062809100b60fc412f8b7107ca094c0768bb282af421416740c5818a0f0c0ab816302ce031c1e380c904ce0fdc1ac8b67083600ec587441b8ad6185421c86ad13d201221e1c49507850f1e0b18167078d0f0e06683c302c6059c06480cd17860f0c0b18345067a059c1fb82cb018e012415f87208787016c6084353986610c45ba40cd818a0d8c066809109420334048838302c6059c0668091018e099c28c80c506b2059424a8bf106a62bf4842816b17b6043c0cd8bc5128d033616780cd02ce058c1e18c35018d0f0e06682cf0a36058c1a2833d02ce30d406482cb0ada296a066c0c506c603321b7d09909a10336253834b02c60cf40b3841b04f20332062c0c506de02442d382ce86df058c0b380c70d422dcc062836f0696058c1a2816704ce128428c80c907ee15941e182cf0ec2096c5eb824f09360f6c2a244a1894e058c0b390888937058c0b380c70192099c1fb8ab4818b0dbc1ad80c516e62dfc24a8b6716e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8442a9879508fe12341ec806f08c642940c582cc871f163c1c7841306e900661a48011011a00640ac850d06920ce403a84a984160e7622e850280330d24008808d00a20cbc00a808f0012001c153829d05520d0419c839d0b1e16342a584a90b6a006426088710476145c27e88590a16139443a82cb00ca0c1483c80e70b3e1d8a2dac0510012001c1a0834906721e943d8823b0a2e13f405c84e50f660564165830520f21e6c073859f8eea19d458c439d8692004404682a906720e743d881590b3e01d21cec58b06920044046832f002a023c153829d055200641ce84c3098216d405680a910da121c3ee45b586e212bc00485b500ea2074243814d0902062c43683d908c516d61a483390b3f145410544fd86920ce4246807509fa082a1cec4af001205ac426859d06ea032c44280ad0422154c1ce888e865f004400a808f05460a7415483490f460cbc00c878710620234039858d0966167c26188388b3f119c41987a3105a00241a483390a1a08941da859d019620dc056859f102e141c0c584ef1d69167e028820b00ca13943ea85110606438c0a2459d86920ce424284870a06082c03a458d8b1e27041c7450f8f0e20cc40b80710316015c63b44a98f56006443542cd8f42004c3c240a19996094465a4015854e0284166808f0b1e0054154879d05461fcc14e87f5001205ac039850f0986163406587ff095208442a9845d100d163640187fb0f3a1fd4004816b090a121c4038503018e1f3c27580a91d6a09bc108450f800e05ac01a816881430a8c15387f3011e0a7415480a0859b0a8c15387f30552023c14e80a105460a9c3f9829d0fea0d0419c80730b1a1784166850e8b1b01cc14e84af097615da2c4c08f02d605a22b0cc9b04a2329a00ac2a3054e1fcc154879d053a1fd404784af001205ac03980a10ac200541ba80cb0ffe12a41088553100e0e7623f83d904de118a00ac08f0ac2163c15382a9053a0a8c3f980a10ff601cc233879d0fea00241a48339090e121406387cf100e02a418180150ff2130c401850309d63b841378eb4802b1f3c3fd801106ee00541d984cf0f061d2c0288075028a082c33984e50dc20e722b0c2a9053a0a9c04782a30fe60284039846700221e743fa83490672152c2c5858908261584243838f100e1f3c3fc8305015200543c1808d00a201d40a2820b0cea13943ba90768b1301cc257857708bb11fc1ca40a180e612bc05086790f3a1fd4004816b00e602842458483100e031c05587ff075b154c108cea904a23b92047c4af00120a9c14e82a906820ce42c4808f075a174410887f50f3a01cc23e848b090620041ec80c70f9e02ac3ff85531db20e8c1e087f70ffa0b3429c85b0883b00543fc4211811e10742c4858d054e0a74154834904210ebe138826d1999084600480730916120c06383af0f4a1e6c3d780af04210ebe0398483091602ac10882e3002613043c4838f075e0232171c16b08ba3292108c16b05c6084422ecc9b033a3272171c16b05c63a740d28eb285c7066c17143ad811e10742c4858d054e0a74154845d095e002403980a108fa122c24187b310aa031c1ec80ab11160eb41c7846310ea00642b5c26f19510eb624587ef06920ce41d683af0416023441587950316014c0098c7688bb0284403408f811e119c03942e3834609bc7b5408f82d60aa41a0834905c6023c0f9879e8723005c3d4408f85520b8c047877f054e1e7415187a3053a1e9420e85890b1a05ac0b783910f52005c2b544419c7a068c72242e3883a16341c88371011e10742c4858d02d60a9c151829d05c6167422e87f50f060054220824f1912093c1378c948b3b05ac41687f30ada1104108819d19820df4661445d82d615b4220824f191e11560ce8c88888332e436f8cb685c70a8c14e884110620b8c11d885885c70a8c1a0833905960b342e5859701ce20c429384af0a8e21cc1f782e3077e1154437845d0b8a11022ccc7fb0ff20d943ff456d802600643c6456b997e09bc65a450f84761fda278c7f102de2022266c26d04de3892260c7f500322102047c41d0692023a0b1c47f02c512ee23d839489531fd405687fe815702ac42380a90fc502ae05580ad0fad129e3e087c706ca1f0a04cc09d01321f1224fc0692149118e7578eb907f63ac220ec2a9054e163420e44318f3a062c3d04421849e393a20ec007006a00bc1a4808b06da0e2a20dc835047621721e3c487018e10821d1c2b708f20afc160839b82822b742ec438d8bf6089435b438788e611e444543858a5a0a3c2c0436f861a43fa1aac2bf1e4d0d3e423836510810d2e00480c92202033a1a2c4af00120f5423d83d6867b066c24d433383d21302197c16b0022005400988310fe613240dd42e582d6131c0dd42db813e02743cb42a1895e05ac13082a117050b5643484f310350b4616082d085a72b0c7a58f6507d2390a168c16b057e3be213dc2511d0d09ce1c481c0844f0b0415f8d46805b00b484c408782d6021a108ccc704de33ba00fc4b302d6007c57b8bcf03462bca107c227010907be1ba819f88fa01ca0c0c147019105ee00484b082530bec094416982d232f41298c8682d309441278c9282cf147c495416585823ca201bc0370de5058e01b86aa82af00dc2da413d806e143a090c0371385046601b8462820700dc1c340f9806e) (ReplayFast.packedGroup 6 0x16d629083d88b3f10fc5098a5e8b3b066c0d28e548b1f094c7b2456d9c3a15b471245898b12388c76183e31dad16262c48e1f07d23afa2c6cea704a6385a2c5c7710dea10122c4c3e507c2386a296c5530a5915b61fd8e1e8a1f1dac2e342f785ee143a183c83d10661f5440b82e3860e0b8a0b1c16300e515ae039847b02ad158611b81b88a77122c0ac4537996e3d340d18f3888ab323c22a8c868a6b3ce479f837d1e7514c672182511ce914b618285dc85a705bc169452591ae354a288c5f5060224a437e450f854614ec12e450586161762252c25715ae0674252873e89e30df451c44cd86fa1fe2263c47d090201d20a8c51b02a113061ad86a289530d6425643c380760f0a1a4c0a5022e2e5c089412d86fa0d2456d40a1814204b4375449f87f628241b5834d0a5a43ba244cba10a1608bc074447798fa31c405a8c7288db263c4968a00885f120422c4229845207ca0aac48102a9104e01d835907850fc609783f7019d0f1e00283bd881a0ebe0f783d8866b135425642df843a0b7c19a40ad850e02b406c4259861e038a04fc52f0c7e027c12c43ad866e0d0c104439f80821a9212ac25514ea42fa1cec1150723043c096c2ef02590e3e12881e915310e2611590a3036d0d1e0ff8346870b0a5c13c833704b90d261fb90d506bd0d162928530865f0d6c01d9052863b095420086d50e8a25d206bc31d01ad06a623881a8811b11c404642e388f201742798ae0859b0ed4277811d20e20e7a15ec30308ee0512022c4cd008a3862154c31b0bd90a7611b84c70a2d083e17f8142835315342ec41698a721642090c42f0709035e246815281432fdc53d408f85521642046c5530bb1020e1de820e805f19746f240198a2a140a00ac6c1217d004e15382a3053a0aa400484af011e005400c807308fa122c244848308620f642bb858f005e004c3d284c10986020a009c4af0aee004c055879b015e1eba009c16b011a028400987a30f660eb43d740a182d61e543c883ad0f0d0236008816b0692127c04681210142066c0c58ea91056154c41140a182d6118c74e8eb704a220da041c011095e15dc0b583490f4a2154423884d0156004c3c4849f011a284440c812109da118c0cd8ea4805f01cc047829d0032122425784830aee163c004847d07b20aa4218848b002a001c15382a3014200bc01a849f09860fb428280830f4a212c42a88471032213442280ab09da0f0476a4083895e15dc0b5808303160b3440b882b104602ac1d640a182d6035c19780a10a6e327206bc16b0f4a20b4055856080cf15b41c8877e808b09c484a401980e60064022801501ae019c047816b05460a741548431071e0b8c1b8826d0142330c3d186690152121c3ea40d780ce011400c8015011e12bc003816b054e0a8c14e82a906820d24017858f00e6152c23381a90a1a145c27285e50a1615dc8528065081201440f9834501ae1eac43e88110fbe17d416f821d0579035e14080d70712057c054816887131ecc3cf879b0bea0c1483c82df043a056c84740d780a201cc23382810b6a057c06b81698fde1f442fa830502d1035e18181450ce219d432b877501ae41e404e83f111010d163d18833107a1f54182907901522b7a0d4c349073a022a033c04500320054047800702d60a9c151829d05520d2419c87a5105a210c0af8067014200bc2c78073068a21341c4820b103213bc7ce82511e81019e154829d0f4a057c42182a3105a011400c8015011e001c0b582a705020d041a4833900ce00bc2c78073068a21341c4820b103206a40ce839d09de11b21cec34906720e2410584af0b3a01d424685768713179428143458a96210c0b5828106820d2428b84e50bca142c42a90a500ca17d43eb81f30616202c0b4d07905be08748474067853a0a8c41680190b11011600c808f000e05ac15382a3053a0aa42c580730862011403384c3006a0cbc0b4882c865f0ebc2b54067853a0a8c15380150032011403984b305020d041a48339073a082c19781a90316209c11283b5068a019c0d543458316205c0b581f309e106a60b5882d109a2064112811d0e6e1a540d5816f03e6202a022c4b300320054047800702d60a9c151829d05520a041a48339008a20b442180a1006a130c4268225076a06a4347872f0a220474272820b1031011602280730b16006400a808f0012001c153829d05520d2419c8413006a0e2426184a9078e0fd41a244fd903e21e4276887c895301cc2548073095e00241ca847f0a6a020e1f6870d0f5a2204410808310fd10c600480c7090e032a209c009011a0ebc64e814d018d0116039858b00320054047800702d60a9c151829d055200bc02280a1105a143c1d790a5121e3272022c073008a05640374045802a0a748528045053a0054852832f05520a9c003802f0032023c0b582a3082620b440c80571902094463a441382d605a4287432f9086062c40f42cd88621e9200cc015011e0a9c14e82a9002201cc00c832f0f4a1eac3bf80170f520e3c26187b100e2429421882cc80e30d2419c807100de082c2468502859b429428382cd09de015c6f3432f80e600641978011002a023c004829d0552004c2b687890f1e0e3c2c584c30f26104c24284870b3a140c3ca80c70f02429427580a9059a062c75a441380261e24257800902d60dd40658791015a)) (q (ReplayFast.packedGroup 6 0x2b406d8eb91d52066c12787cf0faa0a7c34840eb803e1fbc04280210fc6165c13e87d7060a02343bb85530bea008c3ea80eb04fa1f5c141816b17463ae475482490d8607dc0f181970fa61f443e782a504b103ae3f1827d0fae154c0b5826d1e8a011612780448043007c04280210fc212bc2d98009000e1d4c13e87d702d608ec3ea80c38a7e0982042c0210fc21fbc2fa87e308e2007c2578009000e165c053834b019e03243e9826705360c2422a85b30b761d4c0b484390fd6153421481a90ee21ddc38586f5080605ac1e286ed0d5e08f414782d90b022f8c12886c303ee3d12010c7ef0fc6007c257800907b60f5404280210b761f941e080c304fa0366581845481871f8c00480cf0fae154c04fcf9904da3b62042c7ef0fc6007c25780090b661fb4042801308aa033c3eb8553013e149c29785fb0fa9027e1ed84af02d6027c3488546810b1fb41ed87e3095e00242a087eb0a521534042809f06de033a04fcfa304fa3b9413687d6810b0024064879b04fa02ac7724021801212bc1ed83d50fc610943f7801f000e165c2d58753060200843f5854d03521dc4385865702421f5404280c90f3609f4055821f052a3b641f280d8810b0f6c150402182d60bdc3ea8009000e16ac3a9802104761f5a010c009003e09f406485cb011d007e00f809f095e02141788020810b027c2578577001202142d5830d05962b340874085803e12bc010c19f0b75007e1ca816b2126027c17b84af0aee152c00480070b2e16ac00f82fd06760c4c285807500421d4c3f187ef0fbe1f543e984710bb213cc3b98731010a1f3c10b851116a607f45fc4085802605ac0dc84b3098a04743f44021802605ac1c38021213206e400884b30992131403f80eb0a0a1dc43b987750db61cc433a8085103e21ac43c83b9023d02160428823103a109c1d980c2810b021408e886481d70e1c445887d105621d4447805d059900861c3815b0a1605ac17b80210efa21a443e883d100e20ac10b805d02ba1bf4336820f01ce03ac09487cc82bb05ac5a18b4716ae05bc0e785be8043056c0b585f50a0a1dd484686750042046c02e84f3010a376c6f3882f0fee09240cb82450d6d046e40b87f102ba089410e882709ba2022042c05d057e083a010c85b10661fec40f82170df9007e04f85ab02d6424c17b8013095e15dc2a5859704ee029c042801f02b60e1c010811b0bea0c2c2828775211a19d40a28051091208342f0830705f601b410a815d05c6216c37e87fa82bb206c37e87f0823721a441e87cd100e0bfc16c82fb0516057426e80370235057643e815b1742223c1c6866d028a014402e820d1055008600f809f2126004c2cb802110d21f3417d806d046208ac08dc815038620aa010c387095e15dc0098277014e152c1cd830b0a0a039c3ba8675028a014408d81290bc1007e0b59093013e0bdc00984af0aee152c00480070b2e1d4c3f187ef0f6a1f7c3ea830108e20bec2ec806d211a007c3e7823104561d943e8401f842a17d418086fd02c2007c010878104721fa2042c009095e15dc849801304ee0324053809f0b56152c003859702ba0abc177847105d202142a5859706161414075877510b619d4171814510360144244820c85d3165c2a580a705de11c40ae80090192424c2578577000e0e6c042c753060217643b986210fbe274c882801100521f3c3c0806f076e088c244820d010a015c3e942af8a96027c2d584af0aee424c0098277014e165c0ae83750fde21f42d5886901d60bfc25785772126004c13b80a7111611cc0a086730e62424c00984af0b9a01b410a84fd0026165425984c3076a223a0aec15d11161fbc434887d10ea11cc17f80eb06ca109c0a084050dea19c20aec2af05de057442c82e90fb90bbe3f1885f05d303ac1cd415d8012001c213815d0ea61f7c18083650b1617620aec42707361414075877110b61bd41b28404813f424c00984af0aee152c2cb85b30b620c3413b80a7033e0dd404f82e905de0abc1a1815d10e622243f6887b084e0d942c5850486871ed43e382af094e1f0428284270b150ba60828750855f123c157415d813e12bc2d890930aee16cc186819f06ea152c2cb846505de0574157c49308e211d4157886c82bb424c25785b30b6215dc186801304ee067c1ba82ef08ca0ba40ae809f0bea029c2a585970686143c28243438fc61f7c1f587dc85df01cc22782910716130c271409f895e16c484980090aee004c2d9830d04ee03240cf8375014e152c44587ef112621f4239815b0bee13bc165829106860b5c17582ef102a20f43e6846507d621d4016804d100e0a2c0b7809f11020fb427ecab307150fae213836507660faa277c44f00e50fae1f586bc87370e1c185839a80ff13f403f84f309de223a157c8770fbe21f421382ae8bf705ac2ff42d382d6201c440881505a620f22cec3c91bc9144e1128512876b0ed428942cd86ca0b3222ac30d04f1110622a859d088117b609783f7015602bc3d245e18f9a1ee417187c28baf11e456f85d68793370c6d780b51bc103ee02180fa810f172c28d854107920a8c043807308fe16cc175876104b5021e151851b02a2300418882eb00da021c258422184420ee428945dd8a6e33540ce8cc08b8f0afc27dc25109f640d2292c52504a6094468945c589aa0e7c100870f0d31) (ReplayFast.packedGroup 6 0xd6c35c420f808600f469e420b874e01ca000c0010e3607560ea81cd152d082678881031e1505d60ce817483f33b140488f1482eb40740ba41978082314209ac197026a37820cbc1fd04023dfa040c587032e15cc18b80808387007c85041b7845606da0d4c03d066500860d48020837b0a2c16f4049812201220d4c0a71815031618580c4832f1464559418189ae0e7a0b4c09103010236182808c82c714841e3416189ae2ae20afc24f1bb505760f386c282530afc80540c588f2051200fc01f018a04a209ac1ff1be504a600f812181da0e5208fc0c500e901560ff8e6280a701543ef878f00a6207a08ec4db0995046e13685890835043e34186e8820b09b4137893c803f007c03940e182d642640dd82370995030e1c087f8816b210c40c84f310a902a60b0815f0efd007e29d801e80cf019c3c1841d0f39027e1d588a481330b6c04c87ac810b027c0428886813f027c445854f108d009e0b58235004e06da02bc22f0415015602a87d300ae1e0202ac05d00aa1e1204ec01302d613142b0404d88c601347c783fd1f3101361ff84011f0d007e0b1801e808b082c106822d00dd008e2f680ab0f350086746826f1d31007e257800902d6007c011804d1116008413e884704de09c42a788870026011441b82f70b6616c415585fb087214f41ea8eb10e9e08fa022c27d108e09c40b5826f00890086010804d11160c2c1c3801f095e00242cb80a70696033c0648823053611542d9885f057e070c0a088130cea13743ba888509da176a047c8690a9a219a026c0230042007c026827d013e021404e808f0b9609f404f80850152154c05a808f0a4e004c25785970b62214c0708a3d0bda1e943dd81bd0ed2099205ac553013e0214009816b0d2220b2054c27d013e021400984af001205ac42a826f04e202a441e85fb05ee14f42d883d503de118a054c16b008b011474e409d8046007c026827d013e0214257816b0b660bdc04e885510d208ec41e409d8046007c026827d013e021425785bb03de05ac2d982f7004200242a9808f0a720f5409a827d108a20b42f687a5013a15b2047c0130b21013600f84af0012033c064829b08aa16cc2e58023003e0024064808f019e05ac1c280a9053612bc22a85bb03de013405a83fb0186093c1288e6c8187283c72040b582d614c42c7816b049e14c2054c83d0a9a20ea04fc54d0aa22152042c8910aa6213a011c021003e00240118085013e030c1558009095e0f541c3859704fa02a442a8845108e14143ba8675016a2c6408283fd0782212c0f789791f1d04164bc8f98816b165c05482ab001212bc1ea8131016a3e647028a2d20b23f9c075c1f501b30eac28540b580860aac12082ad0d59027e00484af00460f54010801f04ce033c04f80d904da03ac05a8f8281d700841c38597003e008c0048267019e0364057888b0a0a1dbc37d887f148a165c22b888308b6110a06cc009095e0f5404f859701b229141cd8457111622041e0888c81b30d6c0b580ea810b0024257802307aa008400f816b010a099c067809f01b20d6c52280db01d73aa421d80871dc9036e05782bf10bd036625789b8815b021c7424085895e16ec004802307aa007c22b808506b60d543bd4085895e16ec22b8021003e165c0428f07015a0f740fe839b1d320d2c41540ad895e16ec22b801f0012008c1ea8f271e0e10e401083870b2e373c1b68f1d015a083c33a87750a0a215413e834b00ea20ac1d581ff1e6102b64348b850735021615f88dc804700841c384af0012165c04280ad0b6603640678855108e14143ba8777211a19d441f83a30bda008c41682d9061617d40ad82bf163201440708281054a429436181f90235036625780ad0b7610e42d9808507b6008400f80090b2e09f4053834b01920a6c13c816905fa036406d82bf10d2206c0ff81fd0bad036e2de816b1e8a171c2e58fa281b30e1c0ad816b07360504445882b10d22244338866d0bf210a438586f508060f1437686af047a0b6414786b70b0207dc1288f44815b007c00480ad0187036406740ad85560214010838702b6007c2cb827d10aa211c2fa830b0a0a1dd43bb8675015217b4011882d015a2c644bc805102d63d14783824504920b24361821503f2082440c40ad810a007c13e8021108e17b4011882d02d602b47a2824f1cb502b600f804304fa1de44e540a9870e09f442a85050eea19d41858eb907360514073805103fa02b440c40858042056c00f800902d6099c18180cf0152222c0578eb904d2030c06d80e701d620540828211010a20f2082c16b1d52078c5d385970a4e172c44982e72136170a075c16b05da0a4419d81f281b70aac44583db070e3a640a090d30cde19c476c861f0e16036c29381050a7203ac4484105895e165c2d88893020a06f43e640db82d63aa42578ee50422111427d84390c85030e257816b0b6621a411d80c3107902a61ed8387095e05ac2cb85050ee21c2c0548eb91d520e6c06d8269074616cc42f85bd0b8e3b9429c886701d710a42c040a982d602a4057826d0f5e3d140118045106d036e1c385050eea19d4181816b1d723aa41cd814501ce01440fe8085015a011440b40ad861e0eb4165408582d60bac165833904b5008600f816b0b2e1f8c3f7808504fa1f5c1828553011a1dc432b802101d61e6c055842b050e))) (q (q (ReplayFast.packedGroup 6 0x1c3a9802300a201fc047883f04fa029c0628675061617d40ad805d02d60c4c10282790e860d0414b87f7105e06f40f9880c811f007c131805d0046154c42f811f0aba01a4090407f8562002400f8263000e1d4c185847900ba1394011805120ee1dd433a80c50286029c13e883f04da036c7d3804309b20ca408f405d8046007c13180090ad6217c03f805d015602642f48869011e022441f80cf0aa6008402180b713223b12047c01f04c602ac04c85e910d215ac42f80af011e154c00986e3107d02be055801f013217a402e826310b6008c057814b016a3cc47f9804309b226447de40b590d20b54275805710c902be055801f013217a4131805d10b601fc770815306320b5204cc0ab00ba01fc00f82630ad6217c01184af0012026441f80af10d2154c05a8481029a0f6443080211dce10fc76c40b58562007c131856b10be017404c883f004602ac05788690aa6216c03f8009000e033c3a9802105c6010c05b900a815f007c24685eb063601d2055c05d0ad6008c2578073013215dc24685e7008a01d204cc02301120534045c27d095e035c18a856f002609da044c08b00e901fe00f826300fe09b441f8023011201741ca84590902131c045c313008902262b58009095e021617883d880ff029c00f82630ad6217c011807306da12bc1d48395088e120423f84c7009a0114189857680bb0874011402f849e3862011c02f0046122c039402f805e008c105820c805f00bc011801f00fe021401b805d0fa60ac415b801f05a200dc0cf8227104a202423784e1105241a437f849107ba0502042c01f04c6206c0fe820104163c0a03fc02f0046007c1318dd11b860b0440d81ff0416372a02ec2c103fa374201bc01f14f100be03982bf0046007c131848308fa00dc42f8861074e083440d802f07820fbc42e402f805e0c1a01bc4af0012290a011c07300460e5402e801f088e11fc240847b10fa1f7c1ba88770602021401b850b103e019c01783fd07f60e8a011c39500ba008c00f84af01da01cc1ba844708fe12041808085006e142c033807f0732137c044838b053a130c26d82ef07de0a842a082d3067e13cc410408986b213cc1ab4085803e098c25780090aee033c0298085108e008406d87e2810b007c1fe82bf02c90176039801f04c6216c1ca8085103615ac42f837508720024003844708fe1204434850b05aa1d4c02e8dfb0112380405383fb05c502161ca808b01da0212045c47f00e5021600f826310be0024003839502aa1d4c0ad816b075a08a4406820d09ca12bc43480370bea0c2c41f8577019e02bc2a9852d1d723aa43bb81e304d20572033c01f057e0b047994037841a0eb485280370a05014e15f801f05823a6a011c01f04c612bc00483950612116430e847f09020dd406480530aee008c026885f108e0afc010402380a6019c00f83090c3a00241ca845909020324011808480a7019c00f83090c3a00241ca8459090203241ba847f087212bc13e81250ade03a41ad850b00fe02240458052810b0ac400f861d06ea0e5422c847f087212bc04c81f5041a0eb48528503006e0d6c2bb80851d3236f4773803f057e0a0a04cc01f04c6142c04c81ff103e206c18083990a91026600f826301123b8c16081fd1035019e003809900621d9c0334023815609b401189188133019c00f83090c3a00241ca8459090203241ba847f0872098c257816b03760e2428580bb00a6022403f84c5021e038408e82990a86167405a83ef0235022600f8dfb1c2238046dc8de705822e12033c007006a02240038035003e0c2430e8009072a116424080c900ce0264267801f0c3a0dd41ca8459090210e428a836f041a014c23b409980ce001c01a801f06121874004839508b21204064837508720dbc173836505620fbc09380990e6608c21b7c01f05de33446608c9f170a334a1b2c16b0882323c64684cd19150d3e1a7884286b7130c1c5435991160d9443a4357903e208c1b2881c844f007c0f4822686ab007c168415782ae16d21a1c38116c22122199c2b104023142198c4d706470ac4810431784de23240c9430f858608fa017c4e5005d0c36049905a860f19747004113937a044a158c2b1060e0c261788394860f0d5c1ad82b10ad60d641ba8fa886030afc1608f1e856301cc1d483a7027a0e4c1cb856b06ae0d6c1ac84ab1f523eac6f783010126025475e82b11e150c061ec83d30a3a0fd2017c1ff005d0bf65418f0a837705ac0dd42db8a46007c25841a58bba14dc16d81a51ef90bee6ac8c5f034635aa17bd06f0e22071430742d990922ac416c42f1888e01ca177c2c10ead0bb616088bc85d30fa454f4231998a31f41188ca285cf010402182e7079217546d542e780820cc216fc0410086370216dc19b0a6d0b660d184be859b0dd420a8072834f093c499404f886e1c2c32b804f034e03720c2c00d03090abe46783ab131e01d40a68458852b135c6af429187d21292147c36d1a0109960c9839704c90a2e0ff8d6c85071364805426583ea263a12dc3f71401096626c826f05820c8a124c095023109161fd870484730d5c2d44237803e421211ac3e3126d02fe24380bf02a505e637b8178836f0a640db423180822762117c04103fa1252116c03d204108961ab85c0843b0ea40394217858a1712108c3e5042108561ad86928423) (ReplayFast.packedGroup 6 0x142a113c0851189087e0428688843b000c367421b83fe06d210cc2b105ed001e00383ce834f0ac40d34207856208b2102c2b10d91080615885f082eb0ac40ba41f3856208ba0f7c2b1203d078e15889be837b0ac45754129856204a20ddc007065506e615883c28143001c05041b785620cd20dac2b118a106a61588a94833f0ac40d4419785622b520c6c2b1201503ee15880fa82e30ac42cd416b856210d205ec2b101790596158872482bf0ac44fa415d8562159a0adc2b1131105661588a2682ab0ac44ec41538562275a0a7c2b10c91053615883dc82970ac42e041458562227a0a1c2b11395050615889ce827f0ac452c412785623082092c2b10ad1048615889c4823f0ac4373411d85621f2a08dc2b112b10456158896e821f0ac45484105856224ca078c2b1087503b61588c0c81d70ac460740e985622fba070c2b11449037600390b281b7001c53d40d98562182206bc2b10c090326158902a818b0ac482940c385621c6a060c2b1207902fe158871081770ac480440b9856212b205ac2b10e25000e1588002815f0ac41e540ab856240ca005c007001502a61589030813b0ac4826409987b60f840438ef4811f10dc082408b849e38ba029c74100a5022651880b2810b0ac430a4083856240da029c55700a501fe20781ef043101a60cd806880e316f42d2406f856203c2036c2b104de0f32034c2b113f1019e00384b080cb0ac436286b480bb0ac43004057856211a2029d00d1ffa0da45be8190809f0ac41a24045856227da01bc2b10ae900d629083bc805b0ac42df402b8c2600642bc855480530e5c16c4027800e1992011c2010562065a00fd04b0321001e00380728013057c6d1400780120c7c003401b856241ba004c01b000e0024039847d09160e4200dc073000e002423e848b0229004e02086e4800f008c10e805d009e007c003807300360dc41808029062600ac0168027082e03043a18279006a004c03484d1070201b2013c02300e600ac0a6806f00520224027801f00360dc4180807f006e0024064829b004e16640ce80b300d900b6011802900e600ac0a6808909ca029c133804f003e006c1b8830108ce01740fa803700a21f7443584a105fe05141fb867506961dd42a585e520f20d62015c05d00520c4c027801f00360dc4180807f006e001c13b817100260a6c01a84d100d201b40cd80c2805300dc027801f00360dc418080730052014c13684bb069d00a600f8073004600240a680cf0816187200dc07300fe00dc0278023003e0ddc00d819b00d20bbc015826704da014c0a68431005201ba015c03700ba07d43058192803701cc02e802302d6011400d8171036e05344f1401b808a0174115802d06ee01cc03f81f5006e013c01180510862014c136818d0f4a1a0438380570502004c14f884f105a10dc127801b00d203740da802b0cb201b43c48621010612fa00dc057006e013c022805d045600b4039843100a609b40fa818d0d1218ac1bb802300220b9400d807700e1015e03f804f008a0174115802d00e610c4029803704da07d40c68687205e10f434087a506ee007c0b590990372004454084c906020bbc427867709422a94214821a805b0a94016404580e600dc027802300a200243fd8085008a139402b87cf05fe0194133826d04de0af40298675019e1dd42429079100d0196011807300ae01bc03b8085008a0ddc03f805d03ea00dc027801f00121fd40328053059a0c0425084b907ee01a401480c880cb01740fa8037009e007c25780a704fa09dc0c689bb0bca004c3448301096e15ba02bc037009e008c0a6848700a6022c13687f4808b01cc02e804f00ce011402b848d00c902163fd807300ba00dc027802300a205ac19b83390676081c189814f0636019c3fa87cf00ca08ec136826f04d20af428b87f30ce212cc261825d0e162014293857e80ff0d54027406d809e007c15f82c11e5901a6027801f057e1892032c803100e13ac3fd4037809e0afc01b405d8046017403984c709160e5202ec023043a01d2027c05d009e02ac03f404f803e098c027883f00fe152c02e84e5004612bc004800710d215dc2b885f5011e0c14009881b040a081c03682d700d2019405f806b0f1602e442d850320f202743fb80a9050e1ddc11186c280d3007c1318869011e206c02784af00fe15dc02e80230aba01a403984090c39013e03f854b00ba13940118051003e098c004800701320c84196808510ce02bc4fd813f10d21d4c0478479103641dc10387710eea1c2c33a80c5014e09dc0b8829b052e1fdc05c882f009e094c10f408580fe007c1318563010a21a2057c07f00ba12bc2bc80ab0add026600f826300fe0264434805d01571794039409980fe152c02e84e50046014400f8263095e002400385d10bea023c40d8207010a219c2b7813f0ea6056c23c830b20ee1dc43ba908d0e1619d406280a704ee0a0414d82970d6e02e4417824d043d021602e8023003e098c047881b040e01fc2a584e500a2002400380130aca09dc42f80a708e202140a6875306162b82042c4af00120214011805d003e1164467408f8ba20174075802280ff0174011801f00fe04ec06c807f004601ac039815900ff017400f826300fe21a4047850108ba0aa2047c05d011e008a03fc05d004601fc047c3ab00e901fe004801f04c6)) (q (ReplayFast.packedGroup 6 0x3d9c0ac826f12da0a5c342408b8096005c6ec87bf00c308dc7b3405189ae081a025c05108ae2294030804b013e005c04c8091011502661ce81470117022c0378d2e811700f40d38e1f04ee39ca028c2db00a1018e01e8d2480a30af400b8d3f034e38c2025c01700960144452845700c237c400b804b00a2115c452806102be35a2028c2bd0096075c69d404b802e012c02888a508ae01840318d051b6a09b40e1838f1c05018e452845700c207f4020815902be34ba030c09501c9014602582bd00a2075c67d405183fa01040ac815f1a49012e00b805100c2229422b809101ca012c68281a71b41012e02081fd114a0e5c048845701ca029c11b81c3011607a40d38e7504a205f40bb85cf06f60de433d867d07ce40343198ffd0c620dac031864f009611cc61c87028117361c1438d8480c30af400b82e701323722028c051114a04f400b80510122115c45280e51aea069c7344051857a005c030808b1b9201446e3408b802e0af4030808b00a202660af8d3e81170af40454061814e024c02c8a2080a311442919006808b0104119403386fe0692016c4d703fe0104092826901c207cc06c8121008a079c1818729033218cc61382b30bf9005e01680d5002e00cc04f8457114a0e5c2cb80511aa207fc4ea82371aa901461cb803d06ce0a3406c808513fe1ca47fe869f07fa0e5c02880610142246a030c1ff09ae084c1a384f909ea064c04686d1044100ce0c8802d1dd606440168d37007a03541468099126d005e0168191002e229422b8397044600f406a8017114a0e5c4ff83fb000600b40194017805a06446e08eeb002e00b40c880d501c207cc37686cf032a02644d18ef700c2009c77888cd1de9005e0c8802d1a6e3bac01c80d50b2e0e642ea857b13fe053c344801681ab03540168231114a027c22b83a51a9a3d247ad803d0baa07fc750827d0dd508c601681911dda3bac0818ef309ae026454f40d5805a064406a88a508ae0e5c118822399fa01041114231805a03544528457007a0e5c0c882231baa0c146cc83e30611088e0fe826902b204bc1ce81c580b625a206ac02d03223bb416f8103053a3bca035c26f093d00b6111802d01aa22941cb8457013e01ac0e28091046235b469581ff05a107161cb839d025e051c11881c51a5508c60f4803d010a27fc34f83fd068e3b020e2c26d07fa1942035c0d5005a22941cb84570446027c02d839d028e01ac11881c3122e14942e783bf122e149413083f313520714506423183d200f44d4808513fe0f8c34f83fd068e388206ac02d044622941d2809f01aa35e46b384d7055a2a7a06ac223005a22941d2809f01aa067c7d540d5805a088c45283a5013e07a401e89a901920f8c34d83471cd500b61118191005a34ec1188d3d1a22035411b8d4484630e9431e8d10805b06440168231007a38b4042867d1246070c7894231807a0a34382893707f60f8c11b8e38805b088c0c8836d1e160db401e81e91c5e18f401683ab1e35088e13988a5072e08c411182a5008234042e48cf885c334ac168c26d07fa2632152c00313fe0fec11b82d11ae109ce0c8823119f60104042868916ba08dc1378d44846308c44528223007a0e5c4ff83fb02be08dc00186cf1bee0d840e182e0846306440ebc1e9007a057c0e182311b99057e01e81e902be07f4344869f0326075c11d810e844709cc1118307020604d41528d011b6200f40ac42a5808205340428d2b1d821a7c15243079bde053475e42738322088c1398457114a0e5c09e80911bde09a414bc12f073909ce6e28f0b1a7600e408180851e221a2414b812110a232b478782731e29088e11188a508ae0e5c02d839d025e09a41838d0319f2040c1f18d0706130d8436680e8860f09a40f4803d060e00b40818da300120f8c2e74269808209a2183c1e9007a09a46cf83e3049e173a134c1fd0f7a0322111c1910445022e04581051a79088e111846b126e0f6c1f180871c6d088e0708003035700f467d41a587c6244a0c8c2bd02ba03b4019412b864e0dfc329401784d2005a030c2371ede070c05981911ee500ce11b8f53038611ac7b9401787ee099c064907d051a1ca40958399040606541b3806300c20ddc1dd812f00ee005c11181ab09660df40d280331d3d06ae0d5868d0d1e4234397808d0a2613da182cdd70206376a17fc4a905ef288c36b83fb09310a1609a82851bed047626b811c85cf024c08c42e5846e3992171c2371f810b661378196833f07fc0cf42d7857e104a15ec2bd05ae0b6c078815d1b0a009c6c342d7857a0b5c0ae82d485af03b4168c93707b6021c48b40d587c6035215ec03b010a1ab434f867d0579033e29182d1072900ce0198005019d0b5611b8d7085a70a3412242d1872e26a41e889fe857b0afc61481e90482062c0eb42b7930e383a0cfc4d7033d0ac628a83ab0b590ab61ed83e1010e35ea08ac1e902290a960f48346854303840a5429f80860afc10d429d855a03a214dc00f001506f626b81ff03790a660218322852f066c10f812a850f09bc12881968507093c61d4281810a1a7a13ec2ab0369078e13781e284ef07fc0ac425d84e202a2126c57b01d108c6128810e80570e5c1bb802a845f0b040c6422d810a1ab2115c51d00cd08a6138819683230ddc301417f9ffa40342ef8191031e099c0fa817f125a) (ReplayFast.packedGroup 6 0x98c152801d0142114c05e82bd0a420f5c1ed8308817b0d8c2a582c50a3a29cc1cb831d1c2e3a9c2c683e9017a0d82162c45307b2108c2418a728143114c08c8eab1aae00f405081571eed02862bd86ad217e09c420082ab07be028215ecea901de3d1214dc37f0ccd098e13182b70661098e00e829b04bb114c0a3839c803b00746a8803d1e82005c14682230185007600e82631a9d007600e82bd09ae0cc401e825d07fa251468942bd9d3e0ff46a5803d0e390a0679c80ef002e3d5200ec01d00a2353a126c28104990ade020803d19f9007600e829b86620a060218280803b0a9414d800b0662010401e8cfd1a26051c1f182b31aae0b046a481ff20b2099c50080c707ee0074546834c8567115c1ce42ad807a3542152c4d7040e352a150c8a5072e295214ec37f04190a5e7aa82331ba9096e133825a83cf051c0f38074852310442da428980f218dc06c422185860882143c43f01f902ae16080aa843700f410d4281807a34da134cc3d0185098e11880e884bb081c6934231807a15ea117c9491de508b600b84d91ec1089626c8f468447136426b8f7080530e040144221887e06e210fc0b914460ff424b84c0842f10e40dc40298052294a106c3e30bdd079e8798714815f07a405741d381c227820d4c1fd0405068e0fe86a8829b07a40ee41458586167a09dc24f1cf104761c182dc81432da4062408d840e01fe26b84d902063efa02bc6d30185006e0d1801a807f0b0415f8e9a805b112415480188043088c1278230800f0db40e980070206008411b8217005a37446e18dab01de372a016c007020600fc0038021042e00b46d78549024d00b611b858501de0c946f04021805a001c08182171b9600b400382171b86008402b402d800e040c016803f9bce05046dc402d800e00b46de82931b5d00b6003810309ae088200ac5d30029001e0818007023a00b401f852100fe053201fc02d023a001c0e982171d323a6c12c8e8c805b0474003802d007e148403f8103016e02340fe8128811b3aec75a80a1028900fe0d4840f005a001c07382630206083408e83bf06c60afc01f81e703fa25e45158267061a04ec51a8471080e1b743ba811f0119079e15f8f9f03030604050c61b044900fe15f803f0f7e028408183331f4106a6081811d007e0afc0d48eb904363b820d4c2bf0f7e079a016c03f01ce04740038103026a0bbc016852100fe02dc0c6402d835200b47e2811f1f0500b63df8f85005a3dfa0d4cead0f7e3b120a6c2171d3608cc74a411d8376085c0038103029a04747838f3101de3cda08ec007029a00fc08180850d120474143897b1fe5047608e8f9e829b001c10b821f029a06a4784421f807e098210bc13d14e5080e26c822e800f148c03e800682c70b0426c8082828b0b140c040a1807e022e26c8322800f040c003406984da00da01ac22d0481001e01a8069000e074c6dc4007800e058c01a8069000a04647078271006e3842034c035000e01a404580050232058c0e98ee104b23b8a045c03500d2074c75a4069829a00d4003806902c63e7a034c1a9000e001408c8fa1006b001c150803500d2074c6d6406982c637741388005023200dc6ef40358542001c01a820302c6085c13780a109aa051403483f702c600140e983af1b6231c428e845f0115085e0e98dbc8407074c6d740a1800a04640e98dbe806b01bc150800702c637ac1388035028a0fdc09e8374806b001408c8dec80132144830814a800f0b6c1b1800700120c147b88f4101423a94049803504b23dba050c36305da0c12004c0091ba6377c0778280801308cc004402d843e085a004cf470406002c04a80931df20a44755400785b600b4005809304ba379c0048da31b72203c0508c7f000e117a12ec093012a097408f8e5704d23c0a12ecfa11e6609747714287807e0b0c0a1425d807e0314817843d04563fc2016c2db00160254049802d050e135412e80c30d5e03bc24e8dab049e0c3a12ec4d51b5e370c161825d037637aa143c093012a37b46e88a2d1b7d00b600582db046602541438289081a0dd41cb802c852300fc0ac428989ae047478481e31e6d0a1e08e8f08850336b413ec093001509ce35788c283530b0402081a884d3093c01f82c3044d098615f81a884670b04011423184a63d0a111ce3d04a23962110c0c30c36030481782bf217e0adc6f5421f872e42d2109c2c104350816137803683df02140b0c6890d3e0582092c12515b207ca0f3c0231d69075e31680d683a704f485a41c5838a25b20e0c16d002d05a626b89d0811f0a240474129808604a2012c0db083207040b480250091032e2088a0301960f6c38041cd8086071e15f819d849e089a0ccc19d043207340e9842c822b00f408a41919cd20164730415f82be066c10c81d3039a2862087c0011322021408781cb1189000611c800081ab0354099415f82be0c8a044c003011105f6140872c82bf08140e3833c829f08dc67141218082039610f864e81ab14f4043408983de1b3c04440a19b721c9c703408b9b2a36dc6de82911b7502260ca808880c3099c1f8401785b6005a025c52302f5005e00b804b00c23bbc02580170116027c7b181ff09ae115c6a7803d02b23a8c5a0818c813305747b340618096005c0ae80608117005c025808b1dde22941cb84571bb207f46a7803d046e)))) (q (q (q (ReplayFast.packedGroup 6 0x147404083d8830300cc0c0820d18da047c62b825b18ba05740dd8c6a84b7114c03888cf18b603bc633420d830200cc01e891f09b206ec0428cf70d121ab412e418180660c7414d830509b2351c0ae80ad8376364a019c0ad0066016c0c08c63007a039413241818066016c0c080ad8066016c0568d891a36136412d40ad80b600f4183891e806700cc056820d18c600f40018265810a1ab434480c3046e33ac12ec26f207e07440c9420d815a00cc10684d704ba06941bb837d04ca319c63282370166070c635819518d209bc129904284cb0f8c072893684bb316401e823705a63252106c0ad00660bb41f1891f096a08dc63540ad806602b40c0c18109ae0c746c182371b0e05740908d3f013e34120c0c91f06c60ada056c03303020dfc0d280ad046e34841fd826f0b260332056c37f034a00f407280cd0d9e0fec301835f07b602b20c0c03306fe08342ea825d1a1e1d64020804319f2060468840ad846e02b2054c31b072900ce01980a909b2362401e8306815300cc054825b84b633b463182c1023e00f463e8143031a328c0fa81ff055e339a12dc065123e36246c282c1023e34140138d8702ba34fc1bf826f207e0b3c35382651a5d02a648f8d1a805b0eac01640338152096c26c8033053a094c26c81a506fe32cc67a815d004e33da14ece3b192e348c01d815d06fe3a2418180271d0d096e05483210baa0a7448f8c6d18ba096c62d43218baa247c6888d231a1e096e0218061018902a605484d906420f8c0d2893706fe039463640a985360bb41f185d5123e31b462d82c1023e02a462b825b05710bb648f8c5884cb40347fe82650d6500ce26c82ed006631b465982bf007a089a176ce3b1a460bb419743258086089a190c4d91a46325c18ec03d0b710c6e226802c86330f8c01e80e5018a089c37686470556044c5e642f799f2047c691407d8a4201f215dc00703763b3a15bcc63053635d200fc26d003d0a5e06280c90582277212ec03d0eb1096601e87c8840726740f941ef82063eca004cec11d8a00246d841e3808200f468041dd824237f20d4ce091dba11b4795410d9f6e193c6f840e5807a0a32065c03d03dd020628c80808143024408640718122097202cc00700b1011604980ca8027004c6e980170026377c15b801309b201142f98dd6808b004c1b182f68027004c0388f3b008a040c7a04071802e004c0388103023e0a5a038c11f1ec1004e03881c30026005c050804101ca06a47bb40a1804e01c603881dd0142078c0ee80411e723d0c1f082370b423d120f1c01703bb01c40ee81e300273ce40098f4683c70054020811f1eaa3dd400180e50d9e3ddc4668f6d016a019a0eecf3d023e3da205ac57b0d1202d41cb80190892156c0fa80bba12204ca05ac0d90a2a0d9c1bb841f0c2607d42ad82ba80e3001c15681bb000e01c479d8f5f016a005c7b040b5800e096479d407185b602d4115807109b23d1c7bb8f7504de193c343902f15a63932038c04103c602ec839869b0a2a3d1c160820303ba07d40f082bb09c6174403840b5816a13647a38f551eee3db40fe826f0f7e0df477c850914c102d60038041017e02e438386d703c63d1c7a285351e7e02d41018a530a3a07d41cb85071e86143425e41e3808207f40f182031eed02d606186af000e3d1c79c8f450a6a0b0485f8e9d012602d218acea3000e3a82189c08b1fd90c3e0458fcc861b0cc47e9430b8646086e26b821a859f100416790be825b1b3c36c812c80571b643a3802a8423094c10841bf83d206fa184c24f047106ae02181aa860f13647dc85b919d900ae1fd90f10056419a182c37f14e60e5c377429f89b20a7a181c21d0c050a9615280868513136414442f7808a0c12030c661205e018214fc28903d21a5a089c4390225064626c826881ff064402d8e5e8183030418740618c2e0b0c21f8a850482018407f41e581c211aa0edc103000e0a7a03cc079008200d40ed805f03ca15f2176d02f0b6d0b7e21c8382821b051c08640c1a05e136406042d189ae13647f8427384e61bb2162c2f703f10af64ab8ec2855b00540228f5a854b0f6c230429f808a3d8a14cc0451e9d0a5e0228f7085230b0426c822e82fb010c0be428985820532140cfcf14923392131c0151ead093626c8206846700f4001422f807a08ba07ec8c701f9053601e814c845f07a402b421b89b23efa0e9c0371cf106de22c83a921f10116272804482af024c1484045836e055c00b81c31ba638f479c80451e8506de1b6801502ae005c79d4181828e0aca0abc01502ae001c79d8f6109aa06040ff80ef02523a844e4825d1dd9055e0db815683033d8479d811f1bad055e00a818103a60a5c1198dd902ae36620e9cf691bbe3d540e98e4c83033d847a48dd7058206020dbc36d002a3d8479d82c1043635320abc3e312fa06da09bc09508a6055a025c5cb026d00d601c8288802b007400a804b003a098c00e8015006a016c050c0171e7900d600e8281014225a200ac01d0446093404a822f002a14840bd40158126025401a82c10532071400a8ef6806b3aac7bb8ef904e2010c15f8034849b007412682639e9e016c7b1424d803a088c152829900b63da40e280ef1e79028614f8f38802b100400a401d803a0b6c0508223055a0c8a05ac0b5201a0da486c85ee817b07fc27340a1849a) (ReplayFast.packedGroup 6 0x68c3548d6d1a0207d401480430016233c1d58d3b021201d201ac01f0036003401a806109b20124035c03312763602030c0331b11012600d84330486064201ac01b001a00cc6ba401f803e00f400d800d006a0a3406b808500521bb439f86450d121ab47dc8e6720ea3f140138fc304a60f944b88bad0a66230c11380a507f205e48344035807a022c7d8401f80360034065801b001a007c019c05b001500a626c8296803f006c00f8033004a00a2019c03d01163f3473c8fe31fd6039436784f08053160c48f8fc6803f007c01e80270625009600681b308660bcc12f82a30265007e01e800d00d9006e014801f0036009462f803300690096014801f0036317c6698025006b00f40b280851ffa1ab483a8034804b317c01e800500923344081823719ae336426b81ff04ee04841498c9f18f232b462f803d028e009466c826f0eb60aac5418337068209e43784049807a0a341228035846e3362014c01b003e317c66d803d058200a404286ad207e06ec66c402998be00f466d82c10286327c64584d919a600a4668803501b632b421f811c806b334c66d811f18f2317c01e82c10286327c26c80050206335c0ff875b03be09bc34e8cd900c210640248cac805300f41608143193e047c63c84d9051a02140c682210db21ab40fa8cad09d211b200fc029003e006c0818007006a078c09a808501b20564344869f0c66063c0c981a104de09ac046823700d637dc0868fbd1ae2399460a8c170422037c26b81eb00f100d60818007074a02340a482370c320e54001808508721bb434f86ad006a0f145df815d130e3ef2077c03d01de35ca035cdf502423f0201acfb51cc20d4c7db4029803e00a400d803480ab01040d5403580aa078c01a8113022e094c6ce812105c900d612488a502220e5c0358d17006a3672035c0850d12094c11382ab020208dc086405580d6345c72f803d00aa38b40ae82e480ab092404f88a508ae39847318055072e286c0da8b411c3501ae035811304a6045c094c043007a34ea08bc22705b20afc11b8f1482273c4c0ae82e280d7092404f88a508ae0e5c0888113007a359c6b4806b05a9044e129808502aa089c15586eb1d823afc0898160822309246b78fad1f6a00f4001824505c5040612982d901b218cc06b8645010a08541f2811308721aec0528161022e0444097812903fa04040f941299bee059c6f94113800a035c322821507ca044a055c3ab03cd00a600f801b005200f46b98d171ade13640554029803e006c18580850d12000c39186d902520c8c26c8fb100523eea094c0850d12019c05d814b023e04a405a8fb08177019c1d588cf12b600640fa847f0552156c05d414b9bf236746fa82c104a6089a00fc761003d0526021803d03c6186469d401f8036023400f4141986235c2046c08d1ae6047c1474129823e04847e240ef9a5603bc6b6401f8386007a074ce631f560b5c788401f803603a40b68d731a2e2c6c58f8d6709b20b0408f8d010252010c69d814105f635ac00f8d2b03ce0e5c1d5828b068505060138d71208e07d40ff895b1ad904a60c6822700ae07dc0fd8247049607b2074c03d0036022c19180850d121ab412e80271f8900ce0028118803704a400d803301d2040c11b81490282319c63582930242317430c8c568293040c6488c9505260484642861918dd05060a081030eda081c26b8cf1024231fa0a0c103000e339c675814105261864658414199d6048463e40e9991a318401e80e919ba0c8c26b814f19be048449a8c7a81d309246578141194203a40ae8ce2825300cc00d8129020605246368c670baa0b0408f81ff18b6315c1d28641208e31aa0a4c03d0292022c64b4149800e040c01e814907c6022c67984d702961c5c07084390c4e320a0a4cced0426339a094cce5049a3182074c45102ad006e00d8129020608dc0a480e90082040c1b6818119f2341c685825303fe0c5a074c08506461a2435680e904ba363a0c0c36d038634220a4c237020600f40a4808500060c8c34486ad01d209744f08e808293040c003808506461a2435680e904ba3f9a094c01b0066060c0ee8d7500b6175469681811af2135c0ff81291a7a22941598149028e0ec20c0c1dd1aea0604020820f013e340a0eec451049234f40a0815d1a5a055c6be4183803600cc063c03d018e17540c08183046e0c320c1c0850d5a1a240ae826f02420b6486e903f0326090c0ca82ab03fe060c7658f1b1bf607c45414181846e000c37681c30caa0f1421c88cf08d607747eb40c7807a021416d82370d5a39a47e5826f15a60b6c0e18fc8803700cc0c0801b0206031c69182f71a3a175416083a503fe343c32090471a41031e0818007018e362452e8d90818f13641b9811f0582040c0038d051b060e940ff80ef1a5e411c3208d86803735fc26c82c1023e340c1008d7903fe03bc094801b0d5241646968d3d1aee411c00282671402051c0388d7d07ee031c6ba894315fe254c6bd42019a32047c68182c1119e10e41008d7b004e2ff46be8d750b4640fa0c0c033030102062088080806b07f401a4181807a06040038103041a000c10389e10b0508360818c41040d060601e818102ca02147fe86ad03760c8c26c825d1fb5060601e830f007a000c11a808b1ce104f609e82cc8067060416d8032840308041f485ae8103)) (q (ReplayFast.packedGroup 6 0x248c13a801280631364018804d1f3633140e18f970016394c6ae800d037e3cf2026c11909b208ac7d280a504a63972018c08b020613640188f9105b63e1a018c4d9011600c466782db198900c626c8031119e010c0268f9b02f60ac43e48f92809b10e42288e5d1aca0afc0dc403189b200c46f682db1bc900c626c803102161ab4026809305b63aea026c95d1f36169c4618f968063010c08184d9014e02340188401009a06ec72d40318262001402180d913fe0334319864d072e0ddc058839501a210e4018815b00ee074402f408d8262151406c86d90c9a02341b580b1072e0e5421c89a9013603ea046c0a702061004046804d9f3608dc026408d83760b6c7d3408b8116135c26c8fa1011a3e547bf805b00d6002c6af800d1cae3d040f489370cfe248c0bb855f1f3901ae1ed83e100d5023626b84d91f423dfc22882491e06010c00380cf1f15022e26b8cc881030e9c18f407f80123d240e08fb080f3002411640758332022a036cead1d5e01b40818eb480db135c1b689731b5d01ae0438f9c80cb3e340438f908073356401c8de080c30f84303401d803a3d22027c1f31bfd012e0498080808b00ec0eb8bc8806b094c02d83e906c2293c36784390c961abc1a4403384a60fa405f811b009e17bc032864506fa023c05140258156233c21781b6803f01044ef401b808600f469f40098036007c01a8237004a040c006806f0012011426b8d6d1cc63c447de82bf006640146f986ad05be189a022c237001a01bc0048103024a01141428627089601ca022c36d1b890026081800d01b6186400440358036007c012807f02060034092803501b60bbc0228d6d1a0234ec1498140808b036c03f8103000e00f402282dd0cc60184149804b0c820e946fc8d9d050e37c2030c0071f7e07bc1438e6280973edc7e282871cc901161b182091b8a07fc1d2875b0c821d7201ac10301de01bc0458ec6806707cc1a880a4804b006c00f800d00b2002a00fc01b001a007c019804b09ae00946b68e63007a059403780c51ffa3b04817825d01b63c4407480a5118610e412182e30312292c6008151062203e2012c01f0066009411b8d7102420574680809f1a750096025806f006a009400f80330036003401e80c5010a40bc344825d046e39940308f15057e104c46184391f8230040a885cb0089018607381f90015012e00d800d027e00d400f80330036012c48f8d6d03fe34ec0068249114a036c6b4839705c1012e00f80330036012c69d800d024a027c680404b923e00d600f80331ace397c01a84d71f5608dc7d781211bde027c4678f0b08720afc07e9004806b00cc00f801b001a00d409f8f0a808b146c08383a105d6178c1654035801a04946f7806f1d7a012c0f08045150600d41648243030e292c0714045858e0112025c00d035e06140c481ad01a62a0c17a80a0804b007c019801b001a06cc09c843305e60784121802500c200f402584d7046e0b647de40619ada07fc18b82d4809709fc01e9013055601bc01e8125010a05847888df315063b02012c01b036610cc012801e806b359c01e806f1d7a0494809827f1bde0aac17e4033803e006c030803300d600d4037800d00ea148c0dd806d051a0314042902f0d1209746c5804b1a6501d6037800d00f2010c03a4079818a0214817868904ba08dc6c58d21011a361a01ac06b003e006c219824309ae003403780a5006a01e400540a5857e0c92035c03300c2007c00d80a5015a003403540ad801a0c8c036c0430d7e01b2052c01b027210cc0f0824304fe00d4052824908a2046411b8d43072a024c6a283971a4a100405e40a582720784219824304fe0034005807500b609b46c188c900f501d6005805b1a7e036c6974035806a006a019c061003e006c03a82db0065012e049812c806700f400680cb009600cc3e48fdc80f3016c503404b807a0314817800d010a1a2483a80c90c5e0364037804b057e089c1218187031206540f0817f00f102361be81a480f3002c02d8bc91781012e48f803d018a40bc00680850d1241d40468079047e08f415581d104ce126c0ca804b014a1f2402d8f2b063239ea052c7c91fc1012e0c2800d0a3e177c2d98571009629fa03cc243040601e2046c03d018a40bc00680850d1241d404f800b046e016c7934079807a031481780850d1241d407286d900de090c3a681870482065413387c901b2126c0bf81f5035101d601e80c5205e006c00680850d1241d40658433048608fc15f801b001a01bc00f8035046e18e4005406180360034030806f1a5a002c13e805b1ae90186063801e8093016c510404585f2028201ac4330366009606a8024803f006c006801f006a01146b984d901ba04fc69d4045806a007c00d800d00c2012403a80c5010a011481786890e9a40fc0564075808603746a340459a4601bc062819705b234d43238267008a364a024c01b001a13640248029008624ec036c0dd1a81012600d800d058205a40148043009203746a14061801a35fc06e820f011500d600f801b006a00f40068061018a0214817868920ea06ec7e24061807a003401440358036003401e803500520314042902f0d1241d403087c903763fba030c01b001a00f401480cb00fa3fcc024cbfd004900d600d800d00de093413e8ed0803f006c006801f006a35cc26c82c102d2) (ReplayFast.packedGroup 6 0x26e0018152811f000c09f405d80060172041c0030105023600182b88117000c0ec408980060272040c003010602fc1919039039242c203cc003018501de012806b8082003a032c22b0055017e0f1802080ab000c4c840538006199a027c003096900960128de0809b00f40074047800602e2012c0251bca366c022c3e30077000c54f4031800624ea015cde90006002400980191c2614ac13440258006019c28e8de91bc20ba46cd4021800617ca00fc043001d006600481c10025003e1918003803e000c018800f00560064010803b0b72014c04f808a801f007c0188019001e00ac26c8047004a3e4475d82bf0af61ab485f8fa7004e06ec7d280450c76014a023c01f00620064007804d003208dc02780851dfa011c7c7404f803215ec356809b1df640947c1404d80563abc2dc8eac808f0afc0234031800600640078103006203dc026808909ae3ad41308f9e809b040c00c8078800700640018103006201dc00c80030206022400c80030206135c7a082bf033a395a001c019001e000c7578f3b010a1ab40108efd057e03c485f8f8d004e3e3a010c01909b23e4426b8f8b013e3de40e1805e8007000c010801909b23d1c6b281a71cb9009600c84d91e11008600c80211dd215ec33e81c31e0a0944026816a80430064007802b049222941508f7b072e286c75640038056006400780211d3a136415f8ebb02d6000c75b86cf054a3ab2010c01900420afc1128019010a1ab40b590bf09b202347d24021857e00640e18021044d007e00f80190082010c01e8cff1a72027c14a401f8032136401e8d648033013c01281c1003e136473880190049013e015802503360704081836d03e6134a00fc01f004b01bc004800f09b2005c755401f801e00ac0e0801f016e040c0af81b0803f218c015401b87b6021c386401982be00aa007c01b005600440328019009e0094049800b003e003a027c0550026006403281030036013c02940558032006c00fc00900a5006601580650036007c0088019004a09f402a837f06ba1b3c007800909b235944908f0880ab0064032801b00560044012802d0206007c03586cf041e000a00cc0650206006c00f8055003202040478003056a26a4367837707b601ac30980b314060a9c1158590811f13647e64081803e015404d40198036019400f802b077e02040478a55072e0e544608018811f0154081897f09b239c2040c065003e0154015801b0b72040c10e806b8056004426c828080cb006c051801b043600ac1bf801b003e0d7436784d709b203b4799403b89ae019200dc2e70036007c050802b002e0204044808f052a00ec26b85b91f1601ac1d2893701d6128a050c0170102023c19384d700d5006e00f82e70386040c00d408f89ae3e52044c4d71e05020626b8f7e80cb00ac7bf85b91f15006e11b83f3002e1c342cb8081003624dc04786af1dfa01944618e50810304a47bc80891ef5006e77f8e531f2e006c50b401f810200ac05581030142004c00f80170386017c6f080af1ab1007e04080ab0142004c081802b09b2007c027c02b033613640af804e815702ac03bc01700ed02ae018802b0102088c0af80a3827a13fa050c02b002202aa04dc5b90055023e095802a8103020401580110156022c081800909b2007e00f8f850b723e42045c103001208dc0e1805f1ef2023c0f1808985a63e0a02fc24900560a847c3805f1bc502060048079806201de12484d71efe3e540358d5f046624da029c4d91f09011626c8f9a8063135c26c8fa0802f002400b402b8062002400b802b00a6011426c822b1f850116029802b008a08ac1684045806200ac02984d9008a06ec1158e1302423fd2022c077119e00b422984d902e6363479681e9008a39f203bc00709b2135c004807880a700ac00384d909ae00c4004805300ee01e67b8801300f200b46ab82591ed901de26c84d700ee310412b81051b2101de03b8080805b06ec46784470059020626c817304a204146c6407784a201da029c02b006213640048f5500a63f1409b80f11e2d014e26c80091eaa09440ea82d880571364018800900a63d5402984d909ae3efc02984d90102040c6fc8fb91f62010426c8d7301c204547dd8067005602d47e240819ae6045401e8fbb010a1a2405d405389b2135c0048053044636440d38c4080a7002426c80890102014c09d807680a7014c127807680a7040c26c8e7100ee09ec0138d231d1200f413783fb00a60362044cf69002624d4726408189b202046c6819902ea348a040c115034e39f203bc1d5011101360e58176806313640458031009a020403b408f84923dea040c08105b63bfa040c20b114901de7848073810201ca026c03109b2022c0268f85011600c40268cc10116040c018804d1ef2022c018804d1df6027c45281e31ab20e5c50d8ead01b6393c00681a71e71013626c80771aca00f40818f91009a0b4c046c0271f4d013626c8fa5009a01846f64077838601dc030809f1e0901de0268de91b8600d46cd404d877e03843868936806300c4026808b09b2267c72e81c300ee0efc3848e59126e018439c8d9a80ef040c728405f83ca3e32026c4d9009a070c7c2404d811600c47c081031ef213647c282371f06393c1398ac48063022c08184d900623dec1158f811ef23e142288e4f119e35646f0810b0cfa))) (q (q (ReplayFast.packedGroup 6 0x3394160808319c2022400e40078052005400b8009000e00ac7ac4007800a005c0048011000e01d4009800b1e9203cc15683ab0c7a3d5a003c0091ec2045400340159ef2001400a8f86805300a403b80290012004c0188079061200b2018c07f023e37ba016c06b1b3d00a60028029016a3e1a014c0050012005c0158f571e920ab47208d4d1ec201841d583e3028a3d747768027005100ae0268d7f009e3462010c04d1ac500560228e50801b062c0454005801a00140048040800f356c6bf80751aed00160dd8015000e0b6c0028f3b1ec208147af4005800e0b6c00a8021000a3e42010c01505b6001c0268d7f040a35f200ac0150042004c0048077004300ac17888ce802b00540068031004200b4025805180f201548308239039e048a025c2db05de01ac0388df8805b0224041802105b6019c0dd851d1fe9008616d82c1023e020c0dd8065005a0b0403a80b10112362a00ac031004201d4018802105b600540b9806b1bf10086010801505b6012c0358e0a809700541608083023e0192018c2db006200d201cc421032100c603c81910c36093c1448d1480570054010800d00e2007c78080311df5005600680710042002400a81bb001e04a401580390062196a015c043007a3512010c00d00a201640048015004201e400f809f0002418430d830902de00ac02581ff00f608ec045404b80e238d2015c0590012005402880210002094403c830920c201ac0e0800d0056012c6d3826f040a01ec7084059801a0106020800e80a3017c006802100e204a2020c041007a010c01280711a710126004804d1ab100fe00988cf0029003601f800d009201740dd8047006e09c41188d62809300340038d5b000e014416080491e7600f404286ad217e01f47c74051800e0b6c7c84049800e07a405880a305823bf41248f90807f01bc006c00d007e004c0048076807f00fc006805a807f0164006c04900d20024006822b05b601441d58a7300c600fc76180831d3d01a6006804900a20eac5398ead00c702bc03c80ed1931014616d822b009200340288063001200540578cab02c6329a031c0af1939014675682db00920034004801500a232ac0de8ee280a308ac16080831d850126036800d000e32841df8009062a00be0cd8019813e003a006c049000e0034765807305b60aec180808900d90036006804900323a9475a81c11dc60b0402680508033006474e805d1a5200bc14f401980c6004c00c805b1d8e047c6d8406380f2233c229802101da018a024c049001b00340054049800e01241df831505b634b41488ed080bb0b6c01a405b80aa0104000824f1b2901660358db080931394005800d002a01241278171021e34aa024ce19033e343a01cc26f00b900760138ce28007000c00e4035809a3592014c8a50151002e00580038052000c1b68076800b026c0c840038052000c002805b1ef1000e00180ad0009006e00d8efa800b0014014c06f000500160148005129a00e471e4005800a00a404a8007006a0ab402482db1e8d01260098ee90586233c10b8d48806b00e404a80348053001404a80291c56069c69c40298086008400282bf0086001c0ce8e50800b0014014800304da005c0e94005800600a4136805d00060014014801700b100a600180a7012e02840028f3d1ca6093c02440058006029c04b8009000a006c7cd8029007a357202cc0691ed101260c88f9a80070234049808101220024001809d0ab1000e0408003003e24c2001c0910012020404680930092071402c8f5700ce000c7b285190131012612780a500b2093c0248001004102764b1896b0382093c0608fb881230234049808112ba024477f809d039a3cf204ec08d0126020404880391dfd0206046809100b6027400b82ef001202040818299016e38b412789111a7502de046805b013a02040818091002e0bbc004829900f21abc11f824f024e398a04ec05b013a02dc79c409d811a016c7278091039a3bea040c09d00b6023404880811df6016c04e80810172010c0e38e4e81730274040805b1e720274040805b016f023404880391df50206004805b011a024400f8e2d1dd60704127808105de08fc15e86ad004e0b1204ec05b013a00247bc409d80b60274046809301fe0afc021805b033a3d2204ec08d01223c2a047c1f501390176127805c811b023470d8ead00123a7c127801703223b1a046c01f011a023c04a82db1d35023e02d8edb002e023a046c01f00b602340e28009011f3a3404a8eb0811b016c498804f849e064201cc005011d00d6007803d1a71006e00b80a1007208dc0e18033006a3e0c1fd83bf0036023201ac3e1006a013c72d40a1802e00e412480a11ab900e600b8237016e001c00d803b016e0db40e180331c9e3e0c01c8253045204f475640b7816a09247c340b59ca201147bc409b849e3942028c09b1a6100ce0288079006603b4782403380663adc0038f8d14e606ec12483971f463e941608254806700cc7a180b51996003406d40b5800e3e341828f80806700cc7ce8051008e01e431880e1004a233c6b084531cb207a45e48f0480a33e047cb807700663e741d5863d1cb100ce0288d608007000c01940b380060bfa02bc00300ad02c6001822e815f000c14d40ad8006087a055c0030299028e001817c8143000c48f409f8006086204ec0030319) (ReplayFast.packedGroup 3 0xfc77c84390582293c5438ef5004e3bda00dc013002b03d41bb80528023004400a801b058200d430c80768037004408180790d5e08fc1278e5700460db40124015800a005477f82bf0086015c0f48d5c802b005400f82c100f2186c0558d38802b007c01a8efb008e40ec1ed83e1010e00ca008c0070022005401a80b3046e008200ac0070022006c03c823904a200cc121801f00d6009400a804714461b5c35782c1006e099c715801d1c3228041fb8498803b001c39a8a57217e39541ed8ae50041006e01c8035003e006a00ac24f021d0046002800b809a3572003c04d1ab6001c0058009009a3532005c02f002e)) (q (ReplayFast.packedGroup 2 0xc00380050012002a003c03b00060f8c004804d1a29000e0018f39000a3cf40228e3c8007000c00281db04c6005c7b482c10026353c01e814300363a8a001c01306da001400a80171eaa0b040098007000600fc21c8d4b170a00f474f801b811e0aba00ac0130036005403982ac8037006c003801f002e) (ReplayFast.packedGroup 1 0x180050032000c002804d00f2186c357800f000e014400080090481001e00380031ae60a0c68b400982de0032003c017000b0044001c0030092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28631 : (runProg 6 (evenMask 217) (s28631,get4 s28631 0) p28631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h50 h51 h57 h67 h69 h74 h83 h85 h89 h101 h102 h108 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u38 := (R u102 Z1924 102)
  have u104 := (R u118 (R u102 (R u101 Z1953 101) 102) 118)
  have u98 := (R u118 (R u102 (R u101 Z1956 101) 102) 118)
  have u110 := (R u118 (R u102 (R u101 Z1958 101) 102) 118)
  have u70 := (R u118 (R u102 (R u101 Z1960 101) 102) 118)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s28631 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4294,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u21 Z1164 21),Z5416,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2209,(R Z6444 u83 83),Z2209,Z2209⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7154,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z366,Z4670,Z366,Z366⟩,⟨Z1413,Z5671,Z1413,Z1413⟩,⟨(R u112 Z2431 112),Z6745,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3498,(R Z7288 u74 74),Z3498,Z3498⟩⟩,⟨⟨Z650,Z4927,Z650,Z650⟩,⟨(R u32 Z1576 32),Z6006,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2833,(R (R Z6891 u70 70) u98 98),Z2833,Z2833⟩,⟨Z3756,(R Z7417 u83 83),Z3756,Z3756⟩⟩,⟨⟨Z930,Z5173,Z930,Z930⟩,⟨Z1828,(R Z6224 u74 74),Z1828,Z1828⟩,⟨Z3075,(R Z7016 u70 70),Z3075,Z3075⟩,⟨Z3982,(R (R Z7594 u83 83) u98 98),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z180,Z4394,Z180,Z180⟩,⟨(R u32 Z1216 32),Z5530,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2239 u108 108),Z6576,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3335,(R Z7184 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4751,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5712,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2469 48),Z6770,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3525,Z7311,Z3525,Z3525⟩⟩,⟨⟨Z680,Z5010,Z680,Z680⟩,⟨(R u32 Z1629 32),(R (R Z6064 u70 70) u98 98),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2933 113),(R (R Z6915 u70 70) u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3799,Z7468,Z3799,Z3799⟩⟩,⟨⟨Z997,Z5222,Z997,Z997⟩,⟨(R u101 Z2014 101),Z6284,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3120,(R Z7046 u74 74),Z3120,Z3120⟩,⟨Z4066,(R Z7629 u83 83),Z4066,Z4066⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4474,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5559,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2318,Z6664,Z2318,Z2318⟩,⟨Z3397,(R Z7206 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z548,Z4827,Z548,Z548⟩,⟨(R u25 (R u21 Z1484 21) 25),Z5767,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6808 u83 83) u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3619,(R Z7358 u98 98),Z3619,Z3619⟩⟩,⟨⟨Z747,Z5069,Z747,Z747⟩,⟨(R u96 Z1648 96),Z6112,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2993 u114 114),(R Z6940 u70 70),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3852,(R Z7497 u83 83),Z3852,Z3852⟩⟩,⟨⟨Z1041,Z5263,Z1041,Z1041⟩,⟨Z2084,Z6334,Z2084,Z2084⟩,⟨(R Z3179 u54 54),Z7068,(R Z3179 u54 54),(R Z3179 u54 54)⟩,⟨Z4150,(R Z7766 u98 98),Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4534,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5583,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u48 Z2360 48),(R Z6722 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3446,(R (R Z7250 u74 74) u98 98),Z3446,Z3446⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4905,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u32 Z1531 32),Z5875,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u118 (R u102 Z2780 102) 118),Z6853,(R u118 (R u102 Z2780 102) 118),(R u118 (R u102 Z2780 102) 118)⟩,⟨Z3684,Z7393,Z3684,Z3684⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5120,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u50 50),Z6168,(R (R (R Z1737 u2 2) u38 38) u50 50),(R (R (R Z1737 u2 2) u38 38) u50 50)⟩,⟨Z3031,(R (R Z6968 u70 70) u83 83),Z3031,Z3031⟩,⟨Z3875,Z7538,Z3875,Z3875⟩⟩,⟨⟨Z1095,Z5353,Z1095,Z1095⟩,⟨Z2144,Z6390,Z2144,Z2144⟩,⟨Z3249,(R (R Z7097 u83 83) u98 98),Z3249,Z3249⟩,⟨Z4226,Z7821,Z4226,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4314,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5505,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2227,(R Z6542 u98 98),Z2227,Z2227⟩,⟨Z3319,Z7161,Z3319,Z3319⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4686,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u32 Z1420 32),Z5687,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2435 112),(R (R Z6751 u74 74) u83 83),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3505,(R Z7292 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z657,Z4932,Z657,Z657⟩,⟨(R u32 Z1581 32),Z6022,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2838 u115 115),(R Z6898 u70 70),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3761,(R Z7422 u83 83),Z3761,Z3761⟩⟩,⟨⟨(R Z934 u114 114),Z5184,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1854,(R Z6232 u74 74),Z1854,Z1854⟩,⟨Z3082,(R Z7021 u70 70),Z3082,Z3082⟩,⟨Z4002,(R Z7599 u83 83),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z185,Z4414,Z185,Z185⟩,⟨(R u96 Z1229 96),Z5535,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2248 48),Z6592,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3351,(R Z7188 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z518,Z4769,Z518,Z518⟩,⟨(R u96 Z1458 96),Z5743,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 (R (R (R Z2487 u104 104) u108 108) u110 110) 112),Z6777,(R u112 (R (R (R Z2487 u104 104) u108 108) u110 110) 112),(R u112 (R (R (R Z2487 u104 104) u108 108) u110 110) 112)⟩,⟨Z3557,Z7318,Z3557,Z3557⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5055,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1633 32),(R Z6074 u70 70),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2958,(R (R Z6919 u70 70) u83 83),Z2958,Z2958⟩,⟨Z3825,Z7473,Z3825,Z3825⟩⟩,⟨⟨Z1014,Z5235,Z1014,Z1014⟩,⟨(R u101 Z2018 101),Z6288,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3132,(R Z7052 u74 74),Z3132,Z3132⟩,⟨Z4082,(R Z7734 u98 98),Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z261,Z4491,Z261,Z261⟩,⟨(R u25 Z1312 25),Z5567,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2333,Z6672,Z2333,Z2333⟩,⟨Z3418,(R Z7212 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R Z560 u67 67),Z4853,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1508,Z5820,Z1508,Z1508⟩,⟨Z2674,(R Z6814 u83 83),Z2674,Z2674⟩,⟨Z3635,Z7363,Z3635,Z3635⟩⟩,⟨⟨Z763,Z5077,Z763,Z763⟩,⟨(R u96 Z1652 96),(R Z6120 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2998 u114 114),(R (R Z6946 u70 70) u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3858,(R Z7522 u98 98),Z3858,Z3858⟩⟩,⟨⟨(R u21 Z1050 21),Z5267,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z2110,Z6344,Z2110,Z2110⟩,⟨(R Z3184 u54 54),Z7075,(R Z3184 u54 54),(R Z3184 u54 54)⟩,⟨Z4170,Z7779,Z4170,Z4170⟩⟩⟩,⟨⟨⟨Z336,Z4550,Z336,Z336⟩,⟨(R u25 Z1362 25),Z5592,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u48 Z2402 48),(R Z6728 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3454,(R Z7258 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z620,Z4910,Z620,Z620⟩,⟨(R u32 Z1535 32),(R Z5954 u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2790,Z6866,Z2790,Z2790⟩,⟨Z3703,(R Z7398 u83 83),Z3703,Z3703⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5133,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6176 u74 74),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z3038,(R (R Z6994 u70 70) u98 98),Z3038,Z3038⟩,⟨Z3879,Z7551,Z3879,Z3879⟩⟩,⟨⟨(R u21 Z1101 21),Z5368,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2156,(R (R Z6410 u83 83) u98 98),Z2156,Z2156⟩,⟨Z3258,(R Z7104 u83 83),Z3258,Z3258⟩,⟨Z4238,Z7829,Z4238,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4338,Z141,Z141⟩,⟨(R Z1199 u83 83),Z5520,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2231,(R Z6558 u98 98),Z2231,Z2231⟩,⟨Z3323,Z7169,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z443 65),Z4726,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1430 32),Z5694,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2457 48),(R Z6760 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3512,Z7298,Z3512,Z3512⟩⟩,⟨⟨(R Z668 u69 69),Z4968,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1602 96),(R Z6038 u70 70),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2865,(R (R Z6902 u70 70) u74 74),Z2865,Z2865⟩,⟨Z3765,(R Z7449 u98 98),Z3765,Z3765⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5192,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z6244 u83 83),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R Z3101 u108 108),(R Z7033 u70 70),(R Z3101 u108 108),(R Z3101 u108 108)⟩,⟨Z4026,(R Z7604 u83 83),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4430,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1238 96),Z5539,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2255 48),Z6640,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3378,(R Z7195 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4777,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u21 Z1474 21),Z5747,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),Z6786,(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117)⟩,⟨Z3566,(R Z7325 u83 83),Z3566,Z3566⟩⟩,⟨⟨Z735,Z5059,Z735,Z735⟩,⟨(R u32 Z1638 32),(R Z6085 u70 70),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6928 u70 70),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3829,Z7484,Z3829,Z3829⟩⟩,⟨⟨Z1030,Z5240,Z1030,Z1030⟩,⟨(R Z2028 u104 104),(R Z6298 u83 83),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3152 u117 117),(R Z7058 u98 98),(R Z3152 u117 117),(R Z3152 u117 117)⟩,⟨Z4106,(R Z7740 u98 98),Z4106,Z4106⟩⟩⟩,⟨⟨⟨Z300,Z4503,Z300,Z300⟩,⟨(R u25 Z1316 25),Z5571,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u101 Z2338 101),Z6704,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3430,(R (R Z7218 u74 74) u83 83),Z3430,Z3430⟩⟩,⟨⟨Z565,Z4860,Z565,Z565⟩,⟨(R Z1516 u85 85),Z5852,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6839 u98 98),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3642,Z7369,Z3642,Z3642⟩⟩,⟨⟨Z772,Z5091,Z772,Z772⟩,⟨(R u96 Z1656 96),Z6146,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z3009,(R Z6955 u70 70),Z3009,Z3009⟩,⟨Z3862,(R Z7528 u98 98),Z3862,Z3862⟩⟩,⟨⟨(R u21 Z1057 21),Z5304,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z2130 u97 97),(R Z6350 u83 83),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3211,Z7081,Z3211,Z3211⟩,⟨Z4194,Z7791,Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4574,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u25 Z1376 25),Z5642,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u48 Z2407 48),Z6732,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3463,(R Z7264 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z632,Z4916,Z632,Z632⟩,⟨(R u96 Z1549 96),Z5970,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2801,Z6879,Z2801,Z2801⟩,⟨Z3715,Z7405,Z3715,Z3715⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5141,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z6194 u74 74) u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R Z3047 u115 115),(R (R Z6999 u70 70) u98 98),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z3883,Z7563,Z3883,Z3883⟩⟩,⟨⟨(R u118 Z1139 118),Z5379,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R Z6422 u83 83),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨Z3262,(R Z7130 u98 98),Z3262,Z3262⟩,⟨Z4258,Z7850,Z4258,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4374,Z161,Z161⟩,⟨(R u32 Z1209 32),Z5525,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2235,(R Z6564 u98 98),Z2235,Z2235⟩,⟨Z3327,(R (R Z7175 u74 74) u83 83),Z3327,Z3327⟩⟩,⟨⟨Z471,Z4736,Z471,Z471⟩,⟨(R u96 Z1444 96),Z5704,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2462 48),Z6764,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3519,Z7305,Z3519,Z3519⟩⟩,⟨⟨Z676,Z4996,Z676,Z676⟩,⟨(R u96 Z1606 96),(R (R Z6052 u70 70) u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2921 113),(R (R Z6908 u70 70) u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3773,Z7454,Z3773,Z3773⟩⟩,⟨⟨Z991,Z5200,Z991,Z991⟩,⟨Z1996,Z6272,Z1996,Z1996⟩,⟨Z3108,(R Z7039 u74 74),Z3108,Z3108⟩,⟨Z4051,(R Z7616 u83 83),Z4051,Z4051⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4454,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1247 96),Z5547,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2295,Z6647,Z2295,Z2295⟩,⟨Z3392,(R Z7200 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z541,Z4789,Z541,Z541⟩,⟨(R u21 Z1480 21),Z5751,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2647,Z6797,Z2647,Z2647⟩,⟨Z3615,(R Z7330 u83 83),Z3615,Z3615⟩⟩,⟨⟨Z739,Z5065,Z739,Z739⟩,⟨(R u96 Z1644 96),(R Z6100 u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2984,(R (R Z6933 u70 70) u83 83),Z2984,Z2984⟩,⟨Z3842,(R (R Z7491 u83 83) u98 98),Z3842,Z3842⟩⟩,⟨⟨(R Z1037 u83 83),Z5258,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u48 Z2047 48),Z6322,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3156 u117 117),Z7064,(R Z3156 u117 117),(R Z3156 u117 117)⟩,⟨Z4134,(R Z7753 u98 98),Z4134,Z4134⟩⟩⟩,⟨⟨⟨Z314,Z4514,Z314,Z314⟩,⟨Z1333,Z5579,Z1333,Z1333⟩,⟨(R Z2344 u110 110),(R (R Z6714 u70 70) u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3436,(R (R Z7224 u74 74) u83 83),Z3436,Z3436⟩⟩,⟨⟨Z588,Z4897,Z588,Z588⟩,⟨(R u32 Z1520 32),Z5865,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6846 u98 98),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3651,Z7381,Z3651,Z3651⟩⟩,⟨⟨Z777,Z5108,Z777,Z777⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6156,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z6961 u70 70) u83 83) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3868,Z7533,Z3868,Z3868⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z5312,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R Z2135 u97 97),Z6373,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3234,Z7088,Z3234,Z3234⟩,⟨Z4210,Z7795,Z4210,Z4210⟩⟩⟩,⟨⟨⟨Z354,Z4634,Z354,Z354⟩,⟨(R (R Z1408 u83 83) u89 89),Z5661,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2411 48),(R Z6738 u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3488,(R Z7277 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R Z639 u9 9),Z4922,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1559 96),(R Z5978 u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2813 u51 51),(R (R Z6884 u70 70) u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3733,Z7410,Z3733,Z3733⟩⟩,⟨⟨Z920,Z5146,Z920,Z920⟩,⟨Z1819,(R Z6210 u74 74),Z1819,Z1819⟩,⟨Z3052,(R Z7005 u70 70),Z3052,Z3052⟩,⟨Z3927,(R (R Z7588 u83 83) u98 98),Z3927,Z3927⟩⟩,⟨⟨(R u21 Z1151 21),Z5394,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2200,(R Z6433 u83 83),Z2200,Z2200⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7136 u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4298,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1167,Z5417,Z1167,Z1167⟩,⟨Z2212,(R Z6448 u83 83),Z2212,Z2212⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7155,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z377,Z4674,Z377,Z377⟩,⟨(R u32 Z1414 32),Z5681,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2432 112),Z6747,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3500,(R Z7289 u74 74),Z3500,Z3500⟩⟩,⟨⟨Z651,Z4929,Z651,Z651⟩,⟨(R u32 Z1578 32),Z6008,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6892 u70 70),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3758,(R Z7419 u83 83),Z3758,Z3758⟩⟩,⟨⟨(R Z931 u114 114),Z5178,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1834,(R Z6226 u74 74),Z1834,Z1834⟩,⟨Z3077,(R Z7018 u70 70),Z3077,Z3077⟩,⟨Z3986,(R (R Z7595 u83 83) u98 98),Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z181,Z4398,Z181,Z181⟩,⟨(R u32 Z1218 32),Z5531,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2240 u108 108),Z6578,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3337,(R Z7185 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4757,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5727,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2471 48),Z6772,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3528,Z7313,Z3528,Z3528⟩⟩,⟨⟨Z694,Z5011,Z694,Z694⟩,⟨(R u32 Z1630 32),(R Z6065 u70 70),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2936 113),(R (R Z6916 u70 70) u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3800,Z7470,Z3800,Z3800⟩⟩,⟨⟨Z999,Z5224,Z999,Z999⟩,⟨(R u101 Z2015 101),Z6285,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z3121,(R Z7049 u74 74),Z3121,Z3121⟩,⟨Z4070,(R Z7630 u83 83),Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4482,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1307,Z5563,Z1307,Z1307⟩,⟨(R Z2319 u37 37),Z6666,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3399,(R Z7208 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z550,Z4833,Z550,Z550⟩,⟨(R u25 Z1485 25),Z5785,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2671,(R Z6809 u83 83),Z2671,Z2671⟩,⟨Z3620,(R Z7359 u98 98),Z3620,Z3620⟩⟩,⟨⟨Z748,Z5070,Z748,Z748⟩,⟨(R u96 Z1649 96),Z6115,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2994 u114 114),(R Z6942 u70 70),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3854,(R Z7498 u83 83),Z3854,Z3854⟩⟩,⟨⟨(R u21 Z1044 21),Z5264,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6338,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z3180 u54 54),(R Z7069 u83 83),(R Z3180 u54 54),(R Z3180 u54 54)⟩,⟨Z4158,(R Z7767 u98 98),Z4158,Z4158⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4535,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5584,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2361 48),(R Z6724 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3447,(R (R Z7253 u74 74) u98 98),Z3447,Z3447⟩⟩,⟨⟨(R Z616 u108 108),Z4906,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u32 Z1532 32),Z5895,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6854,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3697,Z7394,Z3697,Z3697⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5122,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,(R Z6170 u74 74),Z1765,Z1765⟩,⟨Z3032,(R (R Z6969 u70 70) u83 83),Z3032,Z3032⟩,⟨Z3876,Z7548,Z3876,Z3876⟩⟩,⟨⟨(R u21 Z1096 21),Z5359,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2145,Z6393,Z2145,Z2145⟩,⟨Z3252,(R Z7098 u83 83),Z3252,Z3252⟩,⟨Z4230,Z7822,Z4230,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4322,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R Z1196 u83 83) u85 85),Z5510,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2228,(R Z6544 u98 98),Z2228,Z2228⟩,⟨Z3320,Z7162,Z3320,Z3320⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z4690,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u32 Z1424 32),Z5689,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2436 112),(R (R Z6754 u74 74) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3506,Z7293,Z3506,Z3506⟩⟩,⟨⟨Z660,Z4942,Z660,Z660⟩,⟨(R u32 Z1582 32),Z6026,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6899 u70 70),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3762,(R Z7444 u98 98),Z3762,Z3762⟩⟩,⟨⟨Z941,Z5185,Z941,Z941⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6234,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z3087,(R Z7025 u70 70),Z3087,Z3087⟩,⟨Z4006,(R Z7601 u83 83),Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z186,Z4418,Z186,Z186⟩,⟨(R u96 Z1232 96),Z5536,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2249 48),Z6594,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3357,(R (R Z7189 u74 74) u83 83),Z3357,Z3357⟩⟩,⟨⟨Z519,Z4771,Z519,Z519⟩,⟨Z1466,Z5744,Z1466,Z1466⟩,⟨(R u49 Z2500 49),Z6778,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3559,Z7319,Z3559,Z3559⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5056,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u32 Z1634 32),(R Z6076 u70 70),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2959,(R (R Z6922 u70 70) u98 98),Z2959,Z2959⟩,⟨Z3826,Z7477,Z3826,Z3826⟩⟩,⟨⟨Z1015,Z5236,Z1015,Z1015⟩,⟨(R u101 Z2019 101),Z6290,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z3141,Z7053,Z3141,Z3141⟩,⟨Z4090,(R Z7737 u98 98),Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4494,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u25 Z1313 25),Z5568,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨(R u101 Z2335 101),Z6692,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3420,(R Z7213 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R Z562 u67 67),Z4854,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5832,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6815 u83 83),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3637,Z7366,Z3637,Z3637⟩⟩,⟨⟨Z767,Z5078,Z767,Z767⟩,⟨(R u96 Z1653 96),(R Z6130 u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2999,(R (R Z6949 u70 70) u98 98),Z2999,Z2999⟩,⟨Z3859,(R Z7524 u98 98),Z3859,Z3859⟩⟩,⟨⟨(R u21 Z1051 21),Z5269,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z2113,Z6346,Z2113,Z2113⟩,⟨(R u118 Z3189 118),Z7078,(R u118 Z3189 118),(R u118 Z3189 118)⟩,⟨Z4171,Z7780,Z4171,Z4171⟩⟩⟩,⟨⟨⟨Z346,Z4558,Z346,Z346⟩,⟨(R u25 Z1371 25),Z5597,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u48 Z2403 48),(R Z6729 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3456,(R Z7261 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z621,Z4911,Z621,Z621⟩,⟨(R u96 Z1546 96),(R Z5956 u70 70),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2795,Z6867,Z2795,Z2795⟩,⟨Z3704,(R Z7401 u98 98),Z3704,Z3704⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5137,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6177 u74 74),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z3041,(R (R Z6995 u70 70) u98 98),Z3041,Z3041⟩,⟨Z3880,Z7555,Z3880,Z3880⟩⟩,⟨⟨(R u21 Z1103 21),Z5374,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2159,(R (R Z6412 u83 83) u98 98),Z2159,Z2159⟩,⟨Z3259,(R Z7105 u83 83),Z3259,Z3259⟩,⟨Z4242,Z7831,Z4242,Z4242⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4346,Z158,Z158⟩,⟨(R (R Z1200 u83 83) u85 85),Z5521,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2232,(R Z6560 u98 98),Z2232,Z2232⟩,⟨Z3324,Z7171,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z447 65),Z4730,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1431 32),Z5697,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2458 48),(R Z6761 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3514,Z7301,Z3514,Z3514⟩⟩,⟨⟨(R Z669 u69 69),Z4979,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1603 96),(R Z6040 u70 70),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2866 u54 54),(R (R Z6903 u70 70) u74 74),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3767,(R Z7450 u98 98),Z3767,Z3767⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5194,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u102 (R u101 Z1899 101) 102),(R Z6254 u98 98),(R u102 (R u101 Z1899 101) 102),(R u102 (R u101 Z1899 101) 102)⟩,⟨(R Z3103 u108 108),(R Z7036 u70 70),(R Z3103 u108 108),(R Z3103 u108 108)⟩,⟨Z4034,(R Z7612 u83 83),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4438,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1241 96),Z5540,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2259 48),Z6642,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3384,(R Z7196 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4778,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u21 Z1475 21),Z5748,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2628,Z6792,Z2628,Z2628⟩,⟨Z3572,(R Z7326 u83 83),Z3572,Z3572⟩⟩,⟨⟨Z736,Z5060,Z736,Z736⟩,⟨(R u32 Z1639 32),(R Z6088 u70 70),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6930 u70 70),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3830,Z7485,Z3830,Z3830⟩⟩,⟨⟨Z1031,Z5241,Z1031,Z1031⟩,⟨(R u48 Z2035 48),(R Z6310 u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3153 u117 117),Z7059,(R Z3153 u117 117),(R Z3153 u117 117)⟩,⟨Z4118,(R Z7750 u98 98),Z4118,Z4118⟩⟩⟩,⟨⟨⟨Z308,Z4506,Z308,Z308⟩,⟨(R u25 Z1317 25),Z5574,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨(R u101 Z2339 101),Z6708,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3432,(R (R Z7220 u74 74) u83 83),Z3432,Z3432⟩⟩,⟨⟨Z567,Z4884,Z567,Z567⟩,⟨(R (R Z1517 u85 85) u89 89),Z5859,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2679 u115 115),(R Z6841 u98 98),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3644,Z7377,Z3644,Z3644⟩⟩,⟨⟨Z773,Z5097,Z773,Z773⟩,⟨(R u96 Z1657 96),Z6153,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z3018,(R Z6956 u70 70),Z3018,Z3018⟩,⟨Z3863,(R Z7529 u98 98),Z3863,Z3863⟩⟩,⟨⟨(R u21 Z1058 21),Z5305,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R Z2131 u97 97),(R Z6361 u98 98),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3222,(R Z7082 u83 83),Z3222,Z3222⟩,⟨Z4198,Z7792,Z4198,Z4198⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4582,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1380,Z5649,Z1380,Z1380⟩,⟨(R u48 Z2408 48),Z6733,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3464,(R Z7274 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z633,Z4917,Z633,Z633⟩,⟨(R u96 Z1556 96),Z5973,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2807,Z6880,Z2807,Z2807⟩,⟨Z3716,Z7407,Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5143,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6198 u74 74),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R Z3049 u115 115),(R (R Z7000 u70 70) u98 98),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z3884,Z7564,Z3884,Z3884⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5380,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u108 108),(R Z6424 u83 83),(R (R (R Z2186 u74 74) u98 98) u108 108),(R (R (R Z2186 u74 74) u98 98) u108 108)⟩,⟨Z3264,(R Z7133 u98 98),Z3264,Z3264⟩,⟨Z4262,Z7851,Z4262,Z4262⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4378,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1210 32),Z5526,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2236 u108 108),(R Z6566 u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3328,(R (R Z7178 u74 74) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z472,Z4737,Z472,Z472⟩,⟨(R u96 Z1445 96),Z5705,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2464 48),Z6765,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3521,Z7306,Z3521,Z3521⟩⟩,⟨⟨Z677,Z5001,Z677,Z677⟩,⟨(R u96 Z1607 96),(R (R Z6061 u70 70) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2924 113),(R (R Z6910 u70 70) u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3774,Z7457,Z3774,Z3774⟩⟩,⟨⟨Z992,Z5202,Z992,Z992⟩,⟨(R Z1999 u37 37),Z6278,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z3109,(R (R Z7040 u74 74) u83 83),Z3109,Z3109⟩,⟨Z4054,(R Z7617 u83 83),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4458,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u25 Z1255 25),Z5548,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2305,Z6648,Z2305,Z2305⟩,⟨Z3393,(R Z7201 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z542,Z4816,Z542,Z542⟩,⟨(R u21 Z1481 21),Z5752,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2648,Z6800,Z2648,Z2648⟩,⟨Z3616,(R Z7331 u83 83),Z3616,Z3616⟩⟩,⟨⟨Z740,Z5066,Z740,Z740⟩,⟨(R u96 Z1645 96),(R Z6102 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2985,(R (R Z6936 u70 70) u98 98),Z2985,Z2985⟩,⟨Z3847,(R Z7492 u83 83),Z3847,Z3847⟩⟩,⟨⟨(R Z1038 u83 83),Z5260,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R u48 Z2048 48),Z6324,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3157 u117 117),Z7065,(R Z3157 u117 117),(R Z3157 u117 117)⟩,⟨Z4142,(R Z7758 u98 98),Z4142,Z4142⟩⟩⟩,⟨⟨⟨Z315,Z4522,Z315,Z315⟩,⟨(R (R Z1354 u74 74) u89 89),Z5580,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2349 48),(R Z6715 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3437,(R (R Z7225 u74 74) u83 83),Z3437,Z3437⟩⟩,⟨⟨Z590,Z4900,Z590,Z590⟩,⟨(R u32 Z1521 32),Z5870,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u118 (R u102 Z2774 102) 118),(R Z6847 u98 98),(R u118 (R u102 Z2774 102) 118),(R u118 (R u102 Z2774 102) 118)⟩,⟨Z3654,Z7382,Z3654,Z3654⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5110,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6158,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3026,(R (R Z6962 u70 70) u83 83),Z3026,Z3026⟩,⟨Z3869,Z7535,Z3869,Z3869⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z5330,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2136,Z6374,Z2136,Z2136⟩,⟨Z3235,Z7091,Z3235,Z3235⟩,⟨Z4211,Z7796,Z4211,Z4211⟩⟩⟩,⟨⟨⟨Z356,Z4642,Z356,Z356⟩,⟨(R Z1409 u89 89),Z5662,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2428 112),Z6739,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3489,(R Z7281 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R Z640 u9 9),Z4923,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1561 96),Z5994,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2821,(R Z6886 u70 70),Z2821,Z2821⟩,⟨Z3735,(R (R Z7413 u83 83) u98 98),Z3735,Z3735⟩⟩,⟨⟨Z921,Z5147,Z921,Z921⟩,⟨Z1820,(R Z6212 u74 74),Z1820,Z1820⟩,⟨Z3054,(R Z7006 u70 70),Z3054,Z3054⟩,⟨Z3931,(R (R Z7590 u83 83) u98 98),Z3931,Z3931⟩⟩,⟨⟨(R u21 Z1159 21),Z5407,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2203,(R Z6436 u83 83),Z2203,Z2203⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7141,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4302,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1184,Z5436,Z1184,Z1184⟩,⟨Z2214,(R Z6534 u98 98),Z2214,Z2214⟩,⟨Z3317,Z7156,Z3317,Z3317⟩⟩,⟨⟨Z378,Z4678,Z378,Z378⟩,⟨(R u32 Z1418 32),Z5683,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2433 112),(R Z6749 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3501,(R Z7290 u74 74),Z3501,Z3501⟩⟩,⟨⟨Z654,Z4930,Z654,Z654⟩,⟨(R u32 Z1579 32),Z6014,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6894 u70 70),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3759,(R Z7420 u83 83),Z3759,Z3759⟩⟩,⟨⟨(R Z932 u114 114),Z5182,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1843,(R Z6228 u74 74),Z1843,Z1843⟩,⟨Z3078,(R Z7019 u70 70),Z3078,Z3078⟩,⟨Z3994,(R (R Z7596 u83 83) u98 98),Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z182,Z4402,Z182,Z182⟩,⟨(R u32 Z1219 32),Z5532,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2243 48),Z6586,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3339,(R Z7186 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4763,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z5731,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2475 112),Z6773,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3553,Z7316,Z3553,Z3553⟩⟩,⟨⟨Z697,Z5046,Z697,Z697⟩,⟨(R u32 Z1631 32),(R Z6066 u70 70),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2942 u89 89),(R Z6917 u70 70),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3820,Z7471,Z3820,Z3820⟩⟩,⟨⟨Z1005,Z5225,Z1005,Z1005⟩,⟨(R u101 Z2016 101),Z6286,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R Z3127 u57 57),(R Z7050 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩,⟨Z4074,(R Z7631 u83 83),Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z249,Z4486,Z249,Z249⟩,⟨(R u25 Z1309 25),Z5564,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R Z2320 u37 37),Z6668,(R Z2320 u37 37),(R Z2320 u37 37)⟩,⟨Z3412,(R Z7209 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z557,Z4838,Z557,Z557⟩,⟨(R u21 Z1486 21),Z5787,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2672,(R Z6811 u83 83),Z2672,Z2672⟩,⟨Z3632,(R Z7360 u98 98),Z3632,Z3632⟩⟩,⟨⟨Z749,Z5071,Z749,Z749⟩,⟨(R u96 Z1650 96),(R Z6118 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2996 u114 114),(R Z6944 u70 70),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3855,(R Z7499 u83 83),Z3855,Z3855⟩⟩,⟨⟨(R u21 Z1045 21),Z5265,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6340,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3181,(R Z7072 u98 98),Z3181,Z3181⟩,⟨Z4162,(R Z7768 u98 98),Z4162,Z4162⟩⟩⟩,⟨⟨⟨Z334,Z4538,Z334,Z334⟩,⟨(R Z1359 u74 74),Z5585,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2364 48),(R Z6725 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3451,(R (R Z7255 u74 74) u98 98),Z3451,Z3451⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4907,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u32 Z1533 32),Z5943,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2787,Z6855,Z2787,Z2787⟩,⟨Z3699,Z7395,Z3699,Z3699⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5127,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,(R Z6172 u74 74),Z1770,Z1770⟩,⟨Z3035,(R (R Z6970 u70 70) u83 83),Z3035,Z3035⟩,⟨Z3877,Z7549,Z3877,Z3877⟩⟩,⟨⟨(R u21 Z1098 21),Z5360,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2146,Z6394,Z2146,Z2146⟩,⟨Z3254,(R Z7100 u83 83),Z3254,Z3254⟩,⟨Z4234,Z7827,Z4234,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4326,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1197 u83 83) u85 85),Z5514,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2229,(R Z6548 u98 98),Z2229,Z2229⟩,⟨Z3321,Z7167,Z3321,Z3321⟩⟩,⟨⟨(R Z404 u104 104),Z4706,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u32 Z1425 32),Z5690,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2437 112),(R Z6755 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3508,(R Z7294 u83 83),Z3508,Z3508⟩⟩,⟨⟨(R Z665 u69 69),Z4953,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1599 96),(R Z6030 u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2840,(R Z6900 u70 70),Z2840,Z2840⟩,⟨Z3763,(R Z7446 u98 98),Z3763,Z3763⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5186,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6238,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z3093,(R Z7026 u70 70),Z3093,Z3093⟩,⟨Z4010,(R Z7602 u83 83),Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z187,Z4422,Z187,Z187⟩,⟨(R u96 Z1235 96),Z5537,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2253 48),Z6630,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3372,(R (R Z7192 u74 74) u98 98),Z3372,Z3372⟩⟩,⟨⟨Z522,Z4773,Z522,Z522⟩,⟨(R u25 (R u21 Z1471 21) 25),Z5745,(R u25 (R u21 Z1471 21) 25),(R u25 (R u21 Z1471 21) 25)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6783 u98 98),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3560,(R (R Z7322 u83 83) u98 98),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u110 110),Z5057,(R (R (R Z723 u70 70) u74 74) u110 110),(R (R (R Z723 u70 70) u74 74) u110 110)⟩,⟨(R u32 Z1636 32),(R Z6077 u70 70),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2962,(R Z6923 u70 70),Z2962,Z2962⟩,⟨Z3827,Z7478,Z3827,Z3827⟩⟩,⟨⟨Z1027,Z5237,Z1027,Z1027⟩,⟨Z2020,Z6292,Z2020,Z2020⟩,⟨Z3143,Z7054,Z3143,Z3143⟩,⟨Z4094,(R Z7738 u98 98),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),Z4498,(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,⟨(R u25 Z1314 25),Z5569,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨(R u101 Z2336 101),Z6696,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3424,(R Z7214 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R Z563 u67 67),Z4857,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5834,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6816 u83 83),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3639,Z7367,Z3639,Z3639⟩⟩,⟨⟨Z768,Z5083,Z768,Z768⟩,⟨(R u96 Z1654 96),Z6142,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z3005,(R Z6950 u70 70),Z3005,Z3005⟩,⟨Z3860,(R Z7525 u98 98),Z3860,Z3860⟩⟩,⟨⟨(R u21 Z1052 21),Z5293,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z2116,Z6348,Z2116,Z2116⟩,⟨(R u118 Z3193 118),Z7079,(R u118 Z3193 118),(R u118 Z3193 118)⟩,⟨Z4186,Z7781,Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4566,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u25 Z1374 25),Z5601,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u48 Z2404 48),(R Z6730 u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3460,(R Z7262 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z622,Z4913,Z622,Z622⟩,⟨(R u96 Z1547 96),Z5958,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2796,Z6868,Z2796,Z2796⟩,⟨Z3706,Z7402,Z3706,Z3706⟩⟩,⟨⟨Z883,Z5138,Z883,Z883⟩,⟨Z1796,(R Z6178 u74 74),Z1796,Z1796⟩,⟨Z3044,(R (R Z6997 u70 70) u98 98),Z3044,Z3044⟩,⟨Z3881,Z7556,Z3881,Z3881⟩⟩,⟨⟨(R Z1121 u54 54),Z5377,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u110 110),(R Z6414 u83 83),(R (R (R Z2183 u98 98) u108 108) u110 110),(R (R (R Z2183 u98 98) u108 108) u110 110)⟩,⟨Z3260,(R Z7106 u83 83),Z3260,Z3260⟩,⟨Z4246,Z7832,Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4366,Z159,Z159⟩,⟨Z1201,Z5522,Z1201,Z1201⟩,⟨Z2233,(R Z6561 u98 98),Z2233,Z2233⟩,⟨Z3325,(R Z7173 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z450 65),Z4733,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1432 32),Z5700,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2460 48),(R Z6762 u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3515,Z7303,Z3515,Z3515⟩⟩,⟨⟨(R Z670 u69 69),Z4980,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1604 96),(R Z6042 u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u118 Z2867 118),(R (R (R Z6904 u70 70) u74 74) u83 83),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3769,(R Z7451 u98 98),Z3769,Z3769⟩⟩,⟨⟨Z989,Z5197,Z989,Z989⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6266,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z3104 u108 108),(R Z7037 u74 74),(R Z3104 u108 108),(R Z3104 u108 108)⟩,⟨Z4046,(R Z7614 u83 83),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4442,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1244 96),Z5541,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2260 48),Z6644,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3385,(R Z7198 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4779,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1476,Z5749,Z1476,Z1476⟩,⟨Z2645,(R Z6793 u83 83),Z2645,Z2645⟩,⟨Z3613,(R Z7328 u83 83),Z3613,Z3613⟩⟩,⟨⟨Z737,Z5062,Z737,Z737⟩,⟨(R u32 Z1642 32),(R Z6090 u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2979,(R Z6931 u70 70),Z2979,Z2979⟩,⟨Z3831,Z7487,Z3831,Z3831⟩⟩,⟨⟨Z1035,Z5247,Z1035,Z1035⟩,⟨(R u48 Z2038 48),Z6313,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3154,Z7061,Z3154,Z3154⟩,⟨Z4122,(R Z7751 u98 98),Z4122,Z4122⟩⟩⟩,⟨⟨⟨Z309,Z4510,Z309,Z309⟩,⟨Z1324,Z5576,Z1324,Z1324⟩,⟨Z2340,Z6712,Z2340,Z2340⟩,⟨Z3433,(R (R Z7221 u74 74) u83 83),Z3433,Z3433⟩⟩,⟨⟨Z568,Z4889,Z568,Z568⟩,⟨(R (R Z1518 u85 85) u89 89),Z5861,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u49 Z2692 49),(R Z6842 u98 98),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3647,Z7379,Z3647,Z3647⟩⟩,⟨⟨Z774,Z5100,Z774,Z774⟩,⟨(R u96 Z1658 96),Z6154,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6957 u70 70),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3864,(R Z7530 u98 98),Z3864,Z3864⟩⟩,⟨⟨(R u21 Z1062 21),Z5306,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R Z2133 u97 97),Z6365,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3226,(R Z7085 u98 98),Z3226,Z3226⟩,⟨Z4202,Z7793,Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4586,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1385,Z5652,Z1385,Z1385⟩,⟨(R u48 Z2409 48),Z6734,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3465,(R Z7275 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z634,Z4920,Z634,Z634⟩,⟨(R u96 Z1557 96),Z5974,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2810 u51 51),Z6882,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3719,Z7408,Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5144,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6206 u74 74),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R Z3050 u115 115),(R Z7002 u70 70),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z3885,Z7565,Z3885,Z3885⟩⟩,⟨⟨Z1148,Z5381,Z1148,Z1148⟩,⟨(R (R (R (R Z2188 u74 74) u98 98) u108 108) u110 110),(R Z6425 u83 83),(R (R (R (R Z2188 u74 74) u98 98) u108 108) u110 110),(R (R (R (R Z2188 u74 74) u98 98) u108 108) u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7134 u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,⟨Z4266,Z7852,Z4266,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨Z178,Z4382,Z178,Z178⟩,⟨(R u32 Z1212 32),Z5528,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2237 u108 108),(R Z6568 u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3331,(R Z7179 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z475,Z4740,Z475,Z475⟩,⟨(R u96 Z1446 96),Z5706,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2466 48),(R Z6766 u83 83),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3522,(R Z7307 u83 83),Z3522,Z3522⟩⟩,⟨⟨Z678,Z5005,Z678,Z678⟩,⟨(R u96 Z1608 96),(R (R Z6062 u70 70) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2927 113),(R (R Z6913 u70 70) u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3793,Z7459,Z3793,Z3793⟩⟩,⟨⟨Z993,Z5211,Z993,Z993⟩,⟨(R Z2001 u37 37),Z6280,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z3114,(R (R Z7043 u74 74) u98 98),Z3114,Z3114⟩,⟨Z4058,(R Z7627 u83 83),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4466,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5549,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2311,Z6652,Z2311,Z2311⟩,⟨Z3394,(R (R Z7202 u74 74) u83 83),Z3394,Z3394⟩⟩,⟨⟨Z544,Z4819,Z544,Z544⟩,⟨Z1482,Z5764,Z1482,Z1482⟩,⟨(R (R Z2649 u50 50) u51 51),Z6803,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3617,(R Z7353 u98 98),Z3617,Z3617⟩⟩,⟨⟨Z745,Z5067,Z745,Z745⟩,⟨(R u96 Z1646 96),Z6106,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2988,(R Z6937 u70 70),Z2988,Z2988⟩,⟨Z3848,(R Z7494 u83 83),Z3848,Z3848⟩⟩,⟨⟨(R Z1039 u83 83),Z5261,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u48 Z2050 48),Z6326,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3158,Z7066,Z3158,Z3158⟩,⟨Z4146,(R Z7764 u98 98),Z4146,Z4146⟩⟩⟩,⟨⟨⟨Z320,Z4526,Z320,Z320⟩,⟨(R Z1355 u89 89),Z5581,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2351 48),(R Z6716 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3439,(R (R Z7226 u74 74) u83 83),Z3439,Z3439⟩⟩,⟨⟨Z591,Z4903,Z591,Z591⟩,⟨(R u32 Z1523 32),Z5871,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u118 Z2775 118),Z6849,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3658,Z7386,Z3658,Z3658⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5114,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u50 50),Z6164,(R (R (R Z1735 u2 2) u38 38) u50 50),(R (R (R Z1735 u2 2) u38 38) u50 50)⟩,⟨Z3028,(R (R Z6964 u70 70) u83 83),Z3028,Z3028⟩,⟨Z3873,Z7536,Z3873,Z3873⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z5336,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z2138,Z6385,Z2138,Z2138⟩,⟨Z3236,Z7093,Z3236,Z3236⟩,⟨Z4214,Z7819,Z4214,Z4214⟩⟩⟩,⟨⟨⟨Z357,Z4646,Z357,Z357⟩,⟨(R (R Z1410 u83 83) u89 89),Z5668,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 Z2429 112),Z6741,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3495,(R Z7282 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R Z643 u9 9),Z4924,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1572,Z6002,Z1572,Z1572⟩,⟨Z2822,(R Z6887 u70 70),Z2822,Z2822⟩,⟨Z3739,(R Z7414 u83 83),Z3739,Z3739⟩⟩,⟨⟨Z923,Z5152,Z923,Z923⟩,⟨Z1821,(R Z6220 u74 74),Z1821,Z1821⟩,⟨Z3067,(R Z7007 u70 70),Z3067,Z3067⟩,⟨Z3971,(R (R Z7591 u83 83) u98 98),Z3971,Z3971⟩⟩,⟨⟨(R u21 Z1160 21),Z5409,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2204,(R Z6440 u83 83),Z2204,Z2204⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7142,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4310,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1194,Z5459,Z1194,Z1194⟩,⟨Z2215,(R Z6536 u98 98),Z2215,Z2215⟩,⟨Z3318,Z7159,Z3318,Z3318⟩⟩,⟨⟨Z379,Z4682,Z379,Z379⟩,⟨(R u32 Z1419 32),Z5684,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2434 112),(R Z6750 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3503,(R Z7291 u74 74),Z3503,Z3503⟩⟩,⟨⟨Z656,Z4931,Z656,Z656⟩,⟨(R u32 Z1580 32),Z6018,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6897 u70 70),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3760,(R Z7421 u83 83),Z3760,Z3760⟩⟩,⟨⟨(R Z933 u114 114),Z5183,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1844,(R Z6230 u74 74),Z1844,Z1844⟩,⟨Z3080,(R Z7020 u70 70),Z3080,Z3080⟩,⟨Z3998,(R Z7598 u83 83),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z184,Z4406,Z184,Z184⟩,⟨(R u32 Z1221 32),Z5534,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2247 48),Z6588,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3341,(R Z7187 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z512,Z4768,Z512,Z512⟩,⟨(R u96 Z1457 96),Z5733,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2476 112),Z6776,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3555,Z7317,Z3555,Z3555⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u110 110),Z5053,(R (R (R Z719 u70 70) u74 74) u110 110),(R (R (R Z719 u70 70) u74 74) u110 110)⟩,⟨(R u32 Z1632 32),(R Z6068 u70 70),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2946,(R Z6918 u70 70),Z2946,Z2946⟩,⟨Z3823,Z7472,Z3823,Z3823⟩⟩,⟨⟨Z1008,Z5231,Z1008,Z1008⟩,⟨(R u101 Z2017 101),Z6287,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R Z3131 u57 57),(R Z7051 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩,⟨Z4078,(R Z7632 u83 83),Z4078,Z4078⟩⟩⟩,⟨⟨⟨Z255,Z4490,Z255,Z255⟩,⟨(R u25 Z1310 25),Z5565,(R u25 Z1310 25),(R u25 Z1310 25)⟩,⟨(R u101 Z2332 101),Z6670,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3417,(R Z7211 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R Z559 u67 67),Z4852,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1502,Z5788,Z1502,Z1502⟩,⟨Z2673,(R Z6812 u83 83),Z2673,Z2673⟩,⟨Z3633,(R Z7361 u98 98),Z3633,Z3633⟩⟩,⟨⟨Z761,Z5072,Z761,Z761⟩,⟨(R u96 Z1651 96),(R Z6119 u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2997 u114 114),(R Z6945 u70 70),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3857,(R Z7500 u83 83),Z3857,Z3857⟩⟩,⟨⟨(R u21 Z1046 21),Z5266,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6342,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z3182 u54 54),Z7073,(R Z3182 u54 54),(R Z3182 u54 54)⟩,⟨Z4166,Z7778,Z4166,Z4166⟩⟩⟩,⟨⟨⟨Z335,Z4542,Z335,Z335⟩,⟨Z1360,Z5586,Z1360,Z1360⟩,⟨Z2401,(R Z6727 u70 70),Z2401,Z2401⟩,⟨Z3452,(R (R Z7256 u74 74) u98 98),Z3452,Z3452⟩⟩,⟨⟨Z618,Z4908,Z618,Z618⟩,⟨(R u32 Z1534 32),Z5951,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2789,Z6865,Z2789,Z2789⟩,⟨Z3701,Z7397,Z3701,Z3701⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5132,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6174 u74 74),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z3037,(R (R Z6992 u70 70) u98 98),Z3037,Z3037⟩,⟨Z3878,Z7550,Z3878,Z3878⟩⟩,⟨⟨(R u21 Z1100 21),Z5362,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2153,Z6397,Z2153,Z2153⟩,⟨Z3256,(R Z7103 u83 83),Z3256,Z3256⟩,⟨Z4235,Z7828,Z4235,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u98 98),Z4327,(R (R (R Z87 u70 70) u74 74) u98 98),(R (R (R Z87 u70 70) u74 74) u98 98)⟩,⟨(R Z1198 u85 85),Z5517,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2230,(R Z6556 u98 98),Z2230,Z2230⟩,⟨Z3322,Z7168,Z3322,Z3322⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z4718,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u32 Z1426 32),Z5692,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2456 48),(R Z6758 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3510,(R Z7297 u98 98),Z3510,Z3510⟩⟩,⟨⟨(R Z666 u69 69),Z4967,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1600 96),(R (R Z6034 u70 70) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2864 u54 54),(R (R Z6901 u70 70) u74 74),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3764,(R Z7447 u98 98),Z3764,Z3764⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5189,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6242 u83 83),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z3099 u108 108),(R Z7032 u70 70),(R Z3099 u108 108),(R Z3099 u108 108)⟩,⟨Z4018,(R Z7603 u83 83),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4426,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1236 96),Z5538,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2254 48),Z6632,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,(R Z7193 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z531,Z4774,Z531,Z531⟩,⟨(R u25 Z1472 25),Z5746,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u113 Z2519 113),Z6784,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3561,(R Z7323 u83 83),Z3561,Z3561⟩⟩,⟨⟨Z724,Z5058,Z724,Z724⟩,⟨(R u32 Z1637 32),(R Z6080 u70 70),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2965,(R Z6925 u70 70),Z2965,Z2965⟩,⟨Z3828,Z7483,Z3828,Z3828⟩⟩,⟨⟨Z1029,Z5239,Z1029,Z1029⟩,⟨Z2021,Z6294,Z2021,Z2021⟩,⟨Z3150,(R Z7055 u83 83),Z3150,Z3150⟩,⟨Z4098,(R Z7739 u98 98),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z4502,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u25 Z1315 25),Z5570,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2337,Z6700,Z2337,Z2337⟩,⟨Z3427,(R (R (R Z7217 u74 74) u83 83) u98 98),Z3427,Z3427⟩⟩,⟨⟨(R Z564 u67 67),Z4858,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R Z1515 u89 89),Z5849,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6817 u83 83),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3641,Z7368,Z3641,Z3641⟩⟩,⟨⟨Z770,Z5089,Z770,Z770⟩,⟨(R u96 Z1655 96),Z6144,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z3006,(R Z6952 u70 70),Z3006,Z3006⟩,⟨Z3861,(R Z7527 u98 98),Z3861,Z3861⟩⟩,⟨⟨(R u21 Z1056 21),Z5303,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2125,(R Z6349 u83 83),Z2125,Z2125⟩,⟨(R Z3207 u110 110),Z7080,(R Z3207 u110 110),(R Z3207 u110 110)⟩,⟨Z4190,Z7786,Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4570,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u25 Z1375 25),Z5603,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u48 Z2405 48),(R Z6731 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3462,(R Z7263 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z628,Z4915,Z628,Z628⟩,⟨(R u96 Z1548 96),Z5966,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2797,Z6872,Z2797,Z2797⟩,⟨Z3708,Z7404,Z3708,Z3708⟩⟩,⟨⟨Z894,Z5140,Z894,Z894⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z6182 u74 74) u83 83),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R Z3046 u115 115),(R (R Z6998 u70 70) u98 98),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3882,Z7562,Z3882,Z3882⟩⟩,⟨⟨(R u118 Z1134 118),Z5378,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R (R (R Z2184 u74 74) u98 98) u108 108) u110 110),(R Z6416 u83 83),(R (R (R (R Z2184 u74 74) u98 98) u108 108) u110 110),(R (R (R (R Z2184 u74 74) u98 98) u108 108) u110 110)⟩,⟨Z3261,(R Z7128 u98 98),Z3261,Z3261⟩,⟨Z4250,Z7842,Z4250,Z4250⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4370,Z160,Z160⟩,⟨(R u32 Z1206 32),Z5524,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2234,(R Z6563 u98 98),Z2234,Z2234⟩,⟨Z3326,(R Z7174 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4734,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1440 96),Z5702,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2461 48),(R Z6763 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3517,Z7304,Z3517,Z3517⟩⟩,⟨⟨Z671,Z4985,Z671,Z671⟩,⟨(R u96 Z1605 96),(R Z6045 u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2891 u104 104),(R (R (R Z6907 u70 70) u74 74) u98 98),(R Z2891 u104 104),(R Z2891 u104 104)⟩,⟨Z3771,(R Z7452 u98 98),Z3771,Z3771⟩⟩,⟨⟨Z990,Z5198,Z990,Z990⟩,⟨Z1977,Z6268,Z1977,Z1977⟩,⟨Z3105,(R Z7038 u74 74),Z3105,Z3105⟩,⟨Z4050,(R Z7615 u83 83),Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4446,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1245 96),Z5543,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2261 48),Z6646,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3388,(R Z7199 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z539,Z4782,Z539,Z539⟩,⟨(R u25 (R u21 Z1477 21) 25),Z5750,(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,⟨Z2646,(R Z6796 u98 98),Z2646,Z2646⟩,⟨Z3614,(R Z7329 u83 83),Z3614,Z3614⟩⟩,⟨⟨Z738,Z5063,Z738,Z738⟩,⟨(R u96 Z1643 96),(R Z6098 u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2982,(R Z6932 u70 70),Z2982,Z2982⟩,⟨Z3832,Z7488,Z3832,Z3832⟩⟩,⟨⟨(R Z1036 u83 83),Z5252,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u48 Z2039 48),Z6314,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3155 u117 117),Z7062,(R Z3155 u117 117),(R Z3155 u117 117)⟩,⟨Z4123,(R Z7752 u98 98),Z4123,Z4123⟩⟩⟩,⟨⟨⟨Z310,Z4511,Z310,Z310⟩,⟨Z1327,Z5578,Z1327,Z1327⟩,⟨(R u101 Z2341 101),(R Z6713 u70 70),(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3434,(R (R Z7223 u74 74) u83 83),Z3434,Z3434⟩⟩,⟨⟨Z586,Z4896,Z586,Z586⟩,⟨Z1519,Z5862,Z1519,Z1519⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z6844 u98 98),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3649,Z7380,Z3649,Z3649⟩⟩,⟨⟨Z775,Z5104,Z775,Z775⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6155,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6958 u70 70),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3866,Z7532,Z3866,Z3866⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5309,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z2134 u97 97),Z6366,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3233,Z7086,Z3233,Z3233⟩,⟨Z4206,Z7794,Z4206,Z4206⟩⟩⟩,⟨⟨⟨Z353,Z4626,Z353,Z353⟩,⟨(R (R Z1407 u83 83) u89 89),Z5658,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2410 48),(R Z6735 u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3467,(R Z7276 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z638,Z4921,Z638,Z638⟩,⟨(R u96 Z1558 96),(R Z5977 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2812 u51 51),Z6883,(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3722,Z7409,Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5145,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1818,(R Z6208 u74 74),Z1818,Z1818⟩,⟨(R Z3051 u115 115),(R Z7003 u70 70),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z3886,Z7566,Z3886,Z3886⟩⟩,⟨⟨(R u21 Z1149 21),Z5393,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2189,(R Z6428 u83 83),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7135 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨Z179,Z4390,Z179,Z179⟩,⟨(R u32 Z1215 32),Z5529,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2238 u108 108),Z6574,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3333,(R Z7181 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z478,Z4746,Z478,Z478⟩,⟨(R u96 Z1450 96),Z5707,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2468 48),(R Z6769 u98 98),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3524,(R Z7310 u98 98),Z3524,Z3524⟩⟩,⟨⟨Z679,Z5007,Z679,Z679⟩,⟨(R u32 Z1628 32),(R (R Z6063 u70 70) u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2930 113),(R (R Z6914 u70 70) u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3794,Z7460,Z3794,Z3794⟩⟩,⟨⟨Z995,Z5217,Z995,Z995⟩,⟨Z2002,Z6282,Z2002,Z2002⟩,⟨Z3115,(R Z7044 u74 74),Z3115,Z3115⟩,⟨Z4062,(R Z7628 u83 83),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4470,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5550,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2314,Z6660,Z2314,Z2314⟩,⟨Z3395,(R (R Z7205 u74 74) u98 98),Z3395,Z3395⟩⟩,⟨⟨Z545,Z4822,Z545,Z545⟩,⟨(R u25 (R u21 Z1483 21) 25),Z5765,(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6804,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3618,(R Z7355 u98 98),Z3618,Z3618⟩⟩,⟨⟨Z746,Z5068,Z746,Z746⟩,⟨(R u96 Z1647 96),Z6110,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2991,(R Z6939 u70 70),Z2991,Z2991⟩,⟨Z3849,(R Z7495 u83 83),Z3849,Z3849⟩⟩,⟨⟨(R Z1040 u83 83),Z5262,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,⟨Z3165,Z7067,Z3165,Z3165⟩,⟨Z4147,(R Z7765 u98 98),Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4530,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5582,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2352 48),(R (R Z6721 u70 70) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3445,(R (R Z7248 u74 74) u98 98),Z3445,Z3445⟩⟩,⟨⟨Z599,Z4904,Z599,Z599⟩,⟨(R u32 Z1530 32),Z5872,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u118 (R u102 Z2776 102) 118),Z6852,(R u118 (R u102 Z2776 102) 118),(R u118 (R u102 Z2776 102) 118)⟩,⟨Z3680,Z7387,Z3680,Z3680⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5116,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1736 u2 2) u50 50),Z6166,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z3029,(R (R Z6967 u70 70) u83 83),Z3029,Z3029⟩,⟨Z3874,Z7537,Z3874,Z3874⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z5337,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2141,Z6389,Z2141,Z2141⟩,⟨Z3248,Z7094,Z3248,Z3248⟩,⟨Z4222,Z7820,Z4222,Z4222⟩⟩⟩,⟨⟨⟨Z359,Z4650,Z359,Z359⟩,⟨(R (R Z1412 u83 83) u89 89),Z5669,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 Z2430 112),Z6744,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3496,(R Z7287 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R Z644 u9 9),Z4926,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1575 32),Z6005,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2823,(R (R Z6888 u70 70) u83 83),Z2823,Z2823⟩,⟨Z3741,(R Z7416 u83 83),Z3741,Z3741⟩⟩,⟨⟨Z926,Z5167,Z926,Z926⟩,⟨Z1822,(R Z6222 u74 74),Z1822,Z1822⟩,⟨Z3074,(R Z7008 u70 70),Z3074,Z3074⟩,⟨Z3974,(R (R Z7593 u83 83) u98 98),Z3974,Z3974⟩⟩,⟨⟨(R u21 Z1161 21),Z5414,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2205,(R Z6442 u83 83),Z2205,Z2205⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7144,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4290⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28631 ok28631)
