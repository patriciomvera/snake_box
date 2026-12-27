import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s14550 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 4698030118) (lf 1589410) (lf 1589410)) (lf 1564735) (lf 140204310388927) (lf 1135020366734786638)) (node (node (lf 116560313385109) (lf 1098989367538040902) (lf 116560313385109) (lf 116560313385109)) (lf 131405532717199) (lf 3539273) (lf 666609713215078412)) (node (lf 31338833174565) (lf 1794261) (lf 981891930814890000) (lf 1098959680723779604)) (node (lf 64324987297813) (lf 2007157) (lf 981891932693938220) (lf 909811792090529818))) (node (node (node (lf 110512261177481) (lf 137447141326886) (lf 110512261177481) (lf 110512261177481)) (lf 96718788214909369626001440) (lf 3408145) (lf 1117012565295038554)) (node (lf 1269787) (lf 185823505580115) (lf 3539287) (lf 76970511876108)) (node (lf 24741897609229) (lf 8523604055) (lf 878288799225069596) (lf 909808493555761172)) (node (lf 3825639465) (lf 69826975031351) (lf 900818892459933748) (lf 1125984577425588250))) (node (node (node (lf 112160656195725) (lf 909834881834975274) (lf 112160656195725) (lf 112160656195725)) (lf 116561924366530) (lf 3490077) (lf 8657616934)) (node (lf 10478020867438799962124) (lf 1761367) (lf 3506545) (lf 9002677718788222386190)) (node (lf 130854635831471) (lf 131957033337000) (lf 963877533110681628) (lf 1125984577425457174)) (node (lf 33539064487963) (lf 136905775456441) (lf 981884785264377910) (lf 9224317877447106904090))) (node (node (node (lf 79724190736521) (lf 1044946171204288562) (lf 79724190736521) (lf 79724190736521)) (lf 119860459299010) (lf 3162419) (lf 74769609441288)) (node (lf 270367) (lf 5973286937) (lf 3441021) (lf 1107966880112623636)) (node (lf 11879686313) (lf 62129856700463) (lf 1135014319085289502) (lf 4697964566)) (node (lf 4094124085) (lf 138555311210682) (lf 954873083104755784) (lf 107756837699620)))) (node (node (node (node (lf 188431) (lf 134148203626534) (lf 188431) (lf 188431)) (lf 8523341883) (lf 1056895) (lf 981901280086278228)) (node (node (lf 47832447000599) (lf 1108016358136594502) (lf 47832447000599) (lf 47832447000599)) (lf 130855776895118) (lf 3440973) (lf 882782497342144524)) (node (lf 89464347826477860678565896) (lf 1745101) (lf 734172511369134104) (lf 81368558387220)) (node (lf 134153036538004) (lf 68727329169461) (lf 837765199141748782) (lf 84665751093274))) (node (node (node (lf 109962438246537) (lf 1126010965704917030) (lf 109962438246537) (lf 109962438246537)) (lf 1548473) (lf 3178773) (lf 1135039058432458864)) (node (lf 50031738740763) (lf 64327135158341) (lf 3408225) (lf 909804095509184524)) (node (lf 103365905588364) (lf 729169) (lf 878297595318222876) (lf 1098959680723894292)) (node (lf 8120639513) (lf 140204444672183) (lf 963869287243235380) (lf 1098962979258777626))) (node (node (node (lf 43433863553039) (lf 1126007667169984554) (lf 43433863553039) (lf 43433863553039)) (lf 1646665) (lf 3227941) (lf 134148203626529)) (node (lf 103914386186381) (lf 65426780905495) (lf 3252619) (lf 693632410490978318)) (node (lf 3288719401) (lf 8255266891) (lf 1116982328255512604) (lf 115454224138262)) (node (lf 67624193450027) (lf 136905574121656) (lf 927843788759089210) (lf 111055640772644))) (node (node (node (lf 96766755176584) (lf 1126015363751493682) (lf 96766755176584) (lf 96766755176584)) (lf 1495239061920104460) (lf 3309875) (lf 74771488604168)) (node (lf 29140078370853) (lf 52232909840411) (lf 3359103) (lf 693635709831168020)) (node (lf 16174686377) (lf 139654084813006) (lf 900827139132686376) (lf 111055640870934)) (node (lf 8389107765) (lf 14020102025499227619388) (lf 1135017070347386952) (lf 134148203790372)))) (node (node (node (node (lf 581655) (lf 1071964470836232230) (lf 581655) (lf 581655)) (lf 12819325087) (lf 3187075) (lf 1135023667417153620)) (node (lf 5838921751) (lf 7583965261) (lf 3195219) (lf 7231817308207136849932)) (node (lf 127555161366664) (lf 1679517) (lf 900809545872900120) (lf 81367216242708)) (node (lf 30239992635415) (lf 139104664330421) (lf 954858789453594670) (lf 1098962979258679322))) (node (node (node (lf 24740957921293) (lf 107756703334442) (lf 24740957921293) (lf 24740957921293)) (lf 1614019) (lf 3490073) (lf 1144052856904466556)) (node (lf 120409073901723) (lf 12544308436063486623764) (lf 3162467) (lf 909804095509250060)) (node (lf 25841409253391) (lf 1908841) (lf 900809546141335580) (lf 7748542319452104507412)) (node (lf 16711622839) (lf 136356019486902) (lf 1135006073083625524) (lf 9002893898167406329882))) (node (node (node (lf 113260302041231) (lf 945866977925742634) (lf 113260302041231) (lf 113260302041231)) (lf 15570903236) (lf 3326247) (lf 1098993765584617505)) (node (lf 12684861581) (lf 1761490) (lf 3506553) (lf 78070023503886)) (node (lf 3288702993) (lf 16980517037) (lf 837759151492251678) (lf 107756703236118)) (node (lf 67623924883483) (lf 68727732002875) (lf 981891933633462330) (lf 134148203560996))) (node (node (node (lf 46732801155093) (lf 1071964470836248644) (lf 46732801155093) (lf 46732801155093)) (lf 1679557) (lf 3440961) (lf 74771488620552)) (node (lf 160532187676709) (lf 67626072629275) (lf 878297594512916496) (lf 9224065672569438814228)) (node (lf 168229171789875) (lf 13577380161132323012656) (lf 927848736896958504) (lf 115454224416790)) (node (lf 12685107381) (lf 16980599029) (lf 963882483530252364) (lf 1098993765584617508)))) (node (node (node (node (lf 40134926016521) (lf 127550328717350) (lf 40134926016521) (lf 40134926016521)) (lf 17114325175) (lf 3482023) (lf 1135024766928781398)) (node (lf 101715094446217) (lf 7583965201) (lf 3342675) (lf 76969169682444)) (node (lf 1342130966965354539) (lf 6376087631) (lf 981891931351760920) (lf 1044916484390076436)) (node (lf 16510288055) (lf 138554908508340) (lf 1135002774548742190) (lf 84667093303322))) (node (node (node (lf 95118293082253) (lf 127550328553514) (lf 95118293082253) (lf 95118293082253)) (lf 178125984563269) (lf 3375389) (lf 84671052791834)) (node (lf 1286173) (lf 16443416773) (lf 3342691) (lf 1125976880844259340)) (node (lf 91277957943850287122137102) (lf 136905372803241) (lf 927831143905607708) (lf 9003056024455457079316)) (node (lf 12416524441) (lf 113643749955258445950812216) (lf 918841538581725238) (lf 1125984577425817626))) (node (node (node (lf 82208726765350394861289480) (lf 1126015363751493674) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1486246156383649867) (lf 3260715) (lf 666607514191822856)) (node (lf 104464276209806) (lf 5973401673) (lf 3342715) (lf 81366410772500)) (node (lf 11879702701) (lf 16107798700) (lf 954870333990141982) (lf 134148203528214)) (node (lf 137451705696443) (lf 13946297033705294348346) (lf 1135014320964337722) (lf 4698030116))) (node (node (node (lf 117110136316053) (lf 9224281871739832057924) (lf 117110136316053) (lf 117110136316053)) (lf 43435743043599) (lf 3547567) (lf 1098953083654127624)) (node (lf 3691372583) (lf 16846119115) (lf 927848735286345744) (lf 882786895388770324)) (node (lf 29140480991253) (lf 16175194289) (lf 810742501865848876) (lf 137447141326870)) (node (lf 12685058205) (lf 2072765) (lf 1135019267223158860) (lf 107756703268902))))) (node (node (node (node (node (lf 188425) (lf 111055640870950) (lf 188425) (lf 188425)) (lf 4228341815) (lf 140204511772862) (lf 1135020368882270286)) (node (node (lf 116560313417877) (lf 1126010965704917062) (lf 116560313417877) (lf 116560313417877)) (lf 15973605578) (lf 3244363) (lf 666609713483513868)) (node (lf 22542605918217) (lf 1794253) (lf 1116982327450206224) (lf 1125981278890655764)) (node (lf 103366442524820) (lf 68727597867093) (lf 1116987276527599660) (lf 945840589646364698))) (node (node (node (lf 110512261243017) (lf 945866977925742630) (lf 110512261243017) (lf 110512261243017)) (lf 1564861) (lf 3440913) (lf 1117012567442522202)) (node (lf 32437673631771) (lf 185823505596499) (lf 3359067) (lf 1071933684510408716)) (node (lf 26941055082509) (lf 6376054815) (lf 756694358065217564) (lf 945837291111596052)) (node (lf 3825639449) (lf 1684412239320891446) (lf 918833290969448500) (lf 84667093368858))) (node (node (node (lf 112161729937549) (lf 945863679390810154) (lf 112161729937549) (lf 112161729937549)) (lf 5302198343) (lf 3522845) (lf 137447141097505)) (node (lf 10478020867438799912972) (lf 65426781003847) (lf 3178869) (lf 78067741671438)) (node (lf 130853696299150) (lf 8255299691) (lf 981874339434151964) (lf 2550431766)) (node (lf 34638576115755) (lf 136905641238713) (lf 1135007172595253302) (lf 9224470999834437779482))) (node (node (node (lf 97316510998665) (lf 1098989367538040882) (lf 97316510998665) (lf 97316510998665)) (lf 119860593516738) (lf 3195187) (lf 74771488489480)) (node (lf 270365) (lf 8120901657) (lf 3473789) (lf 693635708891643924)) (node (lf 11879686289) (lf 140203907735759) (lf 774711505823563816) (lf 111055640805398)) (node (lf 4094124061) (lf 139654822838458) (lf 963880284506996808) (lf 945863679390810148)))) (node (node (node (node (lf 319503) (lf 107756837699622) (lf 319503) (lf 319503)) (lf 4228309039) (lf 1056893) (lf 1080980469741125716)) (node (node (lf 3691241495) (lf 1126030756914511942) (lf 3691241495) (lf 3691241495)) (lf 5436465229) (lf 3457357) (lf 76970511745036)) (node (lf 128105521160329) (lf 2072789) (lf 810737553325326360) (lf 909808493555662868)) (node (lf 1499191) (lf 1675405039931916340) (lf 900827139535339566) (lf 84667093270554))) (node (node (node (lf 109962438312073) (lf 1098993765584617510) (lf 109962438312073) (lf 109962438312073)) (lf 1548465) (lf 3326229) (lf 1135039060579942512)) (node (lf 1270064576834273307) (lf 46734814781461) (lf 3440993) (lf 1071933684510441484)) (node (lf 1433647) (lf 12987084340326780502048) (lf 810737553593761820) (lf 1125981278890770452)) (node (lf 12416639157) (lf 136905775308983) (lf 981883685752750132) (lf 1125984577425653786))) (node (node (node (lf 96217938927759) (lf 130849266253866) (lf 96217938927759) (lf 96217938927759)) (lf 57729259987013) (lf 3260709) (lf 137447141163041)) (node (lf 10537361549) (lf 103367511432038939215151126) (lf 3408249) (lf 78067876003854)) (node (lf 3288719377) (lf 8255266859) (lf 1134996726765027356) (lf 134148203511830)) (node (lf 32439015923739) (lf 2056315) (lf 954865386523361338) (lf 115454224154660))) (node (node (node (lf 1220629) (lf 1099005860212703282) (lf 1220629) (lf 1220629)) (lf 1495239061920055308) (lf 3326259) (lf 1098953083654012936)) (node (lf 1315079681447624741) (lf 67626072694859) (lf 3383707) (lf 7231817312605183361044)) (node (lf 16174686353) (lf 139654084812974) (lf 918826693899681832) (lf 137447141163030)) (node (lf 4094009373) (lf 1711438235534573628) (lf 1144024269602144328) (lf 945866977925742628)))) (node (node (node (node (lf 581671) (lf 1098986069003108390) (lf 581671) (lf 581671)) (lf 17114325179) (lf 3252619) (lf 981902377450422358)) (node (lf 84628054252200188107210772) (lf 5436448785) (lf 3227987) (lf 7748326142271943819276)) (node (lf 127555698237576) (lf 2072733) (lf 927848735823216664) (lf 882786895388819476)) (node (lf 65424633258023) (lf 138555110105300) (lf 963877534318641198) (lf 1125984577425555482))) (node (node (node (lf 42333143965709) (lf 4698030122) (lf 42333143965709) (lf 42333143965709)) (lf 1663171) (lf 3522841) (lf 882786895388745748)) (node (lf 102265185861787) (lf 12544308436063486509076) (lf 3228003) (lf 945832893065084940)) (node (lf 61026049810471) (lf 62129453998121) (lf 900827138327379996) (lf 9002920916466635718676)) (node (lf 12416622761) (lf 139654554370230) (lf 1144013272338382900) (lf 9224254827052323602458))) (node (node (node (lf 113261375783055) (lf 1098989367538040874) (lf 113261375783055) (lf 113261375783055)) (lf 13490487432) (lf 3424553) (lf 630578717172793352)) (node (lf 17044242358287) (lf 16510542034) (lf 3187075) (lf 882783596853936142)) (node (lf 7583703085) (lf 16174915757) (lf 878304192522305566) (lf 4697931798)) (node (lf 138001394393243) (lf 68727731871803) (lf 1080966176089964602) (lf 135247849406500))) (node (node (node (lf 46732801187861) (lf 1098986069003124804) (lf 46732801187861) (lf 46732801187861)) (lf 13758931085) (lf 3473729) (lf 1098953083654029320)) (node (lf 30239724216359) (lf 12765696389844702937114) (lf 810737552788455440) (lf 81366410887188)) (node (lf 168229171806259) (lf 111225898279995991730552880) (lf 954855490918711336) (lf 127550328717334)) (node (lf 12685107373) (lf 2072827) (lf 981896879892283468) (lf 1126015363751493668)))) (node (node (node (node (lf 40134926082057) (lf 130849266253862) (lf 40134926082057) (lf 40134926082057)) (lf 12819226783) (lf 3514795) (lf 1144031966183538774)) (node (lf 12349284500) (lf 1728595) (lf 3391829) (lf 1071933684510392332)) (node (lf 1342130966965370923) (lf 8523604059) (lf 1116982327987077144) (lf 1098959680723828756)) (node (lf 16510337207) (lf 2023543) (lf 1135014320159031342) (lf 909811792090578970))) (node (node (node (lf 112710479126669) (lf 134148203626538) (lf 112710479126669) (lf 112710479126669)) (lf 178126521434181) (lf 3391773) (lf 1125984577425514522)) (node (lf 15944730714125) (lf 14295802005) (lf 3285391) (lf 1098955282677547020)) (node (lf 131403519221903) (lf 132506789159081) (lf 927848736091652124) (lf 9224470996535902896148)) (node (lf 16711622825) (lf 113643749955258445145505848) (lf 927848737836482614) (lf 9002920919765170602010))) (node (node (node (lf 82209907429036952849072140) (lf 1126034055449444394) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1486246157188956235) (lf 3309867) (lf 666607514997129224)) (node (lf 10671571086) (lf 5973385289) (lf 3375485) (lf 81368558256148)) (node (lf 11879702697) (lf 16913105068) (lf 963877533244899358) (lf 135247849373718)) (node (lf 137451571470490) (lf 140204713140411) (lf 1144016570873266234) (lf 111055640870948))) (node (node (node (lf 117110136348821) (lf 9224317900536851087428) (lf 117110136348821) (lf 117110136348821)) (lf 61028197556239) (lf 3178821) (lf 882780298453483528)) (node (lf 1324087980348211239) (lf 16846119067) (lf 954852740864573456) (lf 81368558370836)) (node (lf 64324987412517) (lf 132507192074417) (lf 837764099630121004) (lf 84665214205978)) (node (lf 16980091061) (lf 2089087) (lf 1135019269370642508) (lf 4697964582))))) (node (node (node (node (node (lf 319497) (lf 115454224252966) (lf 319497) (lf 319497)) (lf 4228341807) (lf 140204511707326) (lf 963886881576763476)) (node (node (lf 30238650343447) (lf 1126015363751493702) (lf 30238650343447) (lf 30238650343447)) (lf 13893189774) (lf 3293515) (lf 666609714020384780)) (node (lf 57727112241189) (lf 2072795) (lf 1134996725959720976) (lf 81367216209940)) (node (lf 134153036562613) (lf 68727597867061) (lf 1135001675037114412) (lf 1098962979258662938))) (node (node (node (lf 92369178460297) (lf 1071967769371164710) (lf 92369178460297) (lf 92369178460297)) (lf 1564857) (lf 3457297) (lf 1135026963804553306)) (node (lf 50029859676187) (lf 119860996235458) (lf 3391835) (lf 1098955282677284876)) (node (lf 11879686285) (lf 6375989279) (lf 774708756574732316) (lf 1044916484390141972)) (node (lf 8120639541) (lf 1684415537855774774) (lf 927848737702264884) (lf 909811792090644506))) (node (node (node (lf 112161730035853) (lf 1071964470836232234) (lf 112161730035853) (lf 112161730035853)) (lf 5839069255) (lf 3359007) (lf 130849266090017)) (node (lf 86322065875085) (lf 47834326425623) (lf 3309941) (lf 78067875889166)) (node (lf 130854635823246) (lf 7449960523) (lf 1080953531236483100) (lf 3355738134)) (node (lf 34638576115739) (lf 136905708437688) (lf 1135014320695902262) (lf 3355754532))) (node (node (node (lf 96766755192972) (lf 1126010965704917042) (lf 96766755192972) (lf 96766755192972)) (lf 1679437) (lf 3227955) (lf 1125974681820774408)) (node (lf 270361) (lf 1794139) (lf 3506557) (lf 693635709025861652)) (node (lf 16174686381) (lf 140203907735727) (lf 810740302842593320) (lf 115454224187414)) (node (lf 8389107771) (lf 2072701) (lf 1117002669690388552) (lf 1098986069003108388)))) (node (node (node (node (lf 581647) (lf 909834881834975270) (lf 581647) (lf 581647)) (lf 12819325111) (lf 1056889) (lf 1117009266760155220)) (node (node (lf 5838725143) (lf 1108019656671526982) (lf 5838725143) (lf 5838725143)) (lf 5436465225) (lf 3359055) (lf 1044912086343401484)) (node (lf 101166882300040) (lf 1745053) (lf 837759151089598488) (lf 945837291111497748)) (node (lf 31339772796967) (lf 1675407238955171892) (lf 918841538044854318) (lf 909811792090546202))) (node (node (node (lf 900812294652559497) (lf 1108000964973576230) (lf 900812294652559497) (lf 900812294652559497)) (lf 1515697) (lf 3408153) (lf 1135043456478969976)) (node (lf 1270064576834289691) (lf 64327135158293) (lf 3490145) (lf 1098955282677317644)) (node (lf 26941189349415) (lf 2900074) (lf 819744752848519196) (lf 882786895523250196)) (node (lf 12416639145) (lf 139654621749462) (lf 1080962877555081268) (lf 7453367395972985421850))) (node (node (node (lf 113810124972175) (lf 134148203790378) (lf 113810124972175) (lf 113810124972175)) (lf 99135754527527676485877768) (lf 3309861) (lf 945863679390810145)) (node (lf 10537312397) (lf 103367511432038939215052822) (lf 3424633) (lf 78068681326606)) (node (lf 7583703087) (lf 7181262891) (lf 1135014318951071772) (lf 2818883606)) (node (lf 67623924949035) (lf 69827377979483) (lf 963872585778118714) (lf 134148203528228))) (node (node (node (lf 29139004497941) (lf 1126034055449444402) (lf 29139004497941) (lf 29139004497941)) (lf 1679563) (lf 3350935) (lf 74770146443272)) (node (lf 160531650773029) (lf 50033349713947) (lf 878285499884830736) (lf 7748326146669990330388)) (node (lf 32439284441139) (lf 131957436039342) (lf 918841537642201128) (lf 107756837699606)) (node (lf 8389107757) (lf 1711438235534524476) (lf 927853686511222860) (lf 1098989367538040868)))) (node (node (node (node (lf 1122313) (lf 111055641034790) (lf 1122313) (lf 1122313)) (lf 12819292335) (lf 3350935) (lf 981902379597906006)) (node (lf 84628054252200188107210760) (lf 7583965257) (lf 3277139) (lf 9224065668171392303116)) (node (lf 32438747504683) (lf 1135026967093543068) (lf 954852741401444376) (lf 909808493555695636)) (node (lf 65424633258007) (lf 138555110105268) (lf 981880387217866798) (lf 84665751126042))) (node (node (node (lf 42334217805837) (lf 111055640870954) (lf 42334217805837) (lf 42334217805837)) (lf 1728707) (lf 3244315) (lf 945837291111456788)) (node (lf 119857371906203) (lf 16443416787) (lf 3260771) (lf 1044912086343630860)) (node (lf 61026049810447) (lf 66527500509225) (lf 918823944650850332) (lf 8560235087493820203028)) (node (lf 12416622745) (lf 2039929) (lf 837769597188259894) (lf 909811792090808346))) (node (node (node (lf 113261375897743) (lf 1126010965704917034) (lf 113261375897743) (lf 113261375897743)) (lf 127556839309448) (lf 3457321) (lf 8559919828922833928200)) (node (lf 86441664369572614550798358) (lf 16510542034) (lf 3219847) (lf 1098956382189010958)) (node (lf 7583703081) (lf 16913400012) (lf 900827138461597726) (lf 111055640772630)) (node (lf 138001528610971) (lf 69827243499579) (lf 1116994973108994106) (lf 137447141097508))) (node (node (node (lf 1243039680132481045) (lf 7748542345840383574084) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 1679501) (lf 3506497) (lf 74770146476040)) (node (lf 3154452519) (lf 16846119123) (lf 837759150552727568) (lf 81366679322644)) (node (lf 1482805) (lf 13577380161131920359472) (lf 981877088682983464) (lf 134148203790358)) (node (lf 16980091067) (lf 2072821) (lf 981896882039767116) (lf 1126034055449444388)))) (node (node (node (node (lf 92919001391241) (lf 134148203790374) (lf 92919001391241) (lf 92919001391241)) (lf 17114325167) (lf 3244301) (lf 1080983768276009050)) (node (lf 12349284488) (lf 50033618231379) (lf 3424597) (lf 1098955282677268492)) (node (lf 1417261) (lf 6376087583) (lf 1134996726496591896) (lf 1125981278890704916)) (node (lf 1515577) (lf 69827109511223) (lf 819754099167117364) (lf 945840589646413850))) (node (node (node (lf 112711552966797) (lf 137447141163050) (lf 112711552966797) (lf 112711552966797)) (lf 178126521466949) (lf 3440925) (lf 1125984577896005658)) (node (lf 85835946946058649289785356) (lf 16443416725) (lf 3457393) (lf 8560199054298754662412)) (node (lf 131404458745999) (lf 136904835670185) (lf 954852741669879836) (lf 84664945688598)) (node (lf 16711622809) (lf 113643749955257345633878072) (lf 954863187500105782) (lf 9224281848650087874586))) (node (node (node (lf 82209907429036952849072136) (lf 1098986069003108402) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1486246157188972619) (lf 3326251) (lf 9002677715489687502856)) (node (lf 12751986842) (lf 8120901717) (lf 3391869) (lf 945837291111366676)) (node (lf 11879702673) (lf 1957999) (lf 981874339568369694) (lf 137447141064726)) (node (lf 137451705688218) (lf 139654890217690) (lf 918844286085726280) (lf 115454224252964))) (node (node (node (lf 98966516727957) (lf 9003083072441500418116) (lf 98966516727957) (lf 98966516727957)) (lf 61028197523471) (lf 3293509) (lf 1098953083654291464)) (node (lf 1384489) (lf 138003407790235) (lf 963877532305375248) (lf 909808493555646484)) (node (lf 64324987412501) (lf 16175145137) (lf 954857689941966892) (lf 84665751076890)) (node (lf 12684992669) (lf 115457138711704186634616894) (lf 954876383787122766) (lf 115454224187430))))) (node (node (node (node (node (lf 581641) (lf 127550328553510) (lf 581641) (lf 581641)) (lf 4228341791) (lf 140204243271870) (lf 981901277938794580)) (node (node (lf 3691192343) (lf 1099009158747635782) (lf 3691192343) (lf 3691192343)) (lf 130855776895118) (lf 3391821) (lf 76968364261388)) (node (lf 89464347826477860678582280) (lf 1794205) (lf 1135014318145765392) (lf 882786895388786708)) (node (lf 134152768102548) (lf 66528305913909) (lf 810743601377476654) (lf 1125984577425539098))) (node (node (node (lf 109961364504713) (lf 1098989367538040870) (lf 109961364504713) (lf 109961364504713)) (lf 1564849) (lf 3490065) (lf 1144034163059310682)) (node (lf 50031738724379) (lf 1744981) (lf 3318163) (lf 76969169731596)) (node (lf 12684992653) (lf 8523603999) (lf 783715955829489692) (lf 1071938082557018132)) (node (lf 8120639529) (lf 140204444672215) (lf 954862087988478004) (lf 945840589646479386))) (node (node (node (lf 1171471) (lf 1098986069003108394) (lf 1171471) (lf 1171471)) (lf 5839118407) (lf 3178789) (lf 130850541649970)) (node (lf 10537361557) (lf 65426781003799) (lf 3211639) (lf 78070023372814)) (node (lf 1450033) (lf 7449960491) (lf 1080971123422527516) (lf 4697915414)) (node (lf 34638576050203) (lf 136905708339384) (lf 918836589504331834) (lf 4697931812))) (node (node (node (lf 96766755192968) (lf 1098993765584617522) (lf 96766755192968) (lf 96766755192968)) (lf 42336231399437) (lf 3277107) (lf 74770146426888)) (node (lf 270353) (lf 52232909905995) (lf 3539325) (lf 693635709294297108)) (node (lf 11879653521) (lf 132507191861423) (lf 837761900606865448) (lf 4698030102)) (node (lf 4094074909) (lf 1711438235534573684) (lf 1135017068199903304) (lf 115454224416804)))) (node (node (node (node (lf 319511) (lf 945863679390810150) (lf 319511) (lf 319511)) (lf 12819325103) (lf 1056881) (lf 1135023665269669972)) (node (node (lf 47832447049751) (lf 9002956974950468698186) (lf 47832447049751) (lf 47832447049751)) (lf 5436448841) (lf 3162451) (lf 693631311784656908)) (node (lf 127555698294953) (lf 2072781) (lf 878304192119652376) (lf 1098959680723795988)) (node (lf 34638307680295) (lf 136905641074869) (lf 927848737299611694) (lf 945840589646381082))) (node (node (node (lf 1155085) (lf 1126015363751493670) (lf 1155085) (lf 1155085)) (lf 104466222612656) (lf 3424537) (lf 1144052854756982908)) (node (lf 102815008792731) (lf 64327135043605) (lf 3514795) (lf 1125976880844193804)) (node (lf 34637770743847) (lf 1589410) (lf 837759151358033948) (lf 1098959680724058132)) (node (lf 12416639129) (lf 139654621749430) (lf 1116991674574110772) (lf 7748515301152875118618))) (node (node (node (lf 95668115996815) (lf 137447141326890) (lf 95668115996815) (lf 95668115996815)) (lf 128106595131529) (lf 3326245) (lf 1098986069003108385)) (node (lf 12684861589) (lf 16510542034) (lf 3449251) (lf 882783596853903374)) (node (lf 3288703017) (lf 16980517069) (lf 1144003926019784732) (lf 3355754518)) (node (lf 67623924949019) (lf 69827377979451) (lf 981886984287633466) (lf 3355787300))) (node (node (node (lf 46731190542357) (lf 909834881834991684) (lf 46731190542357) (lf 46731190542357)) (lf 13758980237) (lf 3408193) (lf 882780298319020040)) (node (lf 160532187643941) (lf 67626072694811) (lf 734172510832263184) (lf 9002704743684521541652)) (node (lf 168228903354419) (lf 13577380161132323209264) (lf 927833893154439208) (lf 111055641034774)) (node (lf 8389107741) (lf 16980599029) (lf 954875282128011340) (lf 1126010965704917028)))) (node (node (node (node (lf 4899282953) (lf 115454224416806) (lf 4899282953) (lf 4899282953)) (lf 12819292319) (lf 3449251) (lf 1135024764781297750)) (node (lf 84628054252200188107194376) (lf 5436416017) (lf 3293523) (lf 76968632811532)) (node (lf 1342130966160048171) (lf 6376087639) (lf 981874339165716504) (lf 945837291111530516)) (node (lf 12752191671) (lf 136355885252788) (lf 1080971124630487086) (lf 882790193923702810))) (node (node (node (lf 1207006484530069517) (lf 115454224252970) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 46734412161093) (lf 3293467) (lf 1098959680723755028)) (node (lf 119859250954395) (lf 14295916693) (lf 3309923) (lf 1098955282677383180)) (node (lf 61026049777679) (lf 136905372803273) (lf 918841536836894748) (lf 9002956945263654748180)) (node (lf 16711622837) (lf 113643749955258445950943288) (lf 900827140072210486) (lf 945840589646643226))) (node (node (node (lf 1187857) (lf 1098993765584617514) (lf 1187857) (lf 1187857)) (lf 50033081294923) (lf 3244331) (lf 666607514057605128)) (node (lf 105014032031887) (lf 5973401685) (lf 3244411) (lf 8781532962685419290638)) (node (lf 7583703057) (lf 16913399980) (lf 918841536971112478) (lf 115454224154646)) (node (lf 104466222637210) (lf 13946306041455445753914) (lf 1135009371618508858) (lf 107756703334436))) (node (node (node (lf 99516339658901) (lf 9002920942854914785348) (lf 99516339658901) (lf 99516339658901)) (lf 1695823) (lf 3522881) (lf 1098953083654062088)) (node (lf 3691323431) (lf 14698569883) (lf 900809545336029200) (lf 81367216193556)) (node (lf 33538661834789) (lf 16175194345) (lf 1134999476013858856) (lf 135247849635862)) (node (lf 12685058221) (lf 16980549821) (lf 1117004868713644108) (lf 3355787302)))) (node (node (node (node (lf 110511187435657) (lf 135247849635878) (lf 110511187435657) (lf 110511187435657)) (lf 17114325151) (lf 3375377) (lf 1080983770423492698)) (node (lf 101165338624136) (lf 185823237144659) (lf 3359063) (lf 76969169698828)) (node (lf 26941055131685) (lf 6376054863) (lf 734173611149213724) (lf 882786895388885012)) (node (lf 3825655849) (lf 66528440148023) (lf 837768497676632116) (lf 1098962979258712090))) (node (node (node (lf 94568470151309) (lf 107756837699626) (lf 94568470151309) (lf 94568470151309)) (lf 116561655931074) (lf 3473693) (lf 4697931809)) (node (lf 10478020867438799962132) (lf 1098995421161226388) (lf 3482023) (lf 666610813532012558)) (node (lf 104465417232526) (lf 136355549880488) (lf 963859940924637212) (lf 84667093172246)) (node (lf 1531963) (lf 136905775554793) (lf 963877534855512118) (lf 9002956948562189631514))) (node (node (node (lf 82209907429036952849055752) (lf 137447141326898) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 120410416455883) (lf 3359023) (lf 74769341005832)) (node (lf 12751986830) (lf 8120901705) (lf 3416479) (lf 1098959680723664916)) (node (lf 16174686383) (lf 69826572574767) (lf 981891931754414110) (lf 107756703268886)) (node (lf 1548349) (lf 139654890217658) (lf 927851487487967304) (lf 137447141163044))) (node (node (node (lf 116558702772373) (lf 945866977925742662) (lf 116558702772373) (lf 116558702772373)) (lf 100949364644900102929465358) (lf 3342661) (lf 666609713080860684)) (node (lf 26940786663461) (lf 1126020317460381850) (lf 981874338628845584) (lf 945837291111481364)) (node (lf 64325255864357) (lf 132507124957360) (lf 981879287706239020) (lf 882790193923653658)) (node (lf 16980091053) (lf 140204578889967) (lf 963883583041880142) (lf 107756703334438))))))
set_option maxRecDepth 524288 in
private def p14550 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa5422a8108899b0d1c266426f84de098219fc3bf067d253e18184de8e03253c38082ab0fc9253e15482ad0df125360fb8182929711942498171054205d4153808292930d1c196436987fe0da245ac8b502e1229e1df839488ef11dc1a688a6928f02fc06a8445087125160f783e886e7055c14c8372928708cc1b18282928308cc142493f83520ee249ec2ef054124ee10f80d89273057c1ab49378422037a48cc34b123124d610880b101b90eae1d581b0926700d4498c0c1125f23941f5492d834a0e141dc492b82d601a2494c37706d923be18183090549019e022804102c6019a0eec08300fe06d404e41db839a0744374418983b6088c0ee4187831208a40c344c5839a23ba1c6c38d0542125c2624927855a22fa02dc0c100b6106421f492585da0a82491c8a902dd24860628044923f05d448ec0c5010503b607e811d01d91126224811892371374239447b88f608ea48cc1cd11550a8e17582a2896b0bac25a4917915e05ba266c1330999236609088d8922b008c0dc809e8cc700140078662922713742374911801a202a487c1f103ad24360ca8172921707dc0ac822e92130aa4387490782d6014a482c2a705ca0a82481c817120300443ab43c587be086420341b183620f120cdc45902e106660cd8225033123fe17288fd84ca11da3a5c00f0e9523ee15b82a4919701b404b43a591960a82127c3fb074908fe127823e91d7003c3a3474583261d12334c0050cd1233e3e380110e85227e030802889931324196489383a60754117427384e609023f9c17502e113ae16182c70e8d137e1f883e089af22d40b744d380221d3a267c0110ea1132624b829e8987232c12d44bf818a02da25bc2ed05450936170824c8957038c3f940bd81c602f2254c0e309ad129e20588ea88f31034449414d881e0532236c0e3113d0ff60d988ce877b10341de43bb881a0eea1dbc40d076d030607180c0817f038c05f40c381c6030a073c40907f901660738058877310341dc405f81ce017a1b7c40f06dd0dd62078374812f039404b409381ca024a04ac0e501290fa620583e887db102c1f643e788160f9a1f5c40b07d50dc62078370888711e4221446b88da11aa215c46d085510de2538436891712fc245449d899e1272252c4df0949121e26f8486894713ac251441d8992107223ac4d309850cb625b832c865712ac195447389520caa110c47504410a56239822081ab038406a405d81ce01720aac29502a912be0f484ae80b7039c02d48958462225247cc1b311a111de1a6825a854b08d4152426184660982238c107044211c4229c4cf08a5119e110847908ed116622c84668e93003c3a448f780c2010a47ac11701ea03b20a2c137026a1fea0a1c143044e051222fc4eb08bd236622380ec81d705ec0754447865a236422348f385de12d2478c121023112d625a82a291df0d2c44e44b9832222aa240c4b9065910ce1a68258849b025c126848108650556207815506660dd2476c16300c90dce207837291d707bc1f548e9846e0a3c13548e781c6078c05380be8983039c01980c283d7038c0f58031018512be205838907d9120623c8480884f1304257842680b7055c14c805a8837038c0f7841b113d235e07188d691cb1394220c4af0881238e0e88118885b038c04b842d017d23860d280e305c601b40494455897e1152263c0e5098d10be267842e91bf039404b805f085e133c21148db89a210c62578430829b05341ba489f83de030a449c38511bd1096030828488331064212444589d6111226ac8db093909061188240898f025c21680c288c7118c259c4d5098d0916122823a889b113411d423d847a11340774413865a06fc2598413113d12c623d823c887712c41964259865a224c12c442d8876137c21644bd883212f246fc1e907d9237626584dd89be137223fc23d08fe113c078444d889a11f6253847c91b7133c270447b865a11ec46cc4d30961235e0f780bf0837110420d84e507d9235619c83c88fe71fcc061449b8656126c159489586020c0c120425f84be0a12237c46f044113361968895022d08fe118823e882f105c26647f3865610ec26f84a8817b233405e449b8952137c24d44ad883612b419544e989d613a23f7c7f305da1fba21ac4c90869234e0b081f7025123460fb8184919f07dc0b0822e919b1104110841b08e912ee10681d688b312ec22c48a7914e0462465c4570925135e0f784d684c708cc13144d788160884061846f093f137c21d448d8992135a241c4eb093d1176275848c882b105422e411b869a0974453811a88a3105422844578992120a224c45701da104c22448c9855222fa227c415089d1046150848f082211ec1aa88c784ca08f2462c4570826124c15048c385520a8411e88a3091d10a62698428918305c445d82a0892f129c24b44b5896a0cb245fc32d054212d625a84958976125245ec2a302e622ee24b84a708d122e60c988ab865a22ac0b948b7896a0cb245ac0f108c222ce2698446916322b4457c8ab065922b60bd81709127224c24148ab896a22a625d84669133226412e48a788b612162538484914b226412d4891868e224244cc8990905228e269847a91430184029489f88ae046244ec32d112a046a44dc4c908ad2266209889789660cb2448c891065a225622b8893899212ca448c1330235) (q (ReplayFast.packedGroup 6 0x59e0b38068891b07440e6877c88eb11d43da888310fd11d623a888505e21eda23ac2ed05d61ee2179c25708e61294179447186220d6a000c50d0a1e0002234c163025107f60fe812888cb00e4476446391ba0ef2230c4610c9a18d4157865088c3118431982ad0c9d118615482ab0c6d116615a82a4886b06ac458419b8396066c4ba441b883610d417682ef10f110d643d82f110e9106e3d987af05d61eb21f1c3e30f0e1e0c175878087c71fbc17882ef0fd50f661ec882f0f1e0bc441143d987b20bbc175878c87b320a43c943d7877e203c40982ad0e0d0efe1df89090e190efe15782ab10550ed606e804e875f013406d406582d601921c5c21103b10d1e0668314866b062414fc1d9042202d214dc3a7059d0a061208303054909be1388240849f0a9c4634219936a1fea09bc845026e1fe20e0c2a908c1069e205841a83170d2c4714173818a02ca076c0ed11ed022e008808a82df0d6c056c1f303ad02461f783dc811b0c0c1ad408b8116262c0c582ed011a02b421a8465092605cc04884b6811b023445e408b930e05bc007808b10321fec19a881d03960fbc0e0881b034e0ed20e0c949068e125c24088ab012211ac231829e834f0a0417c826282df269c00787fb0696248a045c0110116069c0b782c7032a257c0078195058e0e04410824f07de0a9c1d141a793120aa404589ad1176062e0e5898482df26b4045c00f0f8e062c045829b02dd062e0c58331130e0bb44c482a9124a05ec24788c1001e000c4598475038a070431f864101de03c41c581a7029e11c2045c18b05da08644c4892509261264007843508d6022c410421985da0864153800f1042073c1a483d884330ebc4d3418b8432262c4c3826f03160a6e15383ef1361062e137816f85360efc1f788a702ea05bc0c583ad85a20ec20b7c16f09ae11a408e847d118d09be13783ff0eea0aa43ba898702f60eb40df83e307be0b941f2838c875b05ec4608961115909be4c482a9001e206c3e387fb02f6072c1a388c108b20b94090826f0d4108664d3821909b20eb43f943af877e073c177893d12b6124c24c8175091a11ac453817307ca062c1d783d68abf034c2af43ad877e073c40a819112be05cc160846907620eb424b8401127a065c15381ab13291fce0e78881055224f424c846b02e6064440a44d9839e0bbc05084d904660cbc0c485cf06020fd44d844d99146073c17787f284330864445821909b11fce49e8493093210d44cd44d9839e0bbc26c82a70552221c4d583d889b3073c49e849908d605cc0c8881a8433269c10c87f287b326544d8817507ca05c426c83d8868708cc0004219839e0d0c25c82a711e60b044de83bf132a0ec41d681ab043123ce1a188f28fe725cc4d3408b839e022a259c3ef06b512464cf898288c70a9c3f9424f903e2074163819511760fbc14f81bf09220f7c259824e876b002436843a387320e4c0ba83b502de118c1d149bd855220724ddc2ab048926e61558962936f13741f649b580221d324d9c01100261d32491c75312461fea4d8c3bf072526be0078766935b003c40f48a385521dd64c48774848b10ec26488a3048926ae1a58343109526a63b0834b0ef1269e007882091070bbc441477780261dda4d2c3ef06a919b6001866c9347087c20348c7918e0d6a4d0c167021d22a64548347116d267e1a6874c933b0f741f0821303ad264e1f7899309bd263e1f7839888a711ac4c7410788a6041a4cdc46b0115266613682609247248c479408b82e6022c056499784ce048423b482985da20a23b2c00f0ec9243618583948fe71fcc1cc48bb858e22ec4864995877e0e5a10cc219032d264e1ee8213080d26460e581cf0fa91fa60be87e8931f0d142404461855e1c5a19ac2a902f60cd4230848f131d021e2358086931f0a7c048816e8de705f4379492392461202472c8e5094d021e03a808702dd263603080409317003c40a4989801e20724c3c00f0f8d261600787fa92f7073c42746d592f6120222fc34d0da911660e5897504871164456413988be04e211cc2430471260e176832d1132125c12384b68563127415844c385da130c492c2a912492606008875492ff084406e44a389460faa4bec2ab12f922d609088b48e3705ec0bc871a8947136c25182f292fb0aa438d475980221d624bdc44f02f203ba4bcc061004925de030803e92eb072c08c48bd811622f226cc46b09b1026e04d802492e70bbc1a188be92e3047447b496f818a01fa021c16502d6010a0fcc18503f201fa1d2c2ed074925b60da807e92d7033403f48bb91760a7a4b4c275019a01124b3c3470901248e0e5846b012205ca458c20d045d1b560e588b08d830ffc1ee46bf819a020a225c6bf0d8205e436a43fb81de248c2254125824e049411743af87f60eba35fc17b03021afa19ac8b3114611d4077823b066a0e2a4b2c30106120982365c099005509761a6825c8d871b2c00786c28e83003c3a043a5874a096a4b1c2eb069222fa4b0c46905ca11f4463826092bf073c17788bc92bb0044362495b839e0bbc46046c7801e1b1a499c09d00f90936072824c91af07b449941138816235a088c113045a044249fc2e3127d25660d7809a91ab06ec46a4957843e037a4aac1bd0135254e113822d032d25460ac813e8aa708b4115818288ab154c2a8832e8213) (ReplayFast.packedGroup 6 0x60c381ed01ca0c0c0f28079011a0e4c0db800104060c5c0c1822305960f4c1e7855d0c4e081c051840301820e9c1d484390c2617042228323011e0352165c1e500f202341c981b70002080c18b81830446061c0f680a901ca0c0c0c685cf0aa20f3418e80a50bb60304201843907360e9c1d484830b9a16d414e808f05ae0b2a18bc08d07020c5a195c79b05d61e72101c08d0702080c18bc06b034d080e05480e50606063405b81e500f202341c981b70306088c06e4001830e07b405480e50606063405b81e500f202341c981b70702007c4a284e508820304061806b00de060c11180010b9e145c051809f0aba03644bb81df830a1aba000c0a712aa00020c3c0e5060602a40f2801f0b0a061c00f81e50b0a02a429281ef01ca0c0c2bf8079011a0e4c0db83810796253c1ee894503e2084c272818303ae1104035863f0169061e0c3857b031b07c419a41878afe14940df80a707a602dc3a08792830b061435c81cb0d2906160e881cd0d1d053e2338101031a0fea054c1e5003e11c2046c1e5003e11c403c826f011a02a403c818700fe06d40c281f103be08ac11181e5003e039447783030c4a02dc2bf86070b9e09d4205806b00d213fc01881eb0882139418b814f014603742ae414f8d220aa4349406981c601ac034801d032e03742ba85c10aba053c101819f0146088422080be862f0fa435681cd0d6d039600f81e506b5023605481e5003e02342a140a980f2061c03f81b5030a07c411181e5003e0b94152831507c202dc4b4899904e20f8c20d80e50a4a14f429780a9062d039603c82e5054a06d40c281f103ca0f844cc83e3003e061c4b4822300d60b4c179857b01ca0c5e0fd82a90f3a048434942f3814e0954154828685a7183c2e588e707a62392158c01308e90a1e26c879c84ab029c3e1879f039a1ea2072c0a5014e03920fdc7bb0f7e0bac3e141e580f207ec18983f5030e25b40c241558a4614b40798526829b14f411b8534815302a406e851e8047008c086405d8afa00d42f7401f80ba0fd400f405d83ee01e40c388d1045a06d44b58128803f07dc03c8393036e060c00f82e500ba0d1c044405d83ee017413a812880bb01e40a681f7072606dc0c1806b003e0d4c02e827502c2058c07182e5054a0e0413881a70c1e18a42828577081e0a640f2861702aa179c014834100320ccc32a415584a20cfc167405d86a60c4400f82e5070207dc13a827104da234c2348129044e051c0ac805c803f055400f83110606150a00fc1f700f20e4c0db818300d60e040a6824101120334020807f0a7a14d41aa801f04aa14c20aac1f700f20e4c0db818300d60e040a680b900fe0554312860f060622542fc808900820d5400f85e704ab0b6c11b88e905661274244401f803e0cdc12a4155834e05360fb802f11a611a40948227028e08b42a9815902ca0614035838107ea0d54188830304e209b402e814d0c3a189427f859503de044c14c83ed0142138c0eb84bd129e0dc41ae835f080a189a0a6c1f7005e234c2348129044e051c0ac8165045a06141c083f506aa0c44181827104da017407180790aa623bc1c9806b029a044c2bb860f0a0a16643148299081e254c2e180f302aa02dc0ec83dd03ca0a6c30b41e5862e0a7416b82b10655055647781d7129e0f620a6c0a1014e02940eb80e581ba115202ec5430a96148c27785270a8a199c14c83e709c6106425e837102aa05341ae83610a620cc429c8255050e0054023805c80f30c241858079005e19340fb808986aa059409440798602196c186830b0612259403c835b06aa0e0415e838f129a07dc0b28225033a06cc0da81ab0252010404485430a9614242a4852d0cce0f9c2708417127e0e6c1cf82d30a7d02261c080e3010a07942fc86250c5a1034171808903ae076405080b5079603941ee40898b8615dc31280e309be02dc2eb808907c60f640f18203018203fc46641e5870207bc1f684e109ca105c22080c10142075c26f80890b82188449f839b073a100c31340898142029c1ec85b501ee159a042c5170a3a07bc1f684e50882030405080a703ae000203cc18700f201ac180865b0cae0c34185830912ca0d6c1aa81f711a223e40b28225033a06dc0d581290082022404980850a2e1474236844109ca129c1e583d303b20002049c6210c5a11b422084e5094e0f2c1e981d90ba90216071840d05c602142fc86250aee024c1e583dd07c2075c05080b501cb0bcc1dd8600812718940ec80b70bae0f8c1ec81e30206131a042c1ef08da131c21e8441085e139404984a70796076405b80dd01ca1704042855c81cb0f2c1e983e307b2040c2b340898a86152c29a85090a461524296840b01ca0b8c333808909c20fac0f2852f03ae076405080b507ba0bcc29c83bb809a0d8c14342f386320a2c179408985c6105c21780970126005400d80890a6214fc12a82d306620e6c1dd466787960f4c0ec852e8cbb0d9c0a0465b91f611640c3465785720aec0c3465185da0bac47280be8c9f0f2c0ec464d86161906184835a8c7f239c05f857b01420844487463782ae017231ac6330cce19ac0be86568c6718cc33c81810cb518ce0bd81790cb9143e1fa83988a1b0bac44c44d98f8207343d344b7823a12ca08dc2770256046a03ac01b00e912961a68116847b01fc0ba82a70479))) (q (ReplayFast.packedGroup 6 0x1a60008083002e00041cc800f0dbd00c62bb852301ce069c05081cb005e04842b3856303e6075c1138128802f000400b85650aee148c018857300e60e2407240318002005c2b2857703d2148c4b28309060215ac2ba803107da1394220806902f2202440182b9056a1ffc402826705da0302034c001002e15942bb81e900620fb42728441060215d429180e701aa239c054870480630c041848181011a05ec0348789006201e205dc1f3016d005e0008017017606042d8852b031a0c040c385ab0142029c0b7859e831b01ac000818b8b4e0e0c03785af12aa142a0c3c0010b620c2418085ab06b6061c1808309000214ac0f9816f016a0e2c091c0010b4616c40f783cb03a6235c253857909ca0224220802f018102ee00b80010176048c153896506120c040c580e902f220243c48803072a0ae405b80b506b60d541a687ff037e07cc1088165023208bc22d83c308fa201c11d824b1001062e00085b10a5616ac0f783ed09ca1104060802f024215e404481f3030f0f842cf80b707a61e4a091c06b00020e643c8880902f2169c09188ef04e20f5a091c0010732090418a82f707ad02ee00b806b000202840918179039614ac2cf80bb031205bc1cc85a70d4a09d4139831505ea0f5a0b7c18906120c041ee821302dd05560f9835a824701ac000880907320e5415a89650602201440182ed0a8616ac03689550a2d005e0008017011a039406a8809057a1c12072c39901061c3a06ac1cb011a0a9c4b2830906b60474054870f0e160ad41a6870d12ea0bb446240a98602259404682bd05760adc409882b104e0bb42a18625132e069a046c001011a0d6c08e80430e0a020c382800112ca0c0440182bb056e0d343ff88050986249417682670926150c31285ab1136079c061818b125d010e08e8001039605ec021859f005e007a00bc001002e01a403c808d011207cc054830107c202dc3c98789039a05ec2cf40a9870200040418241062a1b94382870705ee05ec1df85a6811b0e04000830911de09c404183d70e0a05ec2d34079800201e409085790b0a0e24320857c80f30004340835b0612020a034c02f000209d40228355023a049c0b280430f121c1448e807d060202d405b8211045e0264336874e808700040bd85b10a5607bc061844109ca129c0e6834b0486046200bc06904ea011408e8127002e010c1aa40178002005c38786e507322594180870b016e0d342094017800201f404182bd05760a9c4b2830110261e4441380b5016e0d3410881bf023208bc22d809908fa19cc00b823a80d3000403c870f0dca0e64184830100d101e60008083057a0c24180879100d30d6c018c0b7003f07cc044400182ea01e400f81e5011a0e041c981b7015203941818001129e0f740df81f10426060c0eb822f00d60284018806901aa0d5c13a826d06f20df40b480e702461a8c34f88a902e1048e08286b50d7a0d3425c868c81cf15dc089852281ab079400f8357006203940468001129e07c40f28079072606dc18183dd042608bc0df80a9003e05d40b5803f0d4e09b41bc81710d52114c35540698062039403482750d2d01a6034803101ca09d434c406980620394181808d0002253c0f881e507ba084c03c8393036e08bc0df801f02ea05c4235806904ea259c34d40698d820f1c1bd8356806301e405481e5011a0e4c0db80e50002253c0f8818306060f74109822f03ae06fc0c3801f02ea01a409080310f8a09b43e48171069a22ba018c0a100d600c2034c06b07260864050803187ba0e041ab837902d6057c0b489930752055401881130a0900060c380e5060602a40f28079011a0e4c0db818d016e000401780d5081607b40738209024607141e98543006213fc0ef81cf03a202ec05187110aba01fc49d821f009a012c202806906f20db20efc0e5060601e406a8123038a0f4c30380a90a8600040c680b7030e23bc0468381050e09c408982ab0f2e04843bf41c5824602a40728303030e063400080d501ce082405b88ef0b9e14bc0e2826d07c6048419541c58b9e029422a814f843e0372091c0a901ca0c0c0c3818d000203540738209016e23bc0ef81230b9e14bc01880a509ea115449d8207009a048413183e28247061c06a81ed011a0e041f484e701520394181818d016e00040ef840b02ea080c10c8643107a1f540e28123029d082605b854f0c4e176c05383d303bd039e06a80a901ca0c0c0c680e7079e0f342e740e7830e03540f6840b000202a40728303031a02dc47781e500f202341c981b70702007c1f484db09ce13a40ef80e70b9e14bc01880a509ea1154103812104da0f8a103c85905da0ebc131885481cf0e4c10482030432190c41e87d510b2048c07384670a8604041ab80310aea13fc19c89a081cf082418d80a701ce14f40c9829d0745080e09081cb0fbd035600080a901ca0c0c0c680b7030e07942a585d70c4a029c06a862f07aa077e3d081210f0d03560f280790c1e039418186250152063405b88ef0bae152c0538287053a185c046829b0725000605480e50606063405b88ef03ca01e404683930002152c30785d70c4a029c14380d5053a0f5430b829b0c5d000605480e50606063403c81df0002172c30380a707a603520efc0a901ca0c0c0c680b70a5e150c1e9827503bd035605480e50606063405b82750d29) (q (ReplayFast.packedGroup 6 0x6e4184810d0bba007402084f7006613040bc86b68043005c000852b004202fc2a5807106620ce419d85490a620b7c0524071802e008405f80710602150c18480010a56152c0f480bd02d2043c0888225033a06b40dd81b9002a0d6c333852d0a920e5403e850901120fac1c282e300820184270813f0896105c2178527125a02540988195101101c62a58169000214ac1cc853d11aa12bc2a484e1034a0b7421780a50662043c08881b9002a14240388096817f005c01080bd060a0c3c1a880450a4a0fcc0908335016e061429740bd82d200042958229021e0cc419c833b0a9214c416f80a507f2152a052c1a508f20e142314021800214ac00b80210a960d541ab830911de0c0c136827502c20e6429e854302520e240f983e1016e14bc0fd83d3039621b2010c01707e60c2c18782410a7a000404183050a860984152852b07f20fd41ac833507ae058405b8129083601040a685310042001431a40178002005c182830b061e0a9413080830482007c295853d0a4614d42a183f301d2068429281ff066a02dc29783d903c203fc08280a506a2151420780bd097a0a541fa8460817b0a441ba40a5838602f200fc01f060a0fcc05281f506690296000830b01060fcc18280b706160c3c120830504c20a941fa803100f2076c03485cb0b9e07ec37582a90dd901e6395817b0e7501a60ed85cf05e20bbc398403182f20604039886310da1ea41788606803f0c2c187824100020c1413082a50b4e16ac00f80b70b3e0fcc20d83f505e5007e18281f507e60cd200bc001002e01a418483010062007c2d8852b0aca07bc07180ff0202041403c80a50153055419a40a5800216c420583cb07ba0fac10984e309ce12f4233812f0b0e05041ae836506de16b203cc0010a56089c11583350097075c0508122803f00c403483010612259400b801f01fe0404082835b03e6022419a802f00820f2c1ee8163042608bc0eb8355014202d4025817902f605dc03c80c1034e10e421e85f90c4a117420b80a506fe268c1cd83c1076e18b2052c35d06ca0d8c2cc80a50c0101e61aa854b0a6a150c1f584db09c2117420b807906fe0d741b283630a4e14e4052c13102dd01e61bb89a307360f041db854880970d54025854b0a6a150c20581e907d6137403c83770282149c099812f0c8a11ba03cc37f10c20d8c12b853880970d5407181e70182110424f84e5094e17e4312804b06ee0d8c43082570c01012e0a08599026604bc323846e803f15dc29181e9003e0d6c0f9833507960f741f5821309ca075c22080a10181007e0178121003e158a018c0690602005c00083e1016e012c2b285770a46159c2ba80a707a61eac0bc817b0061012e184835b020203fc18080010152012c2d8852b0b3e07bc05f81c30319012e0548309060203fc0808079020a02dc1f08965031e175c29785cf0b8e07a40d8817b00961ba43d287ab056e0bac3d3404b8a5e029422a80d9009603d42c4404b8b8e14bc06a804b008213d4019835506ee1ad20d8c0e308160fb40d3811309ce00bc01980a508ce13d422a812f11da012c2c4418f860202dc1f081e1031a05ec0e581cd0f860af4378418d816e0f8405e818d081602fc2a183d307d6192c48940bf8816038c23784dd093e129c0e880be831b152c31280e3014e239c31c88cc81530c2418080ff020201e405b83e112ca000405485b10a96175c31281790302029c3d287ab04aa0bac15a87a68153040407f8301016e0c24000840b0152038c0f7818d0b3e16ac05383d3094e1eac27381c308cd06362058105020203fc0bc818107da136c27184e708ba12f4233812f017a173c2e3858901aa25440ac835d008e0dbc2e9865d0b9205be18c828b04ae09fa05ec1c703921eaa054c301016e2594000852b0a5e150c0bc818107a621943d5886d05da0ad4434407987c200041008223011200bc03c80a9081602f4295852f0a8607a40bc818107a6192c48983ec817b102c00080e303de11bc26e849f07da129c060818103a2167a054c0b7000216c42a585d70c4a079c0bc80e3014e18e446680c080f302dc1f0800100f216c42a585d70c4a079c05380bd0c7a073431c4079816e000420584a90a5614bc2a181e907a60fac27384670c96072c31d4069802e0004041806900f202a4307853d0ae6169c07f8101020a03a40bd87250afa05bc169860706060d541bb818b899a1c9a0c3c201095105be07181ef081607cc07280a1017e11042728221094e080432740e58976075c2de820f01e61642054c07900d2000404180a904de1c7c1548723054a0bdc17a81890e56076c2eb83890b3d02a603c806900020e6400b817b0b6214ac2b281ef070616bc07b859d075606c41d485a9073616cc16b832102f6003c26b801302420b340618443094101e60348001010606042d8818b0a5501a600b800100d201e42b2852300e615ca03cc001010603fc080810500f202a42d880730c1d02a60718001081607bc1f684e309ce12f42338201025e03940548179031e169c2ce806f12b2142a054c39910d602a40a080d5127103962c380730b2103560ac814081530d741bb836f0b5a01cc3054079820a040c08080ff0002020c1cc852b0a9614f407481e902f218cc20584af0a4a192443584e7047e119c42e8201025e0aac293886702b20504477837706a9) (ReplayFast.packedGroup 6 0x1eaa00fc2f103a2173a00bc001002e086400e801f12ca0c24185830d0602012c03582bd05760adc03e805f02f620d4418883706aa0d6c0b2806905da0bac3ca883d016e02d444980430372026402080670cea0134081856f04ae15aa034c35b06aa05940bf817b0432150c31285f3070a099c31086a711aa06f40938575045e03fc0c3405f80d6214c423885700be216c17585f304ce01b202fc35b06aa0594035821907c20f740f98043042601a411781d70132028433b810301cd012e00f8301061a0c2c1848965054e005c00e821900020d541ad8165009605e40bd871b0e2a0e5415c82b50e261c5c02f8089005e01b417682eb0dce1c7405b889303760f0c07381050e3101b62a181a70c49017e0f9812709be02dc341871d0dce099c1a483a48097007c1858309002e00741ad830112ca0a9c3888835030220ec15a883712c620f41f081f3003e0c04185801712ca20d400e818110760ad441b82a70002258c41e83e107ba084c1ca830906b60d540b2830d043208bc0dd81bd0786021441c81050a45007e00b801d003e00c438d883b03021c42018c0010a1d007e0008030803b000400f801d0063020c06680cf06220c4c011c08906b50076000801f0046143c00e40238002007c2d38023054a0a0417a82f70312167c01882af0dce1c740e78710806320c442481cf0f2d008e000801f0b4e09bc0e08843055a1c4a00fc00106120c2c18683010a56007c010c04b06b5007e2d5852b0b62167c1f080b7014e0f4c3d0401d803a215c4778021054a0c3400f40219076000417a82f70312216c3cf81cf0b3d007e000852b06160c041ad85ab0096167c1f080b704a90076000801d12ca0c24185830d0602214c1ad852b0b560bac02583e110b5007600085a704de25f442340178002005c05c830d06220c1c189839904820a94130835506b6059408e81fd005e033401c80cb003a169c2d5801f0042008c155873305da1bba011c87705da1ec2010c867111e1efc1a6819a803f005c188800101720c34183831307320d6c08e835502ca07f401780cd0072032c00e85a309e60a4c12082a50b4e0f5c2d883830b5e23542b280ff0206041402f8421090e23a413585a105520abc19b8734803b09841528241003a06040bd87230e3e1c8437482ed0552181a00ec261054a007c010801d10ce05e439b401d85da0072010c6ef02f21ea200fc73302f2218a00ec6250c0e17cc27f81e907da0a4c271848b04d209ac1a682ab0e521bbc4ba81cb08b610dc05540178046008400f801700020074184830106aa0d6c0b4804b00620e540dd8339021d012e0f9833507ba084c02540318002008c010801f003a0c2400b835b023a0c042d589650b6203f42cf83e1016e029c1e982550f7a1eac1a6844701d50076010801f0002008c2d88017073209bc2d3801d02c201bc094806d044608a4087803106aa168c46a833b06ee16bc2d08141070608dc2c38813026621f2018c00111de0c0c136803080df00042d383990b6200bc13a835500d22354037401d8002008c2d38021003e0e642d8801706ae15e400e88d5024201be28585af00de0e0c0d3406d82c2010a00ec0010046005c04189150b4206e404f801d09e60a5c00a85a70042007c1cc85b103de0d5c2bc88d50242047c2d7805f070626dc210404383e604a2018c5ab0b3e0f8405b82f30835008e010801f002e0004011835506ae0c24181827504da0584094839903e6010c1f080b7006101a60dc80450082058400e810c808700041aa8357061223bc181827504da0584094808303e60f8405b807903b601a42eb85cb0b9e0e240fd40238042007c00b800102d201c402181b90046043408785e7003a0cc419c85050c5a0e5414b82df00da05e40c080730c1e0c242fc804100661ada036c1a50a0a079c03683bd0996127c26081eb0bf20d4c2c2406d881a14140f3817b070e183c4b28309060217e4020862500661a1435884ab056e0b9c35940438042007c038801702d2079c000807d0a3a068c0368093021a043c00a8331067218b4171842d012e131c1bb8431024213442c283bd06a6010c0c5808c81270084038801f0a3a01b40d1800100fa005c11481ad0376170c316839505c6024c394870f0322064c47088db0771024e171806d0346079c0bd83870e0a183c184835b023a0224266802f0e4e131c1bb8015022101c600b81690042007c00080710662043c1128229037606e41ca807d010a02941c283890c1a0c24180835b012a024a052c1a702261ca401781210142072c09481d70af502160c0806d00e61454184830106b6021404ac02f011101c600b81690042007c0008071021e06ec0dc839500fa02540bc818110d5025639c817b0e4901c6205801702d200840f3801f00020ce419d839500e2179404a80a509c2138c272842f0916110405485f7061218341a980730b06048406140a98882079c071828f095a02a413480c111d20ba430683010c4102a601780330a06059c00a801d0a36068c46540a5895e129c30683cb06120c040528620812b00840f3801f002e03f419482db05c2183428d8301061206e431085f7021a005400e8503012a129c1e580a587a602a42ea40958066138c27284190916110402f8269018205441a680a7089101c60f38479070a029427282df05c60b7422085110bc2)))) (q (q (ReplayFast.packedGroup 6 0x8e00d82d90046148407080908047069c2ec85c50ac2078c051802280f30fbc1aa89b1004201544c7807907de0d540fb827508d207dc094822702b224a41da8940804308c44c7805503ee0fbc1c981b707020f2c05080ab06aa02a405f80c1017202f419889b106820494117825308d2051c00a8311080e0d74494894d128201ac023802107ce044c2718547097a0dba010c62b0042141a060c1f7017a0ff205fc21d121502e61f78393131e06dc02a81f701560d54054823104a202f4092831108d202e205ec2270426087c094803d016502e64a6807f005200c2055c3ef02ca224c17d83e0812315342a085330a76102c1f3831f051a246a02ac05507de02ac1ef8935012102ae02a809d07de0d5c1c9898f036e250c0a789570156224c0af89068157253c259406586060a6c0484055931e0fbc1c981b709660d5c04e80650606024426f894303e2084c02a805102ba08ba032c4b307de0d5c03289b106ee01e6181899280cb0fbc1c9898f036e01e41f784b306ae0274118825100ca02aa03cc3ef00f20d5a032c02904ea0192055c4b307de0e4c018830307de0e4c4c781b709be07c40c1847100fd02a61818090814f1b2436686c501161b3a052c2b309aa0f9a04fc0130ee10276000832e812f003c3b84093846a1d5c11887510ea6024c1228233133e1d52049c2350eae1d4c11987550126124439e409384661d544cf82310ea21d4c1198755112e0cb421d848108ae11f4459846b01261a1c04ac26704720962049c2350eae08c43a882ab0db20a9c1198755123a05d43a7874302e203c40df811d097e248417288fd0e99023603083b48113031401f40858db61b8416186dc810708cc0268284803714cc0d385e88033006400d84ec81031024019407982d2043a019c28f006501ce0de83c680e3031403e406f86921432036c20d042e02ca034c1f10869017e0fc808080bb02d449b80b680970ffc1b54043801e1b6a010c373084e008201ac16906760dfa019c2db046e126a018c1bd0139008e191808f128d008614c8636803f1d4c3ad82c30ead007600787770eb5005e22680f080030004184830b002e008c1ad401780020c2c180801707c200840188033003a007c17887cf1322173a00ec0010602116415b8965003a005c3ed86fd02fa1fb2019c0010602008422c82b706160f8400e80170fbe1c0c0be87f480630004180802108b20adc18680b7003a005c3be878502fa1b8a011c00112ca0c341858309060200740f9833506aa02241e583dd005e010410981d7014202d401183bb006214e42a5853504ae0c640f484a28063008c000830b061200740f380c1087e110424584e5094e17e43008257051609a2011c001061a0c2c180801d0c4a150c0f48930804300044b2830d06160c0400b80b707c2017c2e7806f00d21f3c0e7877a8003005c0008021061e0c14189824104c20a94041803100da181c011857d03fe0fcc021402380420c3c00b824100020c4c0418305054a00c403685ef0a7a047401a8045011900860008399002e00843a587cc8043012c0118021006609d418a40218002008c041801700960e64019827300da007401082e500ba172c038806f05f201cc3ee87db0fae0d34464407382fa072c3714071803a005c02580010046020c1cc803304e601b430781e90a7a00bc05080c10882139402e85cb05ca008425383d1039a1f7449386f680bb012c019802306060114000808300ba005c1cc827300da007430783850c1a14f407181e9081600bc01081f306aa23542b981a101ca028417d80c103b21104100820f044204b42c8405d803a005c37987c48097008400e8017054a0bdc17a818900de175c1c485ca806700040118083010a0e6400e801700960c0c44a806d0c1e14f42f7805d081607a41c280e3006602241aa860d09f6088c11481f311aa24ac1e485cb0ae600541988377034203542c8820502920422025c0010046020c1cc801d002e0c5402580710c1e14f40f4826d00e61bfc32886fc80e7007400b817d0f8a004c3ec4071802e01ca025c6250712181a011c0010732007400b83110482012c3eb87e502fa008c37c404b860e0a94188824100020e6400b8079009601b42f7860704ce01c4046c0850d3901c6183831104c2005c06880cb00e1021600e80170cfe05f434c404b8622008e02580cf004501e6183831104c200041cc801d002e1f6c3f6817d06aa0d6c37e8165009607f2010c0010732007400b87cf0fa205f437a804b0106033c1888022803b01e4010801c80f3005c000830f060a0c2c189824104c216ac15285a7010601b41f883f700870f8c19a80b68043005c00080210732169c0218311060e090413085ab054a01b406380cf00e326741f14043800200842d38399002e020c021807100f2225417a806c80f3008400080830b4e0e6400b807880e3000404185a70732005c0c4807100f30a9418a807384e201b2038c017112a0bdc03640438002008404185a70732005c2cf8043112a01b417a82f700df1234034406d8e021f8c3f882af0dfd01a63ef89910f0d010e000859f0a5616c400b85ab016e0f8405383d30f0d008600b800106020c34010859f008602dc1f081cb039a1e1a010c001061a14ac18483010041017e05b83e107c5012e00086be8087167c29585b10b5602dc1f080a707a6) (q (ReplayFast.packedGroup 6 0x42c11a82d501721d9c3a38193003616fc45589170ef222dc0df81cf02ea05e424a80ad01da021205cc2c3017e16fc00d87448117022c00e810b019e035411a808b00e6066416a82310466003c06480bf0ece1de43a3876d0ede064c4dc80c10b7e021405c8916817f08cc16185bf03261da405f876a819308d404f408b846a08cc04580c901ca002c03088a1009e035c0cb806501760ffc14140bb80c202ea072c0c90116006c0678061009e035c05dc0e50176018407281d9016f032c05b40e581960392064c08b019e023611a8061011a013c08a814f00c9028e11980f300c20322045c129022603cc056808b01ee072c05140f3828604b409f895100c6056c079412d846a08542008064825308cc03080d50193032409480d705060142094c06102820494044809a819304ec09e80a5045e02ee06480bb12ed035611a8231015a03dc04581cb0146006c00980d50fcd028e119823505fe062415885d0811708cc0568235046201cc0458765031208cc11a82ff05da174408d80a2824706bc0d68978823f06d40d989788237042c4c14115842a085c02741138036002a045c763106a2104045885082230afc086c2d507ae007c302410b821601cc085800f002626a2085c219069a0006000810281f703ec4104109811e205a04bc09701ed04164ae86d0814f240c0538009801a002204dc22d02b6026a081c981102901d6240842b02f20aac36a807508f50256196847d0129040640e801910410026004875281f700443ae40c18902113c258847b04ca092406040f1801e03c434540f584f209ec43840eb818a0a7c25f40e78696073447840e586060102054c1d903e202a204dc0610135038602187ca8187038446740a586060c1c4c64097898a03e448c4077845a0502002c00f000a1992005c6c3001600243a14073801e004c00d874680871d2400dc08f001e027c04880f701ea025c0218105003601cc1a6800f0026001436a86890e5a030c33d407380e6006e009809701ea03dc068834d014a0cb4240817b090a01a407380f7069a1204034811d065a121423e80a502f605d4002801b018601dc33e40c3869a1204034811d019e0184072808901d5006e1a680c30035039e08e834d0d76030e06180e68087004c00780430ee503d6009809701e20342079c089013503ae17680ac81cb0d34452848104ca25c403440e382161b2a063c12104ce11fa021c0130086198a025c00501c5010e04b80fb008603c4009804b019e020413a80c5131902e6153891e8087004c02140a5869a03ba021c09701a20d344d780f30085025e000801301c9012e009804b011e025a034c44f082a23d2025c0910026040407b80ad014a02e4034804b08be21ca025c34d03960bb406388b9111a0ddc1b4811b009501a61a6837700320fbc03483548173072c17680b901d6224443840eb818e224444340b9869a072c44888b9111203bc1f780b8814b040407b80ad01d603d441f82ed109a05ec15488c306ee0e3413280a481eb0bb441f837700320fbc07a40eb81d620fc176884b068a232442640eb87020bb44258345117e0a9c07541018026000443780f7000202b4045876e81ff000407240fb8026034207bc013135d03d6153841081df1204077891681e705e436a80f7122d03c6090834d0902236420a80f5094903be22780f701dd03b648e8905097d03ae00c884c81cf137c47f84b281cb003c3b740e3801e1982034c2a700d1038600988ea819f004c06740d58fc2022c3a3407787de01da068c00f0ec1033e00586c6819b091c15140c3837e030a063c17b05522302061c019054e225c258889b04ca12dc08c40c181da227a05cc175114d02b605c80ac817f0d2416184b4817b099c25840b98026003c39f40ad8f16004439e40ab822a03ea054c229126500060008342814b0f941aa40a3814620cc4bd87988147029405181d110bd02963d181cd0f71028e0e781cb109d0246118809c811f08d404e4081801e1a2a03cc2a9048901de127839880e7003c3af406984ca0e92016c069005a1b3a034c137026204d4408406585a20eca02ac03b06b100ce1a783dc805b1b5c09986d280470bf402e402182d60dfa00fc01f0042207c162882c80430b1c16488168037006c0bc817b0e5d006e3f486fa803302744c7805503ee0fbc1c981b70462008400c82510046006c160802d044e02b2016c1b7045e01a410983b3078d008e1f083df06060f1c1aa83ff02ca0dfa00dc02112fe0fbc4c7839300aa006c0db894c803700641f7898f07260154010823503ee0e040eb84bb0426006c188807f00ca0ecc039401b80d608d4168802280330fbc4c78393036e015411a81f707020f2c4d8807906a6059419c8337045e04a400d8213042201a4107894d00d600641678022803301ac00c85590ac2155c2aa82db046e029200cc0190b1615a42f585b7074203cc047875a80330c8c070806b0032184431880810bf5006616c832301c201ac01781a70066163429b856d0b7201dc01c801901e6023c016865e8067102c147847309ba0f9a011c55b0be2186430285e30c36038419380328037263c02a81f700f205941f78393036e04a4017822f04020cdc1bb8353136208d41c083cb07c20f7c1e28943059e268c4a6830700d6006c011855b0be2186430285ff01c20c94019c40b0065) (ReplayFast.packedGroup 5 0x1202006c10b00f10026004809c8017037c05940098016003c004400b801e0414005800d114204f40308051002a08d4042819700ca028c0a74015801e08d404982d50332007c2df80111002065440f400d802e003400a808d1281005600b80ad001a002c1ae800f046a00bc00a82d50332007c2c9801d008e0184012401d846a007c16a8093020a034c06d855a802f08cc2128017001a002c1ae800f046a00bc00a8941008e013c06b8021003a065c012806507fe02ea012c23505aa007c27e85bf029601641058139083d007608f801d010a009448680b8804300344a0804f01ae02240928099023e01c200bc017004202da012c11f003a021404f4021814a250200bc233084a003400580210196005c05a4021814208cc0178083042202c405784f1007e010429481f303b20a14023802106d6165c1ed805b03de166a010c9430065005e020804f04bd0036119842500160d9c13a804106260d52005c025001e002c1198017001a041200bc0611142014410d809b0281002e007801700c20084005827700a2086c0a0815901120372005c025001e002c00b802100c2011c04c802f002a014427c821b0282065c0a3815b005216ec02c85710662067c0838422804b08cc141402184660a0c450401784660414144800d8286009c2c7800d028a206a005c00f04660054010802500c601840828017005603f408783310016009e013881504f6206a013c27d04f22092005c00b004e08cc144810500d6177c289802d04ca0a3c11b85fd006a16940d1800d049900d6035802f00f601144688381072200d2016c5ed007608f403e4027828608cc14481050462203401680f50b1d005e0128061001e041400582310492005c013803b061201fa01ac53b034e180a00bc11d007201f403f8175054e005a013c02500c2003c49082350462029a012c021004e009401a803d00aa0c340204055804a009c0108035061200f6012802700d6003c11a8231046600bc00a896f00fe017c128833d072601dc01e83ef05fe0f6430f86230a3218242c0850102a60a6402a4077846a08cc01789a505fe0f642fa861f0c46146430485010522055c02ac1a905ba237a010c07700420894030811f009e01c406e4021811600ac01380e30366008403e846500a9022e124800f020a002c11880bf044a08a40eb80ad001e25ac112823504660c0418583e107b2022a05fc07112de05d41538969023a005e00b8910817308d41188110813f08d411883970219022e082809301b2157a03bc22500ed00a6118806304a200a2007c08b001e033c042c235003a048c1d6401d837606f44bc400f801e007411a8199013e))) (q (q (ReplayFast.packedGroup 4 0x1a8200fc091101605ec15480c70d42002c3848009008a19c200ac0530209002e062800b1242002402a400b8016088c00a84bf03aa03aa00ac301001203140ee400b818a005400581f303b2008c0628015011e047400581bf03e60764089802104ca040c00f82e500b9008600a80c50012019a00fc02508ee115c3fb894b0ff900560628015016a00240b982fb015100560478047001200ac0fb8175023a031402a82d100a2010400a82a706020134117899901d602740db83b1003e006c047802d004e003c172889b08d612fc0df817100421f3a016c02d01c100ae004811d018a049c02a80c5008201c40048031123a023c02382a706020b4425f80b5133203ac0df804d013a0ec400f801b004e226c0218021005613ac3e9401f8206007c30a85f104ae17fa02ac30903b9014600481dc802b03140208163124100360068014809f1d4c0bc8015009e06fc0e688210202137c15382e50542123c24c8429010d013e0bc88b50d42000e00180090ce1011e062806d032e06bc0d58070808b042c03a403f8216025201ec10b017900ee08580688073042c0774035821626ea019c10b113900be0858244805b042c45f402b82161322014c10b116d009e0858896804b042c12d40218216046200ec10b022d005e08588aa802b1d6440e400f8216) (ReplayFast.packedGroup 3 0xc002801301f6046c00c401385d6039c22d8485092e033412e4005807e02443ff40038006008c00287c70ff60484048880b0026099c2198027083a226c00a40138002001647580ff01a203c4001c0030026007c001801b012e0024002401f803e000a011c0810d41007e004804a803b00ec0074019801a02b2009c0090cd1002e329800b0cb1000e0018752801b0034039801d1001003600984d30026007400f800d00320a9c017808f12020072006c01d001a00860478900803f007404884ce803b007c3e3401584ee00dc00e8057009204ac00a401f821200043fd809110160f2c00f8101009e0a9c384800b007a)) (q (ReplayFast.packedGroup 2 0x30c0008005000600e407c816d0065001e00080c3003a000a002c0f70003000406140039366000a000c005000e003407d80010052125403782a3048e000a002c08f0009001e0478007000b00143fe4007800202b408d8002800b00040018021000600140038011023602b434380910012002c01a866e800b) (ReplayFast.packedGroup 0 0x18600140008003001e11440038039001203a405580168013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14550 : (runProg 6 (evenMask 217) (s14550,get4 s14550 0) p14550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h66 h69 h73 h75 h82 h83 h85 h89 h99 h110 h111 h114 h115 h117 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s14550 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R Z7579 u83 83) u89 89) u99 99),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,Z1572,Z3255,Z4642⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z7773 u99 99),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z2019,Z3660,(R Z6904 u83 83)⟩,⟨Z991,(R u112 (R u110 Z2375 110) 112),Z4032,(R Z7212 u82 82)⟩,⟨Z1327,Z2946,Z4352,(R Z7403 u82 82)⟩⟩,⟨⟨⟨Z186,(R (R Z7604 u83 83) u99 99),Z186,Z186⟩,(R u32 Z1642 32),Z3393,Z4698⟩,⟨Z618,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3724,(R (R Z6962 u83 83) u99 99)⟩,⟨Z1101,(R u48 Z2407 48),Z4124,(R Z7240 u89 89)⟩,⟨(R u32 Z1424 32),Z3018,Z4430,(R Z7433 u85 85)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z7644 u85 85),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R Z1763 u66 66) u114 114),Z3456,(R (R Z6415 u83 83) u99 99)⟩,⟨(R Z695 u46 46),Z2189,Z3831,Z7050⟩,⟨(R (R Z1196 u83 83) u85 85),(R (R Z2677 u114 114) u115 115),Z4168,(R Z7306 u75 75)⟩,⟨Z1472,Z3087,Z4494,Z7473⟩⟩,⟨⟨⟨Z380,(R Z7706 u89 89),Z380,Z380⟩,(R (R Z1922 u69 69) u117 117),Z3553,(R (R Z6767 u75 75) u85 85)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2260 48),Z3876,(R Z7186 u75 75)⟩,⟨(R u96 Z1238 96),Z2797,Z4248,(R (R (R Z7334 u75 75) u85 85) u99 99)⟩,⟨(R u32 Z1520 32),(R (R Z3156 u117 117) u121 121),Z4562,(R (R Z7522 u82 82) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R Z7585 u83 83) u89 89),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,(R u32 Z1576 32),(R u48 (R u32 Z3274 32) 48),Z4656⟩,⟨⟨Z522,(R Z7792 u99 99),Z522,Z522⟩,(R (R Z2029 u99 99) u111 111),Z3674,(R Z6922 u75 75)⟩,⟨Z1015,(R u112 (R u110 Z2385 110) 112),Z4050,(R (R Z7218 u83 83) u99 99)⟩,⟨(R (R Z1358 u82 82) u89 89),Z2965,Z4378,(R (R Z7412 u83 83) u89 89)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z7611 u83 83),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1648 96),Z3412,Z4714⟩,⟨Z634,Z2144,Z3759,(R Z6974 u85 85)⟩,⟨(R (R Z1142 u82 82) u85 85),(R u48 Z2465 48),Z4136,(R Z7245 u89 89)⟩,⟨(R u32 Z1432 32),Z3032,Z4446,(R Z7441 u89 89)⟩⟩,⟨⟨⟨Z310,(R Z7651 u85 85),Z310,Z310⟩,Z1818,Z3491,(R Z6521 u89 89)⟩,⟨Z705,Z2209,Z3854,(R Z7069 u83 83)⟩,⟨(R u32 Z1206 32),(R u49 Z2698 49),Z4178,(R (R Z7313 u75 75) u82 82)⟩,⟨Z1481,(R (R Z3104 u108 108) u128 128),Z4522,(R (R Z7493 u82 82) u83 83)⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),(R Z7717 u89 89),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R (R Z1948 u46 46) u54 54),Z3560,(R (R Z6797 u82 82) u99 99)⟩,⟨Z894,Z2310,Z3880,(R Z7191 u89 89)⟩,⟨(R u96 Z1245 96),(R (R Z2834 u115 115) u117 117),Z4276,(R (R Z7345 u75 75) u89 89)⟩,⟨(R u32 Z1532 32),(R Z3181 u46 46),Z4584,(R (R Z7536 u82 82) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z7593 u83 83),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,(R u96 Z1601 96),Z3318,Z4668⟩,⟨(R u3 Z532 3),(R u48 Z2044 48),Z3699,Z6936⟩,⟨(R (R Z1038 u82 82) u83 83),(R u112 (R u110 Z2389 110) 112),Z4082,(R (R Z7227 u85 85) u89 89)⟩,⟨Z1374,Z2991,Z4394,(R Z7420 u83 83)⟩⟩,⟨⟨⟨Z261,(R (R Z7633 u85 85) u89 89),Z261,Z261⟩,(R u113 (R u65 Z1695 65) 113),Z3437,Z4732⟩,⟨Z660,(R Z2159 u46 46),Z3765,(R Z6984 u89 89)⟩,⟨Z1160,Z2628,Z4150,Z7265⟩,⟨(R u96 Z1446 96),(R (R Z3049 u115 115) u121 121),Z4462,Z7450⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z7660 u85 85),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R (R (R Z1865 u99 99) u104 104) u108 108),Z3506,Z6641⟩,⟨(R u110 Z717 110),(R (R (R (R Z2237 u75 75) u99 99) u108 108) u111 111),Z3863,(R (R Z7098 u83 83) u99 99)⟩,⟨(R u32 Z1215 32),(R u118 Z2775 118),Z4210,(R (R Z7322 u75 75) u83 83)⟩,⟨Z1486,Z3114,Z4536,(R (R Z7509 u82 82) u85 85)⟩⟩,⟨⟨⟨Z475,(R Z7737 u99 99),Z475,Z475⟩,(R u118 (R u110 Z1967 110) 118),Z3616,(R (R Z6809 u83 83) u99 99)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2315,Z3996,Z7201⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z2864 u54 54),Z4284,(R (R Z7363 u75 75) u99 99)⟩,⟨(R u96 Z1546 96),(R u110 Z3190 110),Z4600,(R Z7549 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z7599 u83 83) u99 99),Z160,Z160⟩,(R u96 Z1605 96),Z3335,Z4688⟩,⟨Z605,(R u48 Z2050 48),Z3706,(R (R Z6948 u82 82) u89 89)⟩,⟨(R (R Z1067 u5 5) u17 17),(R u48 Z2403 48),Z4104,(R Z7232 u85 85)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R Z2997 u114 114) u121 121),Z4414,(R (R Z7425 u85 85) u99 99)⟩⟩,⟨⟨⟨Z287,(R (R Z7637 u85 85) u89 89),Z287,Z287⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3451,(R Z6307 u89 89)⟩,⟨Z671,(R u110 Z2179 110),Z3774,(R Z6991 u89 89)⟩,⟨Z1173,Z2672,Z4158,Z7280⟩,⟨(R u96 Z1456 96),Z3075,Z4480,(R Z7460 u99 99)⟩⟩,⟨⟨⟨Z374,(R Z7672 u85 85),Z374,Z374⟩,(R (R Z1894 u5 5) u33 33),Z3522,(R Z6751 u83 83)⟩,⟨(R (R Z771 u75 75) u80 80),(R u48 Z2247 48),Z3872,(R (R Z7175 u75 75) u83 83)⟩,⟨(R u96 Z1229 96),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4228,(R (R Z7329 u75 75) u83 83)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z3130 u57 57),Z4548,(R (R (R Z7513 u82 82) u89 89) u99 99)⟩⟩,⟨⟨⟨Z501,Z7747,Z501,Z501⟩,Z1990,Z3620,(R Z6836 u89 89)⟩,⟨(R u3 Z953 3),(R u110 Z2329 110),Z4020,(R Z7205 u82 82)⟩,⟨Z1315,(R u118 Z2870 118),Z4318,(R (R Z7369 u75 75) u99 99)⟩,⟨(R u96 Z1557 96),(R u118 (R u110 Z3204 110) 118),Z4614,(R (R Z7568 u83 83) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R (R Z7580 u83 83) u89 89),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,(R u32 Z1573 32),(R (R Z3260 u111 111) u128 128),Z4644⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z7775 u99 99),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R (R Z2024 u99 99) u104 104) u111 111),Z3665,(R Z6905 u85 85)⟩,⟨Z992,(R u112 (R u110 Z2376 110) 112),Z4038,(R Z7214 u82 82)⟩,⟨(R (R Z1354 u82 82) u89 89),Z2958,Z4358,(R Z7404 u82 82)⟩⟩,⟨⟨⟨Z187,(R Z7605 u83 83),Z187,Z187⟩,(R u96 Z1643 96),Z3394,Z4700⟩,⟨Z621,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3733,(R Z6967 u83 83)⟩,⟨Z1107,(R u48 Z2408 48),Z4126,(R Z7241 u89 89)⟩,⟨(R u32 Z1425 32),(R (R Z3023 u51 51) u57 57),Z4434,(R (R Z7435 u89 89) u99 99)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7645 u85 85),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u3 Z1772 3),Z3458,(R Z6489 u85 85)⟩,⟨(R Z697 u46 46),Z2203,Z3842,(R (R Z7054 u75 75) u82 82)⟩,⟨(R (R Z1197 u83 83) u85 85),(R u49 Z2692 49),Z4170,(R (R (R Z7307 u75 75) u82 82) u83 83)⟩,⟨Z1477,Z3093,Z4506,Z7487⟩⟩,⟨⟨⟨Z391,(R Z7709 u89 89),Z391,Z391⟩,(R (R Z1923 u69 69) u117 117),Z3555,(R (R Z6770 u75 75) u99 99)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2261 48),Z3877,(R Z7188 u82 82)⟩,⟨(R u96 Z1241 96),Z2821,Z4254,(R (R Z7335 u75 75) u85 85)⟩,⟨(R u32 Z1522 32),(R (R Z3157 u117 117) u121 121),Z4568,(R Z7524 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R (R Z7588 u83 83) u99 99),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,(R u32 Z1577 32),(R u48 (R u32 Z3280 32) 48),Z4658⟩,⟨⟨(R u3 Z529 3),(R Z7793 u99 99),(R u3 Z529 3),(R u3 Z529 3)⟩,(R u48 Z2032 48),Z3675,(R (R Z6923 u75 75) u99 99)⟩,⟨Z1035,(R u112 (R u110 Z2386 110) 112),Z4070,(R Z7219 u83 83)⟩,⟨Z1360,(R (R Z2970 u50 50) u57 57),Z4384,(R (R Z7414 u83 83) u99 99)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7615 u83 83),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1649 96),Z3420,Z4716⟩,⟨(R (R Z643 u5 5) u9 9),Z2145,Z3760,(R Z6978 u85 85)⟩,⟨Z1148,(R u48 (R Z2471 u46 46) 48),Z4138,(R Z7247 u89 89)⟩,⟨(R u96 Z1440 96),Z3035,Z4450,(R Z7443 u89 89)⟩⟩,⟨⟨⟨Z334,(R (R Z7656 u85 85) u99 99),Z334,Z334⟩,Z1821,Z3493,(R Z6529 u89 89)⟩,⟨(R u110 Z706 110),Z2212,Z3859,(R (R Z7082 u82 82) u83 83)⟩,⟨(R u32 Z1209 32),(R u49 Z2699 49),Z4182,(R (R Z7317 u75 75) u82 82)⟩,⟨Z1483,Z3105,Z4526,(R (R Z7494 u82 82) u83 83)⟩⟩,⟨⟨⟨Z459,(R Z7720 u89 89),Z459,Z459⟩,(R (R Z1950 u46 46) u54 54),Z3561,(R Z6803 u82 82)⟩,⟨(R (R Z905 u17 17) u50 50),Z2312,Z3881,Z7192⟩,⟨(R u96 Z1247 96),(R (R Z2835 u115 115) u117 117),Z4278,(R (R Z7352 u75 75) u89 89)⟩,⟨(R u32 Z1533 32),(R (R Z3182 u46 46) u54 54),Z4588,(R Z7539 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z7594 u83 83),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,(R u96 Z1602 96),Z3322,Z4674⟩,⟨Z588,(R u48 Z2045 48),Z3701,Z6939⟩,⟨(R (R Z1039 u82 82) u83 83),(R u112 (R u110 Z2390 110) 112),Z4092,(R Z7228 u85 85)⟩,⟨Z1375,(R (R Z2993 u114 114) u121 121),Z4400,(R Z7422 u83 83)⟩⟩,⟨⟨⟨Z262,(R (R (R Z7634 u85 85) u89 89) u99 99),Z262,Z262⟩,(R u113 (R u65 Z1704 65) 113),Z3439,Z6193⟩,⟨(R (R Z665 u69 69) u73 73),(R Z2162 u46 46),Z3769,(R Z6985 u89 89)⟩,⟨Z1161,Z2647,Z4152,Z7269⟩,⟨(R u96 Z1450 96),(R (R Z3051 u115 115) u121 121),Z4466,Z7452⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z7664 u85 85),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R (R (R Z1866 u99 99) u104 104) u108 108),Z3510,(R Z6718 u83 83)⟩,⟨Z735,(R (R (R Z2238 u75 75) u108 108) u111 111),Z3866,(R Z7108 u85 85)⟩,⟨(R u32 Z1216 32),(R u118 Z2776 118),Z4212,(R (R (R Z7323 u75 75) u83 83) u99 99)⟩,⟨Z1502,Z3115,Z4538,(R (R Z7510 u82 82) u85 85)⟩⟩,⟨⟨⟨Z478,(R Z7738 u99 99),Z478,Z478⟩,(R u110 Z1968 110),Z3617,(R Z6815 u83 83)⟩,⟨Z941,(R Z2319 u46 46),Z3998,(R (R Z7202 u82 82) u83 83)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z2865,Z4286,(R (R Z7364 u75 75) u99 99)⟩,⟨(R u96 Z1547 96),(R u118 (R u110 Z3192 110) 118),Z4602,(R Z7551 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z7601 u83 83) u99 99),Z161,Z161⟩,(R u96 Z1606 96),Z3337,Z4692⟩,⟨(R (R (R Z614 u75 75) u80 80) u108 108),Z2083,Z3708,(R Z6955 u82 82)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u48 Z2404 48),Z4110,(R Z7235 u85 85)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z2999,Z4416,(R Z7426 u85 85)⟩⟩,⟨⟨⟨Z288,(R (R Z7640 u85 85) u89 89),Z288,Z288⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3452,Z6345⟩,⟨Z676,(R u110 Z2180 110),Z3823,(R Z7006 u99 99)⟩,⟨Z1184,Z2673,Z4160,Z7291⟩,⟨(R u96 Z1457 96),Z3077,Z4484,Z7465⟩⟩,⟨⟨⟨Z377,(R Z7686 u85 85),Z377,Z377⟩,(R (R Z1896 u5 5) u33 33),Z3524,(R Z6753 u89 89)⟩,⟨(R (R (R Z772 u75 75) u80 80) u111 111),(R u48 Z2253 48),Z3873,(R (R Z7179 u75 75) u99 99)⟩,⟨(R u96 Z1232 96),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4232,(R (R Z7330 u75 75) u83 83)⟩,⟨(R (R Z1517 u85 85) u89 89),Z3135,Z4550,(R (R Z7514 u82 82) u89 89)⟩⟩,⟨⟨⟨Z504,Z7753,Z504,Z504⟩,Z1993,Z3632,(R Z6839 u99 99)⟩,⟨(R (R Z958 u17 17) u51 51),(R u110 Z2331 110),Z4022,(R (R Z7206 u82 82) u99 99)⟩,⟨Z1316,Z2873,Z4326,(R (R Z7399 u82 82) u85 85)⟩,⟨(R u96 Z1558 96),Z3211,Z4616,(R (R (R Z7569 u83 83) u85 85) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R (R Z7581 u83 83) u89 89),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,(R u32 Z1574 32),(R (R Z3261 u111 111) u128 128),Z4652⟩,⟨⟨Z518,(R Z7781 u99 99),Z518,Z518⟩,(R (R (R Z2025 u99 99) u104 104) u111 111),Z3668,(R Z6906 u89 89)⟩,⟨Z993,(R u112 (R u110 Z2377 110) 112),Z4042,(R (R Z7216 u83 83) u89 89)⟩,⟨(R (R Z1355 u82 82) u89 89),Z2959,Z4362,(R Z7408 u82 82)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z7608 u83 83),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1644 96),Z3395,Z4702⟩,⟨Z622,(R (R Z2134 u73 73) u121 121),Z3735,(R Z6968 u83 83)⟩,⟨(R u118 Z1137 118),(R u48 Z2410 48),Z4130,(R Z7242 u89 89)⟩,⟨(R u32 Z1426 32),(R (R Z3025 u51 51) u57 57),Z4440,(R Z7436 u89 89)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7648 u85 85),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u3 Z1774 3),Z3460,(R Z6517 u89 89)⟩,⟨Z702,Z2204,Z3848,(R (R Z7055 u75 75) u83 83)⟩,⟨(R (R Z1200 u83 83) u85 85),(R u49 Z2693 49),Z4174,(R (R (R Z7309 u75 75) u82 82) u89 89)⟩,⟨Z1478,(R (R Z3101 u108 108) u128 128),Z4508,(R (R (R Z7490 u82 82) u83 83) u89 89)⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R Z7711 u89 89),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1924,Z3557,(R Z6778 u75 75)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2295,Z3878,(R Z7189 u83 83)⟩,⟨(R u96 Z1242 96),Z2822,Z4262,(R (R Z7336 u75 75) u85 85)⟩,⟨(R u32 Z1523 32),Z3158,Z4578,(R Z7528 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z7589 u83 83),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,(R u96 Z1599 96),(R u48 (R u32 Z3283 32) 48),Z4662⟩,⟨⟨(R u3 Z530 3),(R Z7794 u99 99),(R u3 Z530 3),(R u3 Z530 3)⟩,(R u48 Z2035 48),Z3680,(R Z6926 u75 75)⟩,⟨(R (R Z1036 u82 82) u83 83),(R u112 (R u110 Z2387 110) 112),Z4078,(R Z7220 u83 83)⟩,⟨Z1362,(R (R Z2971 u50 50) u57 57),Z4388,(R Z7415 u83 83)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z7616 u83 83),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1652 96),Z3433,Z4722⟩,⟨(R (R Z644 u5 5) u9 9),Z2146,Z3762,(R Z6979 u85 85)⟩,⟨Z1149,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z4142,(R Z7248 u99 99)⟩,⟨(R u96 Z1444 96),(R (R Z3046 u115 115) u121 121),Z4454,Z7445⟩⟩,⟨⟨⟨Z335,(R (R Z7657 u85 85) u99 99),Z335,Z335⟩,Z1843,Z3495,Z6541⟩,⟨(R u110 Z715 110),Z2214,Z3860,(R (R Z7096 u83 83) u89 89)⟩,⟨(R u32 Z1210 32),(R u49 Z2700 49),Z4184,(R (R (R Z7320 u75 75) u83 83) u85 85)⟩,⟨Z1484,Z3108,Z4530,(R (R Z7498 u82 82) u83 83)⟩⟩,⟨⟨⟨Z471,(R Z7731 u89 89),Z471,Z471⟩,(R u118 (R u110 Z1958 110) 118),Z3613,(R (R Z6807 u83 83) u89 89)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2313,Z3976,Z7195⟩,⟨Z1255,(R (R Z2836 u115 115) u117 117),Z4280,(R (R Z7353 u75 75) u99 99)⟩,⟨(R u32 Z1534 32),(R (R Z3184 u46 46) u54 54),Z4592,(R Z7543 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7597 u83 83) u99 99),Z141,Z141⟩,(R u96 Z1603 96),Z3328,Z4676⟩,⟨Z590,(R u48 Z2047 48),Z3703,Z6945⟩,⟨Z1044,(R u110 Z2399 110),Z4094,(R Z7230 u85 85)⟩,⟨Z1376,(R (R Z2994 u114 114) u121 121),Z4402,(R (R Z7423 u85 85) u89 89)⟩⟩,⟨⟨⟨Z267,(R (R Z7635 u85 85) u89 89),Z267,Z267⟩,(R u113 (R u65 Z1705 65) 113),Z3445,Z6205⟩,⟨(R (R Z666 u69 69) u73 73),(R u110 Z2168 110),Z3771,(R Z6986 u89 89)⟩,⟨Z1164,Z2648,Z4154,Z7272⟩,⟨(R u96 Z1451 96),Z3052,Z4470,(R Z7453 u99 99)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7666 u85 85),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R (R Z1870 u104 104) u108 108),Z3512,Z6725⟩,⟨Z747,(R (R (R Z2241 u75 75) u99 99) u111 111),Z3868,(R Z7125 u89 89)⟩,⟨(R u32 Z1219 32),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4216,(R (R Z7324 u75 75) u83 83)⟩,⟨Z1508,Z3121,Z4542,(R (R Z7511 u82 82) u85 85)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z7741,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u118 (R u110 Z1970 110) 118),Z3618,(R (R Z6818 u85 85) u89 89)⟩,⟨(R u3 Z942 3),(R u110 Z2327 110),Z4006,(R (R Z7203 u82 82) u85 85)⟩,⟨Z1307,(R Z2866 u54 54),Z4294,(R (R Z7367 u75 75) u99 99)⟩,⟨(R u96 Z1549 96),(R u118 (R u110 Z3201 110) 118),Z4604,(R Z7565 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z7602 u83 83) u99 99),Z184,Z184⟩,(R u96 Z1607 96),Z3375,Z4694⟩,⟨(R (R (R Z616 u75 75) u80 80) u108 108),Z2084,Z3710,(R Z6956 u82 82)⟩,⟨Z1095,(R u48 Z2405 48),Z4114,(R Z7237 u85 85)⟩,⟨Z1413,Z3006,Z4422,(R Z7427 u85 85)⟩⟩,⟨⟨⟨Z293,(R (R Z7642 u85 85) u89 89),Z293,Z293⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3454,Z6347⟩,⟨Z692,(R u110 Z2181 110),Z3829,Z7010⟩,⟨Z1194,Z2674,Z4162,(R (R Z7294 u75 75) u83 83)⟩,⟨(R u96 Z1458 96),Z3078,Z4486,Z7467⟩⟩,⟨⟨⟨Z378,(R Z7694 u89 89),Z378,Z378⟩,(R (R Z1897 u5 5) u33 33),Z3525,Z6761⟩,⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R u48 Z2254 48),Z3874,(R Z7181 u75 75)⟩,⟨(R u96 Z1235 96),Z2787,Z4234,(R (R Z7331 u75 75) u83 83)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z3152 u117 117) u121 121),Z4554,(R (R Z7515 u82 82) u89 89)⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z7763,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1996,Z3639,(R Z6853 u99 99)⟩,⟨Z989,Z2341,Z4028,(R Z7207 u82 82)⟩,⟨Z1317,(R u118 Z2879 118),Z4342,(R (R Z7400 u82 82) u89 89)⟩,⟨(R u96 Z1559 96),Z3234,Z4624,(R (R Z7571 u83 83) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R (R Z7582 u83 83) u89 89),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,(R u32 Z1575 32),(R (R Z3262 u111 111) u128 128),Z4654⟩,⟨⟨(R u3 Z520 3),(R Z7791 u99 99),(R u3 Z520 3),(R u3 Z520 3)⟩,(R (R Z2027 u104 104) u111 111),Z3672,(R (R Z6919 u75 75) u83 83)⟩,⟨Z1014,(R u112 (R u110 Z2378 110) 112),Z4044,(R Z7217 u83 83)⟩,⟨(R (R Z1357 u82 82) u89 89),Z2962,Z4370,(R Z7410 u82 82)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z7609 u83 83),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1645 96),Z3397,Z4706⟩,⟨Z628,Z2136,Z3756,(R (R Z6971 u85 85) u89 89)⟩,⟨(R u118 Z1141 118),(R u48 Z2411 48),Z4134,(R Z7244 u89 89)⟩,⟨(R u32 Z1431 32),Z3031,Z4442,(R Z7437 u89 89)⟩⟩,⟨⟨⟨Z300,(R Z7649 u85 85),Z300,Z300⟩,(R u3 Z1783 3),Z3488,(R Z6519 u89 89)⟩,⟨(R u110 Z704 110),Z2205,Z3852,(R (R Z7059 u75 75) u99 99)⟩,⟨Z1201,(R u49 Z2694 49),Z4176,(R (R (R Z7311 u75 75) u82 82) u99 99)⟩,⟨Z1480,(R (R Z3103 u108 108) u128 128),Z4518,(R (R (R Z7492 u82 82) u83 83) u99 99)⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u104 104),(R Z7715 u89 89),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,Z1931,Z3559,(R (R Z6795 u82 82) u89 89)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2306,Z3879,(R Z7190 u85 85)⟩,⟨(R u96 Z1244 96),Z2823,Z4270,(R (R (R Z7344 u75 75) u89 89) u99 99)⟩,⟨(R u32 Z1531 32),(R (R Z3179 u46 46) u54 54),Z4582,(R (R Z7532 u82 82) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z7590 u83 83),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,(R u96 Z1600 96),(R u48 (R u32 Z3284 32) 48),Z4666⟩,⟨⟨Z531,Z7800,Z531,Z531⟩,(R u48 Z2041 48),Z3697,(R Z6935 u89 89)⟩,⟨(R (R Z1037 u82 82) u83 83),(R u112 (R u110 Z2388 110) 112),Z4080,(R Z7224 u83 83)⟩,⟨Z1371,Z2988,Z4392,(R Z7416 u83 83)⟩⟩,⟨⟨⟨Z247,(R Z7617 u83 83),Z247,Z247⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3434,Z4730⟩,⟨Z647,Z2156,Z3763,(R Z6981 u85 85)⟩,⟨Z1159,(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),Z4146,(R Z7262 u99 99)⟩,⟨(R u96 Z1445 96),(R (R Z3047 u115 115) u121 121),Z4458,Z7446⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7659 u85 85) u99 99),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1860,Z3496,Z6557⟩,⟨(R u110 Z716 110),(R (R (R Z2236 u99 99) u108 108) u111 111),Z3861,(R Z7097 u83 83)⟩,⟨(R u32 Z1212 32),(R u118 Z2774 118),Z4186,(R (R (R Z7321 u75 75) u83 83) u89 89)⟩,⟨Z1485,Z3109,Z4534,(R (R (R Z7501 u82 82) u85 85) u89 89)⟩⟩,⟨⟨⟨Z472,(R Z7733 u99 99),Z472,Z472⟩,(R u118 Z1960 118),Z3615,(R Z6808 u83 83)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2314,Z3978,Z7199⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z2862 u54 54),Z4282,(R (R Z7362 u75 75) u99 99)⟩,⟨(R u32 Z1535 32),(R u118 Z3189 118),Z4594,(R Z7545 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),(R (R Z7598 u83 83) u99 99),(R u3 Z151 3),(R u3 Z151 3)⟩,(R u96 Z1604 96),Z3333,Z4686⟩,⟨Z591,(R u48 Z2048 48),Z3704,(R (R Z6947 u82 82) u85 85)⟩,⟨(R (R Z1065 u5 5) u17 17),(R u48 Z2402 48),Z4102,(R Z7231 u85 85)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R Z2996 u114 114) u121 121),Z4408,(R Z7424 u85 85)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z7636 u85 85) u89 89),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1723,Z3447,Z6221⟩,⟨(R (R Z669 u69 69) u73 73),(R u110 Z2169 110),Z3773,(R Z6989 u89 89)⟩,⟨Z1167,Z2671,Z4156,Z7275⟩,⟨(R u96 Z1452 96),Z3074,Z4476,(R Z7454 u99 99)⟩⟩,⟨⟨⟨Z353,(R Z7670 u85 85),Z353,Z353⟩,Z1873,Z3521,(R Z6750 u82 82)⟩,⟨Z764,(R u48 Z2243 48),Z3869,Z7133⟩,⟨(R u32 Z1221 32),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4220,(R (R Z7325 u75 75) u83 83)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z3128 u57 57),Z4546,(R (R Z7512 u82 82) u89 89)⟩⟩,⟨⟨⟨Z497,Z7745,Z497,Z497⟩,Z1977,Z3619,(R Z6826 u85 85)⟩,⟨(R u3 Z944 3),(R u110 Z2328 110),Z4010,(R (R Z7204 u82 82) u89 89)⟩,⟨Z1312,(R u118 Z2867 118),Z4306,(R (R Z7368 u75 75) u99 99)⟩,⟨(R u96 Z1556 96),(R u110 Z3203 110),Z4610,(R (R (R Z7567 u83 83) u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z7603 u83 83) u99 99),Z185,Z185⟩,(R u96 Z1608 96),Z3392,Z4696⟩,⟨(R (R Z617 u80 80) u108 108),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3716,(R (R Z6960 u83 83) u89 89)⟩,⟨Z1096,(R u48 Z2406 48),Z4122,(R Z7238 u89 89)⟩,⟨(R u32 Z1418 32),Z3009,Z4426,(R Z7431 u85 85)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z7643 u85 85) u99 99),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R Z1762 u66 66) u114 114),Z3455,(R (R Z6413 u83 83) u99 99)⟩,⟨(R Z694 u46 46),(R Z2186 u108 108),Z3830,(R Z7042 u89 89)⟩,⟨(R (R Z1195 u83 83) u85 85),(R (R Z2676 u114 114) u115 115),Z4166,(R (R Z7298 u75 75) u99 99)⟩,⟨Z1466,Z3080,Z4492,Z7471⟩⟩,⟨⟨⟨Z379,(R (R Z7704 u89 89) u99 99),Z379,Z379⟩,Z1899,Z3536,(R (R Z6766 u75 75) u83 83)⟩,⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R u48 Z2259 48),Z3875,(R Z7185 u75 75)⟩,⟨(R u96 Z1236 96),Z2796,Z4236,(R (R Z7333 u75 75) u85 85)⟩,⟨Z1519,(R (R Z3153 u117 117) u121 121),Z4560,(R (R Z7521 u82 82) u89 89)⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),(R Z7769 u99 99),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z2001,Z3641,(R Z6903 u82 82)⟩,⟨Z990,(R Z2347 u111 111),Z4030,(R Z7208 u82 82)⟩,⟨Z1322,(R (R Z2891 u104 104) u128 128),Z4350,(R Z7401 u82 82)⟩,⟨(R u96 Z1560 96),Z3248,Z4628,(R (R Z7578 u83 83) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14550 ok14550)
