import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s38742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 1135001675037114412) (lf 1351843) (lf 1351843)) (node (lf 1477229061658451976) (lf 981894682412531784) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1810649) (lf 9003083042754686468110) (lf 1810649) (lf 1810649))) (node (node (lf 106507) (lf 3359063) (lf 106507) (lf 106507)) (node (lf 4094009357) (lf 954873085252239432) (lf 4094009357) (lf 4094009357)) (node (lf 8191291231262545068174) (lf 141300800765978) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657395039200477232) (lf 15972810778) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1187857) (lf 878294295977984016) (lf 1187857) (lf 1187857)) (node (lf 16443220149) (lf 6420151563962208682000) (lf 16443220149) (lf 16443220149)) (node (lf 103367511432038939215052822) (lf 82472499068936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130777) (lf 111063962566726) (lf 16712130777) (lf 16712130777))) (node (node (lf 100615985488019) (lf 981874339434151964) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 1135009371148746780) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 115458116829196) (lf 138003407855819) (lf 138003407855819)) (lf 2105597))) (node (node (node (lf 873787397950750852) (lf 3522863) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 810742502202319010) (lf 981891932828155950) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 129207314784459) (lf 1107974028146950152) (lf 129207314784459) (lf 129207314784459)) (node (lf 133056612024482) (lf 7748371183765775745046) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 1135019267223158860) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448525) (lf 1071947978161569825) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 7305658340891777351716) (lf 2007157) (lf 2007157))) (node (node (lf 7674566190327676371080) (lf 981874338628845584) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135801968320663) (lf 6420178585559972954128) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 9224110701968642834440) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578857179) (lf 135255903092846) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 119307280507017) (lf 107214867251230) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292319) (lf 7896026205547059920926) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 7305586271203111387150) (lf 6241755165) (lf 6241755165)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 3547567) (lf 2617368583) (lf 2617368583)) (node (lf 100067236438178) (lf 1144013272338382900) (lf 100067236438178) (lf 100067236438178)) (node (lf 13758980237) (lf 9529729038) (lf 13758980237) (lf 13758980237)) (node (lf 15772262573) (lf 134150485868566) (lf 15772262573) (lf 15772262573))) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703087) (lf 981901277938794580) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 17248977012) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863540) (lf 7748542328248197529636) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14295441555) (lf 107214867202072) (lf 14295441555) (lf 14295441555)) (node (lf 8120639529) (lf 7895909108658213191704) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 7748542312855034740744) (lf 5973286937) (lf 5973286937)) (node (lf 16980599029) (lf 9002956974950468698186) (lf 16980599029) (lf 16980599029))) (node (node (lf 85837127663781805736280076) (lf 1135014319085289502) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 7822239238048180518958) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 6125057700878335901710) (lf 8523604059) (lf 8523604059)) (lf 3457297))) (node (node (node (lf 79791760605869319544422404) (lf 3440973) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416524453) (lf 1144014371850010678) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967755) (lf 891795194289332246) (lf 131405666967755) (lf 131405666967755)) (node (lf 1648379043718479918) (lf 11006148634) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 81605370723237347941498886) (lf 3506557) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16174686353) (lf 1080983768276009050) (lf 16174686353) (lf 16174686353)) (node (lf 16443449557) (lf 1157555960211685458) (lf 16443449557) (lf 16443449557)) (node (lf 136905775308983) (lf 137450094542886) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30238650343447) (lf 878297595318222876) (lf 30238650343447) (lf 30238650343447)) (node (lf 137451705696443) (lf 6715326497336932417564) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626206978123) (lf 738667307118837772) (lf 67626206978123) (lf 67626206978123)) (lf 140204578824383)) (node (node (lf 122608365592727) (lf 1080956280485314600) (lf 122608365592727) (lf 122608365592727)) (node (lf 1728707) (lf 9298239972726016966702) (lf 1728707) (lf 1728707)) (node (lf 14966972575) (lf 115458251046926) (lf 14966972575) (lf 14966972575)) (lf 3375389)))) (node (node (node (node (lf 155655) (lf 3424553) (lf 155655) (lf 155655)) (node (lf 24741763391493) (lf 878301994572759086) (lf 24741763391493) (lf 24741763391493)) (node (lf 119310502125705) (lf 981901279482298452) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777873) (lf 738672804676976662) (lf 1777873) (lf 1777873))) (node (node (lf 5033287691) (lf 3539287) (lf 5033287691) (lf 5033287691)) (node (lf 12684992677) (lf 1080973872671359048) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092016033906830) (lf 11007172644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194321) (lf 909835981346619418) (lf 16175194321) (lf 16175194321))) (node (node (lf 82209907356971112272592904) (lf 810737552788455440) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825655847) (lf 5829873768000938803216) (lf 3825655847) (lf 3825655847)) (node (lf 135804250415303) (lf 9076473698983914684424) (lf 135804250415303) (lf 135804250415303)) (node (lf 16711884985) (lf 135253218738246) (lf 16711884985) (lf 16711884985))) (node (node (lf 963857191877664914) (lf 1134996726765027356) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564735) (lf 9298077833243826683932) (lf 1564735) (lf 1564735)) (node (lf 1126021967399051466) (lf 137448349712396) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3277107) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 1144009973803499566) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 141296639623180) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16174882985) (lf 91269531746326) (lf 16174882985) (lf 16174882985))) (node (node (lf 42333143932933) (lf 3408241) (lf 42333143932933) (lf 42333143932933)) (node (lf 105015105872015) (lf 954876383787122766) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 1157562554328760358) (lf 14027432137) (lf 14027432137)) (node (lf 8121131093) (lf 9224119724561060380708) (lf 8121131093) (lf 8121131093))) (node (node (lf 1204243) (lf 1134996725959720976) (lf 1204243) (lf 1204243)) (node (lf 1107986675685179542) (lf 7822131135164449013776) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076770979996205891734) (lf 9002758780282980319240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 138004481663163) (lf 137455463252086) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 7969822190145161576584) (lf 927831144039825438) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325151) (lf 1116994972773449758) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 9076473702282449567758) (lf 16980353243) (lf 16980353243)) (lf 3178761))) (node (node (node (lf 4765048839) (lf 3293511) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 918834390481076278) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1157533965415399438) (lf 1695823) (lf 1695823)) (node (lf 16980222125) (lf 7748524306153106620438) (lf 16980222125) (lf 16980222125))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288670225) (lf 1135023665269669972) (lf 3288670225) (lf 3288670225)) (node (lf 8929188018558074372242) (lf 17248993398) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827109511255) (lf 9224281854147646013476) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14295474329) (lf 963859940656201752) (lf 14295474329) (lf 14295474329)) (node (lf 12416639129) (lf 837756402310299672) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 9003083039456151584776) (lf 16711885015) (lf 16711885015)) (node (lf 16980549853) (lf 9003083080138081812562) (lf 16980549853) (lf 16980549853))) (node (node (lf 14832607389) (lf 810740302842593320) (lf 14832607389) (lf 14832607389)) (node (lf 1548465) (lf 9297978763947629002798) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 9076536752677232869390) (lf 6376054815) (lf 6376054815)) (lf 3227927))) (node (node (node (lf 92919001391241) (lf 3440975) (lf 92919001391241) (lf 92919001391241)) (node (lf 6789194545579406164104) (lf 116560716128340) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 131405666967695) (lf 1157559254720086038) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735727) (lf 1071946878649925658) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113809185431691) (lf 3408255) (lf 113809185431691) (lf 113809185431691)) (node (lf 168228903354386) (lf 1135026963804553306) (lf 168228903354386) (lf 168228903354386)) (node (lf 48934106587207) (lf 7305541231908302716936) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310192311) (lf 7748542329347709157414) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30238650327047) (lf 102265521405980) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094074925) (lf 7895918118056491204636) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195803) (lf 909804095509053452) (lf 67626341195803) (lf 67626341195803)) (lf 140204310257855)) (node (node (lf 999903581619609750) (lf 810742501865848876) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 47834057990151) (lf 981886985562701878) (lf 47834057990151) (lf 47834057990151)) (node (lf 778273) (lf 137448483930126) (lf 778273) (lf 778273)) (lf 3490077)))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 2751766533) (lf 918829992434565166) (lf 2751766533) (lf 2751766533)) (node (lf 972891882211819656) (lf 1144034164602814554) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1712289) (lf 909809593067192342) (lf 1712289) (lf 1712289))) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 1144024267454660680) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 945846087204503585) (lf 7583965263) (lf 7583965263)) (node (lf 16174948529) (lf 1107996566926999578) (lf 16174948529) (lf 16174948529))) (node (node (lf 79724190736521) (lf 900809545336029200) (lf 79724190736521) (lf 79724190736521)) (node (lf 7986405399) (lf 7379400270195359711248) (lf 7986405399) (lf 7986405399)) (node (lf 135804653068499) (lf 9127018504) (lf 135804653068499) (lf 135804653068499)) (node (lf 207816154382459) (lf 134153975529546) (lf 207816154382459) (lf 207816154382459))) (node (node (lf 1253401) (lf 878294296917508126) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 6641602572536254922782) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 9002920912068589207564) (lf 6241869909) (lf 6241869909)) (lf 3260675))) (node (node (node (lf 1155205) (lf 3359031) (lf 1155205) (lf 1155205)) (node (lf 10846928735012546469894) (lf 927840490224205876) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1679437) (lf 891789696731193356) (lf 1679437) (lf 1679437)) (node (lf 16107765928) (lf 8781397859094644441110) (lf 16107765928) (lf 16107765928))) (node (node (lf 81000834017446539126980612) (lf 3506545) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855780697969049742) (lf 981897981551394894) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027399313) (lf 13557309514) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 130852890460196) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221203) (lf 878287699444989976) (lf 221203) (lf 221203)) (node (lf 3825655861) (lf 981886983012565008) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 111059801817096) (lf 5973401685) (lf 5973401685)) (node (lf 9298289549712696230074) (lf 9224281872839343685702) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85232590831888008332066826) (lf 963859941058854942) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516129) (lf 981886984623177768) (lf 516129) (lf 516129)) (node (lf 14832803997) (lf 9529671694) (lf 14832803997) (lf 14832803997)) (lf 3293453))) (node (node (node (lf 40133315338245) (lf 3490121) (lf 40133315338245) (lf 40133315338245)) (node (lf 11342766245) (lf 954863187500105782) (lf 11342766245) (lf 11342766245)) (node (lf 61028197556295) (lf 1157555955648282638) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554170245292) (lf 9224281846451064619030) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 7527046286980976582788) (lf 3277179) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702697) (lf 981902379597906006) (lf 11879702697) (lf 11879702697)) (node (lf 64327403610195) (lf 909835981346619425) (lf 64327403610195) (lf 64327403610195)) (node (lf 1684415537923154006) (lf 9076870031144286797860) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14295670917) (lf 1080953530968047640) (lf 14295670917) (lf 14295670917)) (node (lf 16711622837) (lf 7600842268271616311320) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 7305550241306580729868) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634747966) (lf 9224480053213180903534) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 52228882915351) (lf 900827139132686376) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515681) (lf 9150512897748741242926) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 7453232281387094294542) (lf 14967070935) (lf 14967070935)) (lf 3424537))) (node (node (node (lf 756688309946753156) (lf 3227987) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 163830319906826) (lf 131953878917232) (lf 163830319906826) (lf 163830319906826)) (node (lf 131406606491851) (lf 90162369667098) (lf 131406606491851) (lf 131406606491851)) (node (lf 1144046262788374734) (lf 909818389160312858) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 96217938911371) (lf 3539327) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825639461) (lf 1135039060579942512) (lf 3825639461) (lf 3825639461)) (node (lf 65427317907539) (lf 6124958618387998687240) (lf 65427317907539) (lf 65427317907539)) (node (lf 1144050661371592886) (lf 8781596026274342125606) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 84023517546408279848181778) (lf 918823944650850332) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 8389107757) (lf 837761900136955932) (lf 8389107757) (lf 8389107757)) (node (lf 67626072629275) (lf 7305649320498383061004) (lf 67626072629275) (lf 67626072629275)) (lf 9445881521099197104318)) (node (node (lf 270367) (lf 918828892922937388) (lf 270367) (lf 270367)) (node (lf 118211393167559) (lf 8855392018564662329398) (lf 118211393167559) (lf 118211393167559)) (node (lf 729121) (lf 7748542316153569624078) (lf 729121) (lf 729121)) (lf 3440927)))) (node (node (node (node (lf 1335435) (lf 3326251) (lf 1335435) (lf 1335435)) (node (lf 10773132750418941878276) (lf 954858789453594670) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1486237360156401674) (lf 9298113888429124780108) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1925283) (lf 6125057705276382412822) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 3154436111) (lf 981896879892283468) (lf 3154436111) (lf 3154436111)) (node (lf 5436448785) (lf 17248337958) (lf 5436448785) (lf 5436448785)) (node (lf 16846348531) (lf 1126015363751493658) (lf 16846348531) (lf 16846348531))) (node (node (lf 114910844559503) (lf 954852740864573456) (lf 114910844559503) (lf 114910844559503)) (node (lf 135802102669463) (lf 8043483056850111528976) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 7453223270889304653832) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204713140443) (lf 134154512400466) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10268893321) (lf 810737553727979550) (lf 10268893321) (lf 10268893321)) (node (lf 12819325103) (lf 6715398556030482104350) (lf 12819325103) (lf 12819325103)) (node (lf 6241820749) (lf 675618011176157198) (lf 6241820749) (lf 6241820749)) (lf 3326211))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1543577607) (lf 1543577607)) (node (lf 1324087980348203014) (lf 981891933230809140) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14027432139) (lf 78067540377614) (lf 14027432139) (lf 14027432139)) (node (lf 1925323) (lf 108861718052886) (lf 1925323) (lf 1925323))) (node (node (lf 112711552835723) (lf 3277175) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071961176664227982) (lf 1135020368882270286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 15973228654) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 7748524313849688014884) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1728659) (lf 783715955561054232) (lf 1728659) (lf 1728659)) (node (lf 3825639465) (lf 837755302798655512) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 135249057988616) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227619388) (lf 9224317901636362715206) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 33537051025421) (lf 1080953531370700830) (lf 33537051025421) (lf 33537051025421)) (node (lf 401441) (lf 1144016571477245996) (lf 401441) (lf 401441)) (node (lf 9298154428528259072156) (lf 1071934784021938190) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293455))) (node (node (node (lf 40133852274697) (lf 3260747) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524455) (lf 981891933365026870) (lf 12416524455) (lf 12416524455)) (node (lf 61028197523471) (lf 10066599958) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574767) (lf 9003083047152732979222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43433863553039) (lf 3391869) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 1135024764781297750) (lf 11879686289) (lf 11879686289)) (node (lf 134704738771155) (lf 1157560357452955718) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672243) (lf 115459861659686) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 954862087250788484) (lf 878288799225069596) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 9150418326558640242840) (lf 7896134288639582126104) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1794139) (lf 9076437672385918910476) (lf 1794139) (lf 1794139)) (lf 140204578889967)) (node (node (lf 86441664369572614550798350) (lf 927848736896958504) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105505) (lf 9371909855430677545006) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 9076545759876487626766) (lf 14967038159) (lf 14967038159)) (lf 3244315))) (node (node (node (lf 900812294652559497) (lf 3375445) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288703013) (lf 139650460311678) (lf 3288703013) (lf 3288703013)) (node (lf 122609439662223) (lf 2105370) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144045712696787118) (lf 1125991174495322138) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 927828394321764490) (lf 878287698908119056) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11363716799950966136868) (lf 1144052854756982908) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65427317907527) (lf 9002650693891923230728) (lf 65427317907527) (lf 65427317907527)) (node (lf 13872528070710259286072) (lf 9076870032243798425638) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 100615582834835) (lf 954852741669879836) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107357) (lf 918836589034569756) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 7305658327697637818380) (lf 138003542139083) (lf 138003542139083)) (lf 1056893)) (node (node (lf 1319071) (lf 981879287706239020) (lf 1319071) (lf 1319071)) (node (lf 117661570228418) (lf 9372026953419035902006) (lf 117661570228418) (lf 117661570228418)) (node (lf 1827033) (lf 8781596013080202592270) (lf 1827033) (lf 1827033)) (lf 3178789))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 1144008874291871788) (lf 1368227) (lf 1368227)) (node (lf 14027399367) (lf 981896881435787340) (lf 14027399367) (lf 14027399367)) (node (lf 1810641) (lf 9076870019049658892302) (lf 1810641) (lf 1810641))) (node (node (lf 5033271307) (lf 3408215) (lf 5033271307) (lf 5033271307)) (node (lf 11068316686594672459788) (lf 963880282359513160) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8781587041621250719886) (lf 115454224113690) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974511) (lf 16375513114) (lf 1974511) (lf 1974511))) (node (node (lf 9346855575561) (lf 774708755769425936) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443154597) (lf 837753103238496272) (lf 16443154597) (lf 16443154597)) (node (lf 119311441748167) (lf 7305586267904576503816) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130745) (lf 115462009143366) (lf 16712130745) (lf 16712130745))) (node (node (lf 118209782145171) (lf 1080953531236483100) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992669) (lf 1144016570403504156) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675210) (lf 130851279847436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105593))) (node (node (node (lf 1089541) (lf 3162419) (lf 1089541) (lf 1089541)) (node (lf 774711505958748292) (lf 1080959579020197934) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129206375243915) (lf 1125988426656464904) (lf 129206375243915) (lf 129206375243915)) (node (lf 958501) (lf 8781388851895389683734) (lf 958501) (lf 958501))) (node (node (lf 42333143965709) (lf 3309935) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122137102) (lf 1135019269370642508) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448521) (lf 1157555957258895398) (lf 14027448521) (lf 14027448521)) (node (lf 8389599349) (lf 7453232293481722200100) (lf 8389599349) (lf 8389599349))) (node (node (lf 7674638256168252850316) (lf 981891930814890000) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 855785096552431766) (lf 6641539514444890226704) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9076798002144061571270) (lf 91268592222216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578791643) (lf 137454926381166) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 119309428007063) (lf 900809546275553310) (lf 119309428007063) (lf 119309428007063)) (node (lf 17114325175) (lf 918836589168787486) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 7453160223793056235534) (lf 8389369885) (lf 8389369885)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 3211591) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 102266796531766) (lf 1384489) (lf 1384489)) (node (lf 14027432077) (lf 10805690382) (lf 14027432077) (lf 14027432077)) (node (lf 16980517069) (lf 135249997512726) (lf 16980517069) (lf 16980517069))) (node (node (lf 112711552835717) (lf 3424633) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288703017) (lf 981901280086278228) (lf 3288703017) (lf 3288703017)) (node (lf 120410819158163) (lf 16509747233) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004367540) (lf 8781559996377811468324) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 12147990675) (lf 900809545872900120) (lf 12147990675) (lf 12147990675)) (node (lf 8120639513) (lf 8043483061248158040088) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 9002920909869565952008) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245789) (lf 9076743951245441122378) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478164998020239958028) (lf 1144003926154002462) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564833) (lf 7896026214343152943150) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 90169483231246) (lf 6376087583) (lf 6376087583)) (lf 3490065))) (node (node (node (lf 84122371432581) (lf 3457357) (lf 84122371432581) (lf 84122371432581)) (node (lf 11342749833) (lf 109963646361672) (lf 11342749833) (lf 11342749833)) (node (lf 114912858300559) (lf 891795198249058326) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648386740299874350) (lf 891802890870751258) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 81605370723245044522893318) (lf 3539325) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3691421715) (lf 1080983770423492698) (lf 3691421715) (lf 3691421715)) (node (lf 16443482325) (lf 5239505895649074839560) (lf 16443482325) (lf 16443482325)) (node (lf 140204310421719) (lf 7748524314949199642662) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47830836387863) (lf 810737553593761820) (lf 47830836387863) (lf 47830836387863)) (node (lf 16778756283) (lf 837756402578735132) (lf 16778756283) (lf 16778756283)) (node (lf 51133398212635) (lf 747674506507796492) (lf 51133398212635) (lf 51133398212635)) (lf 140204578693311)) (node (node (lf 122608365592719) (lf 1134999476013858856) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 9372062977818008420398) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 130851414065166) (lf 17114587295) (lf 17114587295)) (lf 3391773)))) (node (node (node (node (lf 155659) (lf 3457321) (lf 155659) (lf 155659)) (node (lf 3020234789) (lf 102266259660846) (lf 3020234789) (lf 3020234789)) (node (lf 13490512009) (lf 1080983769819512922) (lf 13490512009) (lf 13490512009)) (node (lf 2105561) (lf 747680004065935382) (lf 2105561) (lf 2105561))) (node (node (lf 221195) (lf 3391835) (lf 221195) (lf 221195)) (node (lf 11611185293) (lf 1117002669690388552) (lf 11611185293) (lf 11611185293)) (node (lf 1712209) (lf 11006910500) (lf 1712209) (lf 1712209)) (node (lf 16175194289) (lf 945864778902454298) (lf 16175194289) (lf 16175194289))) (node (node (lf 82209907429036952849072140) (lf 878300893047848976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228309031) (lf 6420169578360718196752) (lf 4228309031) (lf 4228309031)) (node (lf 119311441649815) (lf 9224047651573859532808) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 137452242026566) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870386017198226) (lf 1135014318951071772) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228309039) (lf 9298113862040845713436) (lf 4228309039) (lf 4228309039)) (node (lf 1126020867820241098) (lf 7453376395475658784780) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 3309875) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 819754099167117364) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634004080183119200394) (lf 9395511308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16711753897) (lf 7305658333195195957270) (lf 16711753897) (lf 16711753897))) (node (node (lf 42334217674757) (lf 3441009) (lf 42334217674757) (lf 42334217674757)) (node (lf 131404458746023) (lf 963883580894396494) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948557) (lf 13288874054) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 108862657576996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1812127763) (lf 1135014318145765392) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 9297870661063897497616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 9076545756577952743432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372081034555501134042) (lf 7748542346939895201862) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 50029859676187) (lf 927848736225869854) (lf 50029859676187) (lf 50029859676187)) (node (lf 9371806279240076607646) (lf 1135009371282964510) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832853149) (lf 9224047654872394416142) (lf 14832853149) (lf 14832853149)) (lf 3195149))) (node (node (node (lf 79187223900077411688054791) (lf 3342663) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10920724719606218145800) (lf 918841538581725238) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535523139599) (lf 909805195020738574) (lf 44535523139599) (lf 44535523139599)) (node (lf 138554573144268) (lf 9076689879462610255894) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703081) (lf 1135023667417153620) (lf 7583703081) (lf 7583703081)) (node (lf 8929206032956583854226) (lf 16778535034) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827109511223) (lf 8781596025174830497828) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295441541) (lf 963877532842246168) (lf 14295441541) (lf 14295441541)) (node (lf 16711622839) (lf 7600770210677578252312) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 6051171644292049518604) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 9076870056433054236754) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853224588) (lf 819747502097350696) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548449) (lf 963872586516316206) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 9224110705267177717774) (lf 8523604047) (lf 8523604047)) (lf 3277079))) (node (node (node (lf 110511187435657) (lf 3457359) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154485259) (lf 117660227756118) (lf 3154485259) (lf 3154485259)) (node (lf 122609439695047) (lf 1107967979624341526) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191861423) (lf 1125990074983677978) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 96217938927759) (lf 3441023) (lf 96217938927759) (lf 96217938927759)) (node (lf 20535738386) (lf 1144034163059310682) (lf 20535738386) (lf 20535738386)) (node (lf 65426915254355) (lf 9002641686692668473352) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050661371822294) (lf 8781559997477323096102) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 47830836371463) (lf 107214867234844) (lf 47830836371463) (lf 47830836371463)) (node (lf 4094074909) (lf 8855148809891132719132) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694859) (lf 945832893064888332) (lf 67626072694859) (lf 67626072694859)) (lf 9445881521099734106334)) (node (node (lf 999903581619609742) (lf 819749701120606252) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1468216364308684806) (lf 1144016572148334646) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 761945) (lf 7748524301755060109326) (lf 761945) (lf 761945)) (lf 3522845)))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 3557138469) (lf 918841538044854318) (lf 3557138469) (lf 3557138469)) (node (lf 1663051) (lf 1144046259230720112) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 945838390623027222) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 13624254603) (lf 3440993) (lf 13624254603) (lf 13624254603)) (node (lf 3288719399) (lf 1144024269602144328) (lf 3288719399) (lf 3288719399)) (node (lf 5436465169) (lf 11140382753) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 1126010965704917018) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059469) (lf 918823943845543952) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633159703) (lf 7600761199080276983824) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631447) (lf 6125057697579801018376) (lf 122609976631447) (lf 122609976631447)) (node (lf 207816020156506) (lf 135253487173706) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 10330573028833030774806) (lf 774708756708950046) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341871) (lf 837764099294461982) (lf 8523341871) (lf 8523341871)) (node (lf 6241869901) (lf 9076707888363561631756) (lf 6241869901) (lf 6241869901)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 1324087980348211239) (lf 954862087988478004) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1495245659191222346) (lf 891789700690919436) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 16644636840) (lf 9002758787979561713686) (lf 16644636840) (lf 16644636840))) (node (node (lf 86321394720907) (lf 3539313) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176731410598) (lf 1080977171206242382) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16174948497) (lf 17248632906) (lf 16174948497) (lf 16174948497)) (node (lf 7852433461) (lf 135250937036836) (lf 7852433461) (lf 7852433461))) (node (node (lf 5570256915) (lf 734173610880778264) (lf 5570256915) (lf 5570256915)) (node (lf 3825655849) (lf 1144016569598197776) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 115457848393736) (lf 5973401673) (lf 5973401673)) (node (lf 9372076526007534436538) (lf 8781596043866528170054) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10404368996933625331722) (lf 963877533244899358) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 466993) (lf 9371927866530652176424) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 891790796242763790) (lf 16980353229) (lf 16980353229)) (lf 3211535))) (node (node (node (lf 40133852209157) (lf 3539273) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318121824393) (lf 963870386754863158) (lf 97318121824393) (lf 97318121824393)) (node (lf 43435743043599) (lf 738672804677034006) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554572898476) (lf 8781596017478249103382) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1171471) (lf 3309947) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 1080981569252753494) (lf 11879702673) (lf 11879702673)) (node (lf 64327672045651) (lf 1157536168196784198) (lf 64327672045651) (lf 64327672045651)) (node (lf 1684415537923153974) (lf 9224443983734231646244) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 810733705035399300) (lf 1116982327987077144) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416524441) (lf 7896026202248525037592) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 7453124193896525578252) (lf 16711885001) (lf 16711885001)) (lf 115457138711704186634616894)) (node (node (lf 52231030431771) (lf 918826693899681832) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105529) (lf 9298086850338686091310) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 7748380186566983991310) (lf 14967070927) (lf 14967070927)) (lf 3473689))) (node (node (node (lf 900803498022609028) (lf 3277139) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 19998801930) (lf 136351925428344) (lf 19998801930) (lf 19998801930)) (node (lf 122609439694991) (lf 270362) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144046262788374702) (lf 945847186716147738) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 113810124955787) (lf 734170311808974864) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094074917) (lf 1144046257687216240) (lf 4094074917) (lf 4094074917)) (node (lf 65426781003847) (lf 78074452492296) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050111280234678) (lf 9076743931454231822374) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 84023517546404981246148614) (lf 918841536836894748) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107741) (lf 837764099160244252) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 7453223273088327909388) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445881518900173848766)) (node (node (lf 270365) (lf 927848737165393964) (lf 270365) (lf 270365)) (node (lf 963883583378350274) (lf 9371900852629469298742) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 663585) (lf 8781559984283183562766) (lf 663585) (lf 663585)) (lf 3473695)))) (node (node (node (node (lf 1597579) (lf 3391789) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 963865988708352046) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486237360290619402) (lf 9372026973210245202010) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1990851) (lf 90170020102166) (lf 1990851) (lf 1990851))) (node (node (lf 15944059559947) (lf 3539297) (lf 15944059559947) (lf 15944059559947)) (node (lf 7449468967) (lf 981896882039767116) (lf 7449468967) (lf 7449468967)) (node (lf 7583965257) (lf 891803990382395425) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 1108016358136594458) (lf 16577880275) (lf 16577880275))) (node (node (lf 97316510998665) (lf 954870333050617872) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015642742935) (lf 9371648630159615164432) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 7748371176069194350600) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204713140411) (lf 135254024044626) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 12416393367) (lf 878300893987373086) (lf 12416393367) (lf 12416393367)) (node (lf 12819325087) (lf 837768497341038622) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 6051207674188580175886) (lf 8389369941) (lf 8389369941)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3473729) (lf 2617319431) (lf 2617319431)) (node (lf 100617059377319) (lf 1080962877555081268) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082829) (lf 78073982828558) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 111060741341206) (lf 16846282987) (lf 16846282987))) (node (node (lf 112709673787525) (lf 3309943) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 1144027565989544014) (lf 1450033) (lf 1450033)) (node (lf 1522263958689046546) (lf 15972966510) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 136905641074869) (lf 8781541981979301953572) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14161207443) (lf 810737553325326360) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 7379400274593406222360) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 137448081276936) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658288700) (lf 9076870049835984470086) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069837) (lf 1116982328389730334) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 9371756733043346669614) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826911) (lf 1098956382188814350) (lf 1826911) (lf 1826911)) (lf 3375377))) (node (node (node (lf 40134926016521) (lf 3293515) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766217) (lf 1080963977066709046) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929465358) (lf 10805755926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 9076870023447705403414) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 25840603750407) (lf 3416479) (lf 25840603750407) (lf 25840603750407)) (node (lf 16174686381) (lf 1135024766928781398) (lf 16174686381) (lf 16174686381)) (node (lf 14564368595) (lf 1157540566511796298) (lf 14564368595) (lf 14564368595)) (node (lf 136905775538359) (lf 130853024677926) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 954862087519223940) (lf 756694358065217564) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12752224443) (lf 6198817663272125448220) (lf 12752224443) (lf 12752224443)) (node (lf 51133398278219) (lf 82472767504396) (lf 51133398278219) (lf 51133398278219)) (lf 140204578889951)) (node (node (lf 86441664369572614550765582) (lf 954855490918711336) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9445588753034933305504) (lf 9150566940944269787182) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 9224119712466432475150) (lf 17114587351) (lf 17114587351)) (lf 3277083))) (node (node (node (lf 1138699) (lf 3391829) (lf 1138699) (lf 1138699)) (node (lf 3288702989) (lf 918844286085726280) (lf 3288702989) (lf 3288702989)) (node (lf 131405532684431) (lf 108856349040666) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 13288128538) (lf 1974385) (lf 1974385))) (node (node (lf 927837190414786698) (lf 734173610343907344) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416622757) (lf 1144052856904466556) (lf 12416622757) (lf 12416622757)) (node (lf 65427317907479) (lf 675614712641273864) (lf 65427317907479) (lf 65427317907479)) (node (lf 13872528070710125068344) (lf 9224443984833743274022) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 100615985504407) (lf 954870333855924252) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091067) (lf 981886983817871388) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 9076545758776975998988) (lf 122610245066955) (lf 122610245066955)) (lf 1056889)) (node (node (lf 1319069) (lf 981891932693938220) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 9298276005921082507318) (lf 1646665) (lf 1646665)) (node (lf 1827025) (lf 9002956941965119864846) (lf 1827025) (lf 1827025)) (lf 3162407))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 810743601377476654) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 1144026468021420108) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105565) (lf 9224443971639603740686) (lf 2105565) (lf 2105565))) (node (node (lf 1812062219) (lf 3424599) (lf 1812062219) (lf 1812062219)) (node (lf 11879686309) (lf 963880284506996808) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125297806) (lf 141301337702426) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194321) (lf 16509747226) (lf 16175194321) (lf 16175194321))) (node (node (lf 26939175837705) (lf 878296495001272336) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098981675520925860) (lf 7600743184681767469072) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804250415315) (lf 7453160220494521352200) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712114393) (lf 130855172161606) (lf 16712114393) (lf 16712114393))) (node (node (lf 118209782210711) (lf 1080971123422527516) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091053) (lf 7896107269240841109532) (lf 16980091053) (lf 16980091053)) (node (lf 999920078253867210) (lf 134149814779916) (lf 999920078253867210) (lf 999920078253867210)) (lf 2105585))) (node (node (node (lf 872488965) (lf 3195187) (lf 872488965) (lf 872488965)) (node (lf 810740302977712260) (lf 1116988376039227438) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 120410416439435) (lf 639588115115261964) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712081609) (lf 9076536757075279380502) (lf 16712081609) (lf 16712081609))) (node (node (lf 42334217707533) (lf 3342703) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524477583) (lf 1144026466477916236) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948559) (lf 1157559255793827878) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 8781397866791225835556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252850312) (lf 1080953530431176720) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107989974287311014) (lf 6715326490739862650896) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8191327264458147414166) (lf 7305658325498614562824) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578660539) (lf 135256305746036) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12416393353) (lf 900827138461597726) (lf 12416393353) (lf 12416393353)) (node (lf 12819226783) (lf 981886983952089118) (lf 12819226783) (lf 12819226783)) (node (lf 14832853205) (lf 7748308128972945932302) (lf 14832853205) (lf 14832853205)) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3227975) (lf 2617434119) (lf 2617434119)) (node (lf 26940786663461) (lf 900819991971561526) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832738445) (lf 17248141326) (lf 14832738445) (lf 14832738445)) (node (lf 16980517037) (lf 137449020801046) (lf 16980517037) (lf 16980517037))) (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288702993) (lf 1080980469741125716) (lf 3288702993) (lf 3288702993)) (node (lf 133605361377491) (lf 16510099574) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513849524) (lf 9002920925262728740900) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14295670931) (lf 927831143637172248) (lf 14295670931) (lf 14295670931)) (node (lf 12416639157) (lf 6346391613663047041048) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 9076707886164538376200) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245757) (lf 9076870052035007725642) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12684861581) (lf 774711505823563816) (lf 12684861581) (lf 12684861581)) (node (lf 2105535) (lf 8855256906177794457646) (lf 2105535) (lf 2105535)) (node (lf 6376054863) (lf 7453223274187839537166) (lf 6376054863) (lf 6376054863)) (lf 3522833))) (node (node (node (lf 92918464454789) (lf 3490125) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879653513) (lf 112162669617228) (lf 11879653513) (lf 11879653513)) (node (lf 131405666967751) (lf 945838390623084566) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735787) (lf 909817289648668698) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 87420906365067) (lf 3359103) (lf 87420906365067) (lf 87420906365067)) (node (lf 168228903354386) (lf 1117012565295038554) (lf 168228903354386) (lf 168228903354386)) (node (lf 1098999269854716114) (lf 5534653800828964536328) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310421687) (lf 8781541983078813581350) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47832447000599) (lf 819744752848519196) (lf 47832447000599) (lf 47832447000599)) (node (lf 16778772667) (lf 7379409283991684235292) (lf 16778772667) (lf 16778772667)) (node (lf 67626206978075) (lf 9395453964) (lf 67626206978075) (lf 67626206978075)) (lf 140204310388959)) (node (node (lf 855771900802154638) (lf 1144006675268616232) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 47834058006599) (lf 9371765743541136310324) (lf 47834058006599) (lf 47834058006599)) (node (lf 778333) (lf 134149948997646) (lf 778333) (lf 778333)) (lf 3440925)))) (node (node (node (node (lf 1161938600137375748) (lf 3506473) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 29139809902597) (lf 900815593925050414) (lf 29139809902597) (lf 29139809902597)) (node (lf 14027399305) (lf 1117012566838542426) (lf 14027399305) (lf 14027399305)) (node (lf 1777825) (lf 10066542614) (lf 1777825) (lf 1777825))) (node (node (lf 5033385995) (lf 3318163) (lf 5033385995) (lf 5033385995)) (node (lf 12684992653) (lf 1135017068199903304) (lf 12684992653) (lf 12684992653)) (node (lf 5436465229) (lf 17248321572) (lf 5436465229) (lf 5436465229)) (node (lf 1974481) (lf 1107994367903711258) (lf 1974481) (lf 1974481))) (node (node (lf 82209907429036952849072136) (lf 819744752043212816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3691307031) (lf 6715317483540607893520) (lf 3691307031) (lf 3691307031)) (node (lf 135804250415255) (lf 738665108095582216) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056315) (lf 115462277578826) (lf 2056315) (lf 2056315))) (node (node (lf 963870386419859607) (lf 1144003926019784732) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228309023) (lf 8043744272225569259548) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967331868874) (lf 8781541968785162420236) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3227907))) (node (node (node (lf 1122437) (lf 3326259) (lf 1122437) (lf 1122437)) (node (lf 25841275035655) (lf 102266662314036) (lf 25841275035655) (lf 25841275035655)) (node (lf 8634058123378647646346) (lf 10805673996) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16644964552) (lf 7453232285785140805654) (lf 16644964552) (lf 16644964552))) (node (node (lf 42334217805837) (lf 3457393) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384938639) (lf 963883583041880142) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 13288611910) (lf 14027432081) (lf 14027432081)) (node (lf 8389566549) (lf 111061680865316) (lf 8389566549) (lf 8389566549))) (node (node (lf 188435) (lf 1144003925214478352) (lf 188435) (lf 188435)) (node (lf 1107989974220062870) (lf 837764098354937872) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798001593970114710) (lf 9224119709167897591816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372081034555501134010) (lf 9002920943954426413126) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 50029859659787) (lf 954852741804097566) (lf 50029859659787) (lf 50029859659787)) (node (lf 516157) (lf 1144016570537721886) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 738668406630465550) (lf 14832804045) (lf 14832804045)) (lf 3244301))) (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218129416) (lf 927841589735833654) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535523106831) (lf 1157536164438687758) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554573144236) (lf 7748542320551616135190) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 7527046286980976582794) (lf 3219847) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703057) (lf 1144030864524427348) (lf 7583703057) (lf 7583703057)) (node (lf 8929206034056095482002) (lf 16778272890) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440148023) (lf 9076743930354720194596) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14295670937) (lf 981874339165716504) (lf 14295670937) (lf 14295670937)) (node (lf 12416622761) (lf 7895918115857467949080) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 6124958620587021942796) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 9076897078030818508882) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 102265857007656) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 981886985025830958) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 91268994875406) (lf 6375989279) (lf 6375989279)) (lf 3293463))) (node (node (node (lf 110512261177481) (lf 3539279) (lf 110512261177481) (lf 110512261177481)) (node (lf 163830319906826) (lf 119859251011674) (lf 163830319906826) (lf 163830319906826)) (node (lf 131405532717255) (lf 1157560354231730198) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 11140382746) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113810124972175) (lf 3473791) (lf 113810124972175) (lf 113810124972175)) (node (lf 20535754770) (lf 1117024659922944112) (lf 20535754770) (lf 20535754770)) (node (lf 65426915254343) (lf 5534662808028219293704) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050661371822262) (lf 9002920926362240368678) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 47832447049751) (lf 900809546141335580) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 9150296715071022415900) (lf 8389107765) (lf 8389107765)) (node (lf 50033349713947) (lf 1107962482066145292) (lf 50033349713947) (lf 50033349713947)) (lf 9445881521099734106302)) (node (node (lf 8191210140627843072142) (lf 102266125443116) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1468220762355195910) (lf 9371846809433940754486) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 761889) (lf 8781541969884674048014) (lf 761889) (lf 761889)) (lf 3359007)))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 1597573) (lf 1597573)) (node (lf 3020201989) (lf 927837191689322542) (lf 3020201989) (lf 3020201989)) (node (lf 50033081294923) (lf 1144052856300486780) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990891) (lf 1107967979624284182) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3473761) (lf 13624270987) (lf 13624270987)) (node (lf 3288719375) (lf 927853684363739212) (lf 3288719375) (lf 3288719375)) (node (lf 5436448841) (lf 11141390374) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 1071972167417741338) (lf 16846332147) (lf 16846332147))) (node (node (lf 97316511015049) (lf 927831143100301328) (lf 97316511015049) (lf 97316511015049)) (node (lf 93696104730989123407757334) (lf 7822122127965194256400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 90169080578056) (lf 135804116164807) (lf 135804116164807)) (node (lf 207816154374234) (lf 137452510462026) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 84628054252200188107210760) (lf 878296495940796446) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8523341855) (lf 7527046288075924013086) (lf 8523341855) (lf 8523341855)) (node (lf 8389369947) (lf 8781596011980690964492) (lf 8389369947) (lf 8389369947)) (lf 3293443))) (node (node (node (lf 1351813) (lf 3375425) (lf 1351813) (lf 1351813)) (node (lf 1324083581899038726) (lf 963869287243235380) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12249052440094493458444) (lf 1125988426924900364) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1958123) (lf 9076545764274534137878) (lf 1958123) (lf 1958123))) (node (node (lf 95117487743115) (lf 3211639) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071953480082833550) (lf 1117005968225271886) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8855378520966094717072) (lf 14094180434) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104933028083) (lf 137449960325156) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 679955) (lf 878288798956634136) (lf 679955) (lf 679955)) (node (lf 3825655833) (lf 8043744265628499492880) (lf 3825655833) (lf 3825655833)) (node (lf 8120901719) (lf 130851011411976) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 9002956972751445442630) (lf 2072701) (lf 2072701))) (node (node (lf 10404368998033136959498) (lf 981874339568369694) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 466977) (lf 918836590108311596) (lf 466977) (lf 466977)) (node (lf 14832738461) (lf 909805195020681230) (lf 14832738461) (lf 14832738461)) (lf 3244303))) (node (node (node (lf 40134925950981) (lf 3195211) (lf 40134925950981) (lf 40134925950981)) (node (lf 11879653543) (lf 963877534855512118) (lf 11879653543) (lf 11879653543)) (node (lf 61028197556239) (lf 747680010172940310) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 9076743922658138800150) (lf 1957999) (lf 1957999))) (node (node (lf 25840603766799) (lf 3342715) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686383) (lf 1080981571400237142) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230546) (lf 945864778902454305) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684412239320891446) (lf 108862791794726) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 954848893111255172) (lf 1134996726496591896) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16711622825) (lf 9371765728147973521432) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 8781289767206029213708) (lf 14564270233) (lf 14564270233)) (lf 115457138711704186097745982)) (node (node (lf 52228882882575) (lf 918841537642201128) (lf 52228882882575) (lf 52228882882575)) (node (lf 1450145) (lf 9371900848231422787630) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 8781397854696597929998) (lf 17114587355) (lf 17114587355)) (lf 3490073))) (node (node (node (lf 900812294115631236) (lf 3293523) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 19998818314) (lf 138550948683900) (lf 19998818314) (lf 19998818314)) (node (lf 131405532717199) (lf 1318938) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080995317913600174) (lf 1071947978161569818) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 113811198828687) (lf 878285499884830736) (lf 113811198828687) (lf 113811198828687)) (node (lf 7852236853) (lf 1135043456478969976) (lf 7852236853) (lf 7852236853)) (node (lf 47834326425623) (lf 7305550239107557474312) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 9224317884044176670758) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279848181766) (lf 927831143905607708) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685107381) (lf 837768497206820892) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 8781388846397831544844) (lf 121510733439179) (lf 121510733439179)) (lf 2105473)) (node (node (lf 270361) (lf 963864889196724268) (lf 270361) (lf 270361)) (node (lf 113263121064130) (lf 9150548930943806783542) (lf 113263121064130) (lf 113263121064130)) (node (lf 106390194915959185433296928) (lf 9076707889463073259534) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490079)))) (node (node (node (node (lf 1335443) (lf 3359023) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 963877534318641198) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 10805641224) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990819) (lf 7305649325995941199894) (lf 1990819) (lf 1990819))) (node (node (lf 15944059559941) (lf 3211631) (lf 15944059559941) (lf 15944059559941)) (node (lf 4228243471) (lf 1080976071694614604) (lf 4228243471) (lf 4228243471)) (node (lf 5436416017) (lf 909818389160312865) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 1126035154961088538) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697043081) (lf 963859940119330832) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505322663) (lf 6198817656675055681552) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 8781388844198808289288) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067229403) (lf 137453047332946) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 14563877015) (lf 819744752982736926) (lf 14563877015) (lf 14563877015)) (node (lf 17114325179) (lf 837769596852682782) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 6124994650483552600078) (lf 6241820701) (lf 6241820701)) (lf 3416479))) (node (node (node (lf 4764803079) (lf 3506497) (lf 4764803079) (lf 4764803079)) (node (lf 95668787273890) (lf 1116991674574110772) (lf 95668787273890) (lf 95668787273890)) (node (lf 14832738507) (lf 141296773840910) (lf 14832738507) (lf 14832738507)) (node (lf 16040943819) (lf 115458787917846) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293082253) (lf 3342711) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719401) (lf 963886879429279828) (lf 3288719401) (lf 3288719401)) (node (lf 1522266157712302098) (lf 17248927854) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 139104664330421) (lf 9076689887159191650340) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10537345171) (lf 819744752580083736) (lf 10537345171) (lf 10537345171)) (node (lf 8120639541) (lf 7526974227183351070744) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 7453376393276635529224) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 9224480031222948347974) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 51131384569883) (lf 1116999920575774750) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564861) (lf 837769597926424622) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 1107963581577773070) (lf 6376087639) (lf 6376087639)) (lf 3408145))) (node (node (node (lf 40134926082057) (lf 3342667) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653541) (lf 1116992774085738550) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929432590) (lf 10067386390) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 9076897045045469675542) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863667727) (lf 3441021) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879653521) (lf 1144031964036055126) (lf 11879653521) (lf 11879653521)) (node (lf 14832804051) (lf 1071967769371164705) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672215) (lf 134151559610406) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 954862087519273092) (lf 774708756574732316) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 137451705696443) (lf 6346391615862070296604) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626206978131) (lf 7453160222693544607756) (lf 67626206978131) (lf 67626206978131)) (lf 140204578889919)) (node (node (lf 105014031999119) (lf 963862690173468712) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 9298140893534214635566) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 108861181181966) (lf 14967038111) (lf 14967038111)) (lf 3293467))) (node (node (node (lf 1006739467) (lf 3424597) (lf 1006739467) (lf 1006739467)) (node (lf 4094009381) (lf 927851485340483656) (lf 4094009381) (lf 4094009381)) (node (lf 131406606491791) (lf 111055640731674) (lf 131406606491791) (lf 131406606491791)) (node (lf 1657395039200723024) (lf 13556596762) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 927837191354318991) (lf 878288798419763216) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443187381) (lf 5756068777307456864272) (lf 16443187381) (lf 16443187381)) (node (lf 65426780905495) (lf 6051207670890045292552) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130805) (lf 9076897053841562697766) (lf 16712130805) (lf 16712130805))) (node (node (lf 118208171548823) (lf 963859940924637212) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058221) (lf 1080966175620202524) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 108861046964236) (lf 138003676356819) (lf 138003676356819)) (lf 1056881)) (node (node (lf 1319065) (lf 1080958479508570156) (lf 1319065) (lf 1319065)) (node (lf 48933166964745) (lf 9372062982216054931510) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105567) (lf 9076743918260092289038) (lf 2105567) (lf 2105567)) (lf 3211559))))) (node (node (node (node (node (lf 90119) (lf 3375401) (lf 90119) (lf 90119)) (node (lf 29140078370853) (lf 819750800632234030) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270279) (lf 1144027567533047886) (lf 14564270279) (lf 14564270279)) (node (lf 1810593) (lf 9224480000436622770190) (lf 1810593) (lf 1810593))) (node (node (lf 122891) (lf 3473751) (lf 122891) (lf 122891)) (node (lf 11879686285) (lf 981894680869027912) (lf 11879686285) (lf 11879686285)) (node (lf 8781650092566125265038) (lf 11006148641) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194289) (lf 16778215450) (lf 16175194289) (lf 16175194289))) (node (node (lf 82208726765350394861289480) (lf 783715955024183312) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1499191) (lf 7895891089861657165840) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 8781325793804024987656) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114361) (lf 134153707094086) (lf 16712114361) (lf 16712114361))) (node (node (lf 819742003801809042) (lf 1116982328255512604) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091037) (lf 7822338307344378200092) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967399051474) (lf 135249326424076) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3227955) (lf 2483101701) (lf 2483101701)) (node (lf 810742502000967812) (lf 1135002774548742190) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8634058124478226456770) (lf 88520081489932) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712081577) (lf 9224110709665224228886) (lf 16712081577) (lf 16712081577))) (node (node (lf 24740957888517) (lf 3375473) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403519221903) (lf 954876381639639118) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448465) (lf 1157560355305472038) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 9076545771971115532324) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252833928) (lf 1116982327450206224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974287310998) (lf 837756401773428752) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076798002144061571222) (lf 7453232278088559411208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138005018534075) (lf 137455329034356) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 14563877001) (lf 918823944785068062) (lf 14563877001) (lf 14563877001)) (node (lf 17114325167) (lf 1080966175754420254) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 8781325797102559870990) (lf 14832853197) (lf 14832853197)) (lf 3424519))) (node (node (node (lf 4764917767) (lf 3260743) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174565) (lf 900827140072210486) (lf 31338833174565) (lf 31338833174565)) (node (lf 990906280989769868) (lf 891790796242821134) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16174915757) (lf 7453376400973216923670) (lf 16174915757) (lf 16174915757))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583703085) (lf 1117009266760155220) (lf 7583703085) (lf 7583703085)) (node (lf 8043744303020015894674) (lf 16509837430) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 9076707901557701165092) (lf 2023543) (lf 2023543))) (node (node (lf 12147990681) (lf 954852741401444376) (lf 12147990681) (lf 12147990681)) (node (lf 12416639145) (lf 6420178589958019465240) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 8781596009781667708936) (lf 14564384969) (lf 14564384969)) (node (lf 16980598973) (lf 9224480033421971603530) (lf 16980598973) (lf 16980598973))) (node (node (lf 14832345229) (lf 783718705078321192) (lf 14832345229) (lf 14832345229)) (node (lf 1548473) (lf 9150404811357684154414) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 8781388847497343172622) (lf 8523604055) (lf 8523604055)) (lf 3211543))) (node (node (node (lf 110510650499205) (lf 3359055) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416524425) (lf 113262181245006) (lf 12416524425) (lf 12416524425)) (node (lf 114912858267791) (lf 1157540563022135318) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735759) (lf 945846087204503578) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 96216999387275) (lf 3383707) (lf 96216999387275) (lf 96216999387275)) (node (lf 20535754804) (lf 1117012567442522202) (lf 20535754804) (lf 20535754804)) (node (lf 1761367) (lf 76974940848136) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 9076689888258703278118) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836371475) (lf 878301993364799516) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548349) (lf 7600770212876601507868) (lf 1548349) (lf 1548349)) (node (lf 52232909840411) (lf 891789696731136012) (lf 52232909840411) (lf 52232909840411)) (lf 140204310388927)) (node (node (lf 999887088878010510) (lf 783720904101576748) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 43435608825863) (lf 981886985428484148) (lf 43435608825863) (lf 43435608825863)) (node (lf 778321) (lf 135249460641806) (lf 778321) (lf 778321)) (lf 3473693)))) (node (node (node (node (lf 1138821) (lf 3522857) (lf 1138821) (lf 1138821)) (node (lf 3557105701) (lf 900827139535339566) (lf 3557105701) (lf 3557105701)) (node (lf 14564270217) (lf 1135026965348057178) (lf 14564270217) (lf 14564270217)) (node (lf 2105553) (lf 891795194289274902) (lf 2105553) (lf 2105553))) (node (node (lf 614411) (lf 3375457) (lf 614411) (lf 614411)) (node (lf 846773498580074636) (lf 1135017070347386952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465225) (lf 909817289648668705) (lf 5436465225) (lf 5436465225)) (node (lf 1974449) (lf 1126008766681628698) (lf 1974449) (lf 1974449))) (node (node (lf 82209907429036952849055752) (lf 102265521307664) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7986405415) (lf 837755302261784592) (lf 7986405415) (lf 7986405415)) (node (lf 122609976631495) (lf 747672307484540936) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979483) (lf 130855440597066) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 963870386419851410) (lf 756694358199435294) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341879) (lf 6346436652957855711262) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 7748542315054057996300) (lf 1810525) (lf 1810525)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 3424565) (lf 11074084997) (lf 11074084997)) (node (lf 30239321546759) (lf 900818892459933748) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634058124478159274122) (lf 17248124940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16644964520) (lf 7748380190965030502422) (lf 16644964520) (lf 16644964520))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131404458745999) (lf 981897979403911246) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948553) (lf 17248600134) (lf 16174948553) (lf 16174948553)) (node (lf 8389566517) (lf 115459727441956) (lf 8389566517) (lf 8389566517))) (node (node (lf 5570224147) (lf 734172511369134104) (lf 5570224147) (lf 5570224147)) (node (lf 1515577) (lf 9371765723749927010320) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 108860778528776) (lf 1777753) (lf 1777753)) (node (lf 9372081034554964132026) (lf 9076707920249398837318) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10404098780955983101962) (lf 954870333990141982) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 516145) (lf 9371765736944066543656) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 747675606019424270) (lf 16980353237) (lf 16980353237)) (lf 3260685))) (node (node (node (lf 22541666164743) (lf 3457353) (lf 22541666164743) (lf 22541666164743)) (node (lf 92919941079177) (lf 927848737836482614) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028331806735) (lf 1071934784021995534) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957100478636) (lf 9076707893861119770646) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 7527046286980775231620) (lf 3244411) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 981902377450422358) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 17249026170) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 9224317882944665042980) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295670941) (lf 981891931351760920) (lf 14295670941) (lf 14295670941)) (node (lf 12416622745) (lf 7895981166252251250712) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 78074720927756) (lf 16711885013) (lf 16711885013)) (node (lf 69827243729007) (lf 9224480037820018114642) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 17044242358287) (lf 900812295390167080) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 1144016571611463726) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 7305658328797149446158) (lf 8523603999) (lf 8523603999)) (lf 3408153))) (node (node (node (lf 110512261243017) (lf 3195219) (lf 110512261243017) (lf 110512261243017)) (node (lf 19998818348) (lf 119859855179866) (lf 19998818348) (lf 19998818348)) (node (lf 113813078204559) (lf 1157562553255018518) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773255855) (lf 891803990382395418) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113811198713999) (lf 3506559) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 1135039058432458864) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 6051171642093026263048) (lf 65426915254295) (lf 65426915254295)) (node (lf 1117028513516011702) (lf 9224281855247157641254) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 84022336846697872777953286) (lf 900827138327379996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094009373) (lf 9371657643955939688476) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694811) (lf 90169349013516) (lf 67626072694811) (lf 67626072694811)) (lf 9445881521099733975230)) (node (node (lf 1318945) (lf 900827139401121836) (lf 1318945) (lf 1318945)) (node (lf 1468220762757849094) (lf 7896161326730020814902) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 729169) (lf 9076689875064563744782) (lf 729169) (lf 729169)) (lf 3408159)))) (node (node (node (node (lf 1204363) (lf 3309867) (lf 1204363) (lf 1204363)) (node (lf 3557072901) (lf 927848737299611694) (lf 3557072901) (lf 3557072901)) (node (lf 1486230763086635018) (lf 9298122893429356281928) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1925315) (lf 1125982378402201622) (lf 1925315) (lf 1925315))) (node (node (lf 111060205011083) (lf 3490145) (lf 111060205011083) (lf 111060205011083)) (node (lf 4228243495) (lf 963882483530252364) (lf 4228243495) (lf 4228243495)) (node (lf 7583965261) (lf 11141128230) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 1108000964973576218) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059465) (lf 927848735286345744) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669479) (lf 7895909104260166680592) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 7305649318299359805448) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204713140467) (lf 130855977467986) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10330573028833030774792) (lf 783715955963707422) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325111) (lf 7600833264370896437278) (lf 12819325111) (lf 12819325111)) (node (lf 6241869853) (lf 9224317869750525509644) (lf 6241869853) (lf 6241869853)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1006706695) (lf 1006706695)) (node (lf 1324087979945549830) (lf 981883685752750132) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1495245659191222284) (lf 675618011645919246) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 2056427) (lf 9224119716864478986262) (lf 2056427) (lf 2056427))) (node (node (lf 112709673787531) (lf 3252619) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176731410574) (lf 1135020366734786638) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1728595) (lf 17248698450) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 7453376408669798318116) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237139) (lf 756694357796782104) (lf 1237139) (lf 1237139)) (node (lf 8120639543) (lf 5829873772398985314328) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 134149546344456) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025499227619420) (lf 9076743949046417866822) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1286173) (lf 981891931754414110) (lf 1286173) (lf 1286173)) (node (lf 1056825) (lf 981886984891613228) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 945833992576516110) (lf 16980353181) (lf 16980353181)) (lf 3260687))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335497) (lf 981884785264377910) (lf 101716168335497) (lf 101716168335497)) (node (lf 52232104501263) (lf 1157516373765963798) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826572574799) (lf 9224317875248083648534) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43432789811215) (lf 3375485) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686313) (lf 1117010366271782998) (lf 11879686313) (lf 11879686313)) (node (lf 1531287651155116117) (lf 1157555959406379078) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1684415537855774774) (lf 111061815083046) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 954862087519273106) (lf 734173611149213724) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711622809) (lf 981886983549435928) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 9002650696090946486284) (lf 16711884953) (lf 16711884953)) (lf 115457138711701987074490430)) (node (node (lf 86441664234464075638292494) (lf 927833893154439208) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105521) (lf 9150548926545760272430) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 9002758783581515202574) (lf 14967070879) (lf 14967070879)) (lf 3522841))) (node (node (node (lf 900812294652502148) (lf 3342675) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1417261) (lf 138551552852092) (lf 1417261) (lf 1417261)) (node (lf 131406606491847) (lf 1056794) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144046262788145326) (lf 1107976775717404698) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 783713206245908618) (lf 734172510832263184) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7852171301) (lf 1144050655733727352) (lf 7852171301) (lf 7852171301)) (node (lf 65426781003799) (lf 7453124191697502322696) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950812216) (lf 9003083055948826001446) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84023517546408279781031942) (lf 927848736091652124) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685107373) (lf 9371765730346996776988) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139091) (lf 91268860657676) (lf 138003542139091) (lf 138003542139091)) (lf 1056895)) (node (node (lf 270353) (lf 963877534184423468) (lf 270353) (lf 270353)) (node (lf 117661167575234) (lf 9371909859828724056118) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827037) (lf 9224281842053018107918) (lf 1827037) (lf 1827037)) (lf 3522847)))) (node (node (node (node (lf 1597587) (lf 3457327) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 981880387217866798) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 113813212455051) (lf 1071945231127920648) (lf 113813212455051) (lf 113813212455051)) (node (lf 1597603) (lf 7453223278585886048278) (lf 1597603) (lf 1597603))) (node (node (lf 42332338626565) (lf 3244399) (lf 42332338626565) (lf 42332338626565)) (node (lf 7449468943) (lf 1117004868713644108) (lf 7449468943) (lf 7449468943)) (node (lf 7583965201) (lf 1157540564095877158) (lf 7583965201) (lf 7583965201)) (node (lf 1126035163149394130) (lf 91270471270436) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 114910844559497) (lf 963877532305375248) (lf 114910844559497) (lf 114910844559497)) (node (lf 135802505322647) (lf 6346391609265000529936) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 9076536749378697986056) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105067032763) (lf 134156391448686) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 101715094462601) (lf 102265521422366) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 7527091324072197799966) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 82472901722126) (lf 8389369933) (lf 8389369933)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 3522881) (lf 1543626759) (lf 1543626759)) (node (lf 100066833784994) (lf 1135006073083625524) (lf 100066833784994) (lf 100066833784994)) (node (lf 121509793849485) (lf 738668406630522894) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250187) (lf 130851950936086) (lf 16846250187) (lf 16846250187))) (node (node (lf 112710479126669) (lf 3375481) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719377) (lf 963886881576763476) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157846519826) (lf 16375881844) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1135043461982863572) (lf 9224263839749136498724) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12147957907) (lf 102265521373208) (lf 12147957907) (lf 12147957907)) (node (lf 3825541145) (lf 7600761203478323494936) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 7748524298456525225992) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498824769596) (lf 8781596046065551425610) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10478164998020239958042) (lf 1134996726899245086) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564857) (lf 7600878309163263246382) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 1125977980355690510) (lf 6376087631) (lf 6376087631)) (lf 3440913))) (node (node (node (lf 79791760605864921497911300) (lf 3391821) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 1135007172595253302) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858300615) (lf 17248206870) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740367253550) (lf 9224480004834669281302) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 81604190059559036492267526) (lf 3473789) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16174686377) (lf 1144031966183538774) (lf 16174686377) (lf 16174686377)) (node (lf 16443416787) (lf 1157555959674814538) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672183) (lf 135251071254566) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1237015) (lf 783715955829489692) (lf 1237015) (lf 1237015)) (node (lf 137451705696443) (lf 6420178592157042720796) (lf 137451705696443) (lf 137451705696443)) (node (lf 51133398278171) (lf 9076473701182937939980) (lf 51133398278171) (lf 51133398278171)) (lf 140204578824415)) (node (node (lf 122606218043535) (lf 981891932425502760) (lf 122606218043535) (lf 122606218043535)) (node (lf 1663171) (lf 9150666020136072118318) (lf 1663171) (lf 1663171)) (node (lf 17114587343) (lf 111060204470286) (lf 17114587343) (lf 17114587343)) (lf 3326235))) (node (node (node (lf 1812045835) (lf 3473749) (lf 1812045835) (lf 1812045835)) (node (lf 3020201997) (lf 954873083104755784) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092566125297862) (lf 111061479538714) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323012656) (lf 14093533210) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 927837191354310794) (lf 756694357259911184) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685058213) (lf 5829855753602429288464) (lf 12685058213) (lf 12685058213)) (node (lf 103367511432038939215151126) (lf 6124994647185017716744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554777) (lf 9224471006431507546150) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118209782161559) (lf 963877533110681628) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058205) (lf 1116994972639232028) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356811) (lf 111060070252556) (lf 138003676356811) (lf 138003676356811)) (lf 2105599)) (node (node (lf 1319057) (lf 1116987276527599660) (lf 1319057) (lf 1319057)) (node (lf 12101460473106039095304) (lf 9372080996614564446262) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1826977) (lf 9224317870850037137422) (lf 1826977) (lf 1826977)) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p38742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a021d9d0790f021dfc3c18bfd17fe182c30283b30d421a942728bf28f4715c466d43b38efe1e0c5fe878517f21e045ff87750c1e0f641eb8be516ee07cc2d1837321021cfc1d98341068623644708baf16aa1e743d188a90fd21a040e1849b093e02645f68b2f00de049a5f2c7850f0241cc325864d0efe1e0c5fe8bf90eea420c37d88c1118623243ce879f0f46236445587d517ca2d540fa8197009a41ec5979087859a127c3404be58f021dfc5ff87750292051c5f98be50b3642161b6873ea1070d0c19e8b55028e2f92840c3730b461bec39f907f918241f646d88d8a0f7183c1ec83d70182049a83cd0790f061e143175079a0f21a5c7d150798efe1e143c090730c9a0f4c83c901f17c941e63bf878317fa1e045ff86a7198141de46288dca0eb1e143c0860f0c0a0f5c1e6828f088e194a839c6370efe0f341e2835d17d53efe2d18373037e2fee3f487a311c21cfa465c089082d21ce09a8fbe8ff71e143c086350c951ea625f8787801a21cc450879080c3003403087a90f0d017e02f87fb0f53232c3d44805900a2fec1f650718a2e0fe2837c56b097941b63c1878106061b02835c77f0bbe184a834c5ab0395419e1cd81eaa0cb0b5c10d8268a0c72dcc1b88b80a0c340f441c43f987ba0fe282fc4a90821417681d81c2a0b70f142fe81eaa0b30f1c80950378bea40dc26b50558bea41543a950578bea3fdc82ac8e5111d3f9e0fd8fe6a0a70f842924fe78b563f9a828c39f05a208ec158504f83f60de41cb83daa07f0e7c81f504da08e16127aac3cf077e3d525a3c0d901ae2d1a825c6950c4141261ba835a9fcf174c3094b5185323f9a5a5cb4b01aa2d42823c4c709921a742c45031a0620eea822c201040609a20f3c1f903cd410e34c86eaa0831e9444d503f84760c8a81ec79f118540ee2fa87e311b6224281cc1fb0b6a03140e55037912221ee46d887a912f1e8c44b85f4a06b17e4240486591322192819c3310d9e0eec7fb9031906a239647388e4a05f10742c247c7919a1f1a816c2692057080c12050299d9e15b47645027836a21c43ecc8b70fb132366468c8907b5409631b8650a0470b5c1be821b051d20be462882ea0431a64310501f843640761be8304a0370d340a9501986fa0b5c1ed41e583f2079280bc6370c4140562eb8584a0270e5c1ad50118c761882807c7db201b228440a500b8aa2401a804c4171f1a09ca0d4c1fd0aaa06a2803c1fd0351401642b8870a007223446950019ffa21127ffc3df1afd20de1b988369ffb22dc3da47578eee171c3ab4ffb8eb21bca3c7c7b50f1e1ffc11a43f387ba0fca7fcc7770b961d5a7fbc7770ead20de3bc85a30776070c41b8ff591b61f8a7f9c77d0cfe3fc61dd88ad115e20ea3c9c005000606d43ed879310b2106a7f7c8db11513fb643888cf916e233a440c8e711013fae453886791ce219a7f4cf8d1f253f9e7ef8fe59f2e20423e5c8a10f951ff63fe83ea909322344244fe388363f867c682749fbf021c14c82749faf3e6c3ec479b8f3620627e8c8170f2f00343cac7970f293f0620d8f8d1ee93e067c083ea9f631e6c4024f6d900a0fbc5fdc79b10951e2e5fd863b0f021dfc1e683c50f161a647e047b3919a1eca7aecfb10471336628b818e8f172fec31d87850efe19c41e28bfb0c761e043bf83cd0f163f42624c0490f0a1e0c316862f07f6090c1f582350ffb212444688028f1711245fd8fd70b0211d4236878b1992012431d87850f061dfc1878673052208e4401879710923db41f5478b9eba1e143c18cd918920c3c0208fcb104a1e2c31787fd048608da7ebc3c517f618ec3c0877f0c0a17f41e68fd70b093f7601a80209fb7210c3c5885508353f6625f8fd39fa60fba7ebc69d1f813f563c2877f0ce13f4e42188cd10dd3f461ad872e90af22dc42b4bfb8f021dfc31b8bfb1f1e1cba7e7ccc11f9b188c6464fcb861e0bb27e2c30f09e63efa7dbc6a70d4a3ed61758fbb097921d64468874985f22844394bfb9f6e18dc7da86950d3232dc66086050bfa16147ae8fc504520f141e983250ab22fec3c98815185e32f27e4c049046d30be3c287810c961934220827718f230bc03f8fc7853609c25fdc7830f0220a443982e917f612f27e2c30f19913f0e09b80209f6b18dc7da4fc186b61cb27aec1351eb93efe25f8fbd85da3eee43a888d10553ee602082a104713ede31b869d1f6b1e043bf8f8f0e592fee35586b117f53ece11b8fb18ffa1e2c41282ec9f5f00d40ad4fad904a233402287fd046d3eae7b288249f530c3463647f991961fe27d3c14300413e9617b82ea9f471e0c3c084df0d7d3e8645088289f3f10647cec00d10ae3e6e45b878c9f33044404880fa9f2f3d9411a4f958d9e2f8a7c9c08f08313e467c5841a9f1f0f341e2835a9f1b205c7c5c88d10b53e26046841a9f0f11447c2c41b1f070fbc7c0cf7110a93dfe3c1877f0a2a1baa7bec60f0bfa04ec28b84c907f2062c0c7848501e6052c0104f7b8056186430b8f79812200827bbcf6704e93dd604582749ee7205c13a4f71919a210a409c8b710253dbe28b84cc9edb0fec3164f6b85363d847b4c2391ecf20447b2c8cd0ff93d8e22883ee9ec3022c14d82749ebf04cc25f4f5d826232127adc04904713d6609a812d193e0c846334f5787ae0f147aac20305613d4e24d82cb0cfd) (ReplayFast.packedGroup 6 0x127c2fa8895115e22b4843481b8f0a1e0c307860b0c5a206c20850eb8e9e3322874c69d0c41400e0218f8490b71c54801885a989b32042288c4c8f231e4400650e782060382872cf711049438e2b784bca13715bc25f47b9911a1ee2654c4fd07dd31be2b78f5e97ab31bc654478d8f1a0032443c86b115e221a45cc6a517a9211e1f786d5108e228445c48d191422342642c02102960622640cc851902335a66fc2992135334e1f78f711021321622a845919a532062298cde8f4732043d18c84990315bc2b58c80908b0fbc330889f10891ff602487fd1eb5227e45b889e9f3b3e7420d50e18e9e1c5286fc08d21bb15c420d50db84721e560068795100531be1868c6ea1a3012486846638e9e22dc44f8662a1b309fc1394fc1811e3f0286ac4f518af011c4664bfda1aa315c1888bfca1af1c547f684be9033206438a883311a923361f78843801a210c4668788a1ab0c3c5fe4bd9861e3d725ebc74f0cc52f0e3c1877f17ae2f6436586c917852f663bf878317ae0ecc3668bd8a1a72154331889d919a2272868cf6d0471433e27383eea013023c8044b7396e6028c5964fe99fd209ca856c65d0cb642b27cdc1330979305609581cf007e1ed6071800d1f361ed23ebcc150fad433616c8122a197198420b8f8b114543262ea87729f2b176c2914bd7978e3e545eb50c79ece09ba862c4b305c20492861c4a90b4e184a33fc77d0cfd4306258812282bb0dcc39e415782ba00440ab50b58a8e17642518612a16718d433c508d8c4a189c03a505b892a10da7ebc1f1091a03743e0c5f50f82076a7dfc53702c6064a112c0350449070e0fb80a30b42070a7c7c1f306de02840e14f7f8ef2166c358873e9edf00347eb81ae987b1a5c1f0813909be132a614c69b1efd30564208852980f183c305841097f722c43e1c8990f852e0e166849f02152cbe09b818891b3051435f47e98f021dfc1e683c506b630523d2c1f306e6168c5fd908c898707cc7df442183ea0d0c2a18193212e1bea20fc8990fd10876349862082a33e3c10e4145828a054401043d997062eb40d58c1084830f74310421d8c0a107c1ee87830f021dfc2fe82410f4a16242c3869714f2108436086bf0986008410e83d921691e963c0877f0d2a18dc3964421879a0f5c14788d907b3108483d42418c0a0f341ec81cb0efe183c1eb83c50f4a3044120812320b62ccc5d681ab185230f405180d701aa2cbc60390bf056e11b48594241883e09041ee846f0c7210ba3fbc3dd02761a5c7b747a58efe2e0a211c7a50fed107e20f80950481107e3c28781083e025c85a84230c993fc67f88680883f0f5c1e6828f17da0f341eb83c506b6025c31c87850f02192c20f8fd5056e424c85fc77f179d09063078605088e0902397c6370e5d42ee46e879f8f3e42ea85ec28f0c9942ee43e84d4a0ff0dcc2d1873b20fe1bda85cc8dd216f1e7c43e84d6a16b1e143c08652a167183c3028446a1630dcc2d190af83e6070a856c77f0f0a0f341e2835b182542ae19e81f30a86064a405c8af10151f8e0fa87e2a1530eec0ca88390fa323143e850a790720eea852c47b214718d433850a18c6a19ca830d0610775427e0fa8197021e42763e888c50f7d426e14f8ca29063239c418509983e606ac2e1903ba076070284bc8c90fab22643ea509585821a02849ccbd05363262848c0950041423e0bf9006a11b0dcc0e1508b82721322842c6a7210942263c287830f021afc30a864ca0f71e143c0864ca0ef17d408587a111291f063f6888e8f431e843e0506d914e1fb647387ec97f341dc43e47e3832e1f8c0e14b778dae209445ac8cd1169090612087810f061e145bb86be8483090440d8bf89f53093c6024f7b8f061dfc7d44bf98f0a1e045bb8bf920f2137c12087850f02183c30585fd20da420c83d8527175e192c3fd863911b205147bd848507f1420e3c1877f0dd941ee5fc90790482066409b81870f0a1e041ec864b11b23dec82d50798f061dfc1e983c506460c943498fa98a421baa5fcc4df0f061dfc5fc86930dd61bb427383071f5141ce4008fa105d13ea63c287810c9618dc7d44bf98482206c26f860b0bfa0f4c1e28523064a0ecc5fc8fa38332317e09b818a97f3317c66440b5816a0082120cbf90f0a1e0c120862e98bf0c4462f424187a60f5c82283dd0f0a1e0c3c0860f0bfa0f341e28653175e192c3fd86370c7241941818615051e3e8c35f8031028a00840488485056e0fe412084e7060e3ea27f7c56b10e53ea665b8c79199e336e2b78872980b0804112414f829e1afa5ffc5f50df640f44494bfd9f52329a5fcc7850f06183c30584110c59206e3c2878304b618ba3e2c7a50f890a0e163837105061a047f7881a91870eec41c879f11861bea5fbc303006a089a5f9c60f07b20f5c036812697db1e143c182510c5d2f9618783b291b31e043c288d90ca52ebe3c287830f021b045bbc6150c951f8e3f188db0f9d2cbe3c087850c9618dc5974b558f4222b2597c77f079a0f141b08c0491b30f5c1e6828e9153231c427c8af109d203e42688c511551e763d2880e8eeb02e401043b3a0e61dfc3c18bfd0f0a2fe43c08bff0eea182c30285fd0c9a192c83c83b30bd617bc29a853b0a862fdc5f98b5509ca1a840a4814d16ee1b041b986930e7e149c46c81990f3a41ec4548b2f059a)) (q (ReplayFast.packedGroup 6 0x1e14316860f0bfa11fc7cc8c069903320466f489ba372226c8e34cdf99be31228e3c7830f0a18bc316860f0c161044131907491371e0c3c2862f0c5a46e430790a10bfa11fc6038263238e0a6c44d8caea38f206c64c489b8f061e1431783d707a608a462482691f32226a8e2c263082142f63c2878107ae0f3410086192179470e4098274a38318dc39551bf8c72024c220842aa37b21ac47651bb810209c28dcc6390f0a1e0c3c0860f0c160f5c1e6862d0c9a192c31784110882098c14751b781024102850c7850efe42828dac66f0ee546ce0e5837f02b146c62d88379039546be2d28588a35b152431651ab856a0adc168823ea3530e940f54c459886311430951a780760114680484390860faa8d2c3fb0c6144be098912ea3470e7c8d0c3490649467e1698126a33b00ec0228d02a3370a4487e519988a2105a7b4c0091ed1465e87282e8a32b088c8c9cc0504ee0bbc8a951918bbe11fa8bbc13522ed463e7e88272a31b0e6c1ad518b840218828c4c311025a0bb28c3c277221d46162249070a30707a407f5181860630128bfc37d059e0f6a8bec12d05d12fde1008bf6a2f73f44138517980761e5a8bbc30f05d145d6174882904e145ce1778c04a2e340f437d516f808a08da8b6c251047940c68188754a2d719d417080faa2d300cc7bc516789ce12ea8b2c263081618c283fc13120fd44de89b885ca2c740ac18382eca2c300f468a515f8a2e41c41fb84a307ee4514203857c81a33e843c840cd81a2003c066515d8d3a132c26485030af9456e095800ca2b30e7c15b50c98e621cb41d190c8a2af00ac03b515586961c2a8a9c27322a320a4175432d82624102194c32d077e0ca28a7c1311f95453609c84dd0995452e2ac84e722894526318862d06aa1c2a2bec5770afa184a8a3ced9053237828a2c69d0999450e12c823ca283401425e513f84aa08f289ec3870e6144ee01b8d9ea1e715b487951398f72205a89bc79b04e144d614f8270a26700f467f5099804e4262898c7c702ed44be187900ca25b1fd41dd512b8892073407f51298532010411c51279ed209c2892c04907d9448e435888ea2431524385511f806e348a88ec199223700b403b5119804e348a88bc325222b0d240c45113902609c2888c29904e1443e1218222a21b093c10f4f838086114c7c18416a2171f2c3c85109806e1e5a883c79710560ba2882c55702b1440e460907d0e75440602383eca1ff13cc27b8e1ca1fb0c1c81550fb883643e627390f788920fe287ac56d07ea0fdc22484e721e7106c8028fbea13300e43cb5095855a08f2842c29104e14206047856d1f7e21c44398813060e09d4148902a8f5b1a543a18730816300dc08180250f1a1eb40585047826a023c823507f85d609cc82ec2ef04ee089a7ebc3911fad3df60218f7ca0b7080482550478ada106c81fc2ed206720b442e50198e9a1b427dfc56d1ebd3df622983ee9953169c2c34c85871e40ca626c3e11ef92d2e09b8c84968f07cc82e48db8ef241fa462c779210122de2cb9098915f0d1c81f48a187c2411a44dc655189922660238ca885071de41414895968e2d2a41bc1f3106d10863bd8420912707d47df48918b32416a0aec77902b922363bd908490a31df484a4841869a406237dc77b0df51be63bd86f8838307cc0e041bf83e606fa3a9c7770ea51d563bb87548ea31ddc3a8410783ee041a084c1f702111bde3bd86f68e731de439c410f83ee043a085c1f7021519f63be867c8d031df4340419783ea065a0c9c1f5032506560fa81948e771de439d473f8ef21cfa39bc7790e6d1cf63bc873c9043210441047eb90821faa419c89910a11fd644c87f4801b20cc006482d906620b23efc8330fbd1f7644687dc8f9b22343e647b1911a1ec2435c8af10d5218e4578862903f22bc40f404b918a012a442c8c5110921f6462887c909b2314426488b91b6222a42fc8db10bd1f6e45087da8f5b22dc3d645f5913617d2447c8950be920f644985f4907722442fa47a7911e17d21ddc83d07751e6641d83ba80971e9c025400d8f3200323c4c7890019075e0f881d683b307c40ec410d83ee04320edc1f103b543263bf90c8a19b07fc86650c183fe4302112c20104493dfe1b68f7e970707dc5c150878efa421a7d4c02f1f51422e1f0908aa0d307ec834506783f2419a832c34d20c9407e1a6901e824f07fc093412183fe0482092c1ff0249048e0ff8122839707ec0e5442b87be10aa0f6c1f903d907a60fc81e889930f8426444c787c2131a7a9c77d1ea50fde1ee83f687eb0f741fa44cb87c2132a266c3e10999109e1ef8426885f0f7c217423d840608f2214c3df085110b61ef842c847f080c11f47738efe1dca385c7830e15088e1008222843f080410f422184020882113c201044d07ae0fc81ea8ee31dfc3b8476f8efe1dba3b6c77f0ed91dae3bf876a8e971e043a550c583fe431281cc383207120e612583bb107220264628808a0830bb44148272907f0eec2fa9041107d20d641a83baa1e30eec420883ea01b0bb413a8829a01a20a2877c47b07f13f16048811101951226279856b0912001c0048f858836401425f448989e615ac244800b1fb11226279856b1f09120e09a8fc4857312242fd8482856b0ad41e082b8982b021460a48e78d2e188240ec8e7103943b609a84ba915b) (q (ReplayFast.packedGroup 6 0x40ee2e8903a84bf00bc12f8c048fbf1f7c42e50a1855a40aa849c251047d42262b584bea10700bc886507b8bbe1dc283cc5df236941d62b58f84a0b7174c2ec84cca0ab16048a2504f84b608f281dc54718513f9e22a841a9fc70e840c285dd03d93f861d085e1057212140f684a3030a0fda7eec5e10bc619e27edc2d706ee0d927eac5710e293f3e1f884809f9b07fc0fe802f049e01c27e2c08700193ede326864f07023ed62d9874a9f2317740f34f7b8a8a3d662ec83da9eaf1d643754ce18b0210b266fc39b0bae07a266bc30d025a1e5411b4ccf812a18fc2164cc98dc24552660c63b209532f609d85190d36132265bc33d0d4e1bda657c5db195d32ce2ee8185074207a2657c3a30dd21dba653c2011fb9329617081269947151c2aa818a993f07140188152993314841fc4c818d0631e41d3867098f31a0c33a4c6d8b4e16b42654c698c02071c26e815b02aa0d3c8034c678c6a1114628c6830c9d313631e8093087e10aa071c03f0f661f1c07190f902ed05160a2917e989305148af4c45828a45722bec1450af930a60a290c2980f051485a4bfd828a3f9a420c1451081184e0a2904e87b705143094365828a0f6a1b1c363077a0d925f9c02b03422f7a5d0c1cf06222e825f8c559089210ba5f6c87509792e060d58b8084df461c1374be58b9e0e5482a4be3872a1d525f0c4c10b092f7e088807297bb0a448b14bdb852240325eac3430a861be45e9c67f16aa231a5d7c30d008a3d7246cc8cf0e25232e2b88fda913719fc5fd810c9037145c266414b8296062a3fdc5711f811e8e0158fc48f0b021c07047838e9e435a3c0d13901c51dfe22980431f02232a368c08d21e9054601781508c8307cc1b780ad20750f5e21185f4879b1d3c36843c5861e43421d9c08f1fc2182a0a8c24f044505160a8829107ae0f140a2881b05661dfc224881b195e312464c41458766054414883dd079a226c5f687fb08623f346598cc1011e051413b864104e2188482588170d2e333c7c587a31f2505163c2878302a20f341ee8bd30f020f5c1e2864d2112185431a86c1056e02440a247fb91362fb47e78bd302a20f5c1e287fb056e02443c087850c9618543c183cd07ba23645d74bd3876641d48e38bed11352f460478fe2979304d47da4bc1811e2f023bfc7850efe428a5e3c82d1f492f161219172978718d43104bc1a26e105a44dc1510f0a1dfc1eb83c50566429415843cd8f0a1dfc1eb83c50c32080c7ab82b308f619c21d9d1b90c7205441eb83c5079a226c7e683b29033073c07143cd8f0a1dfc236867087670ecc1e68cc08c0b206413a45fd864e08fa1e6c63917820f3434b870d178618142fe809519ad2f0e31c8fd502a20f5c1e282b6978305441eb83c5237211b423782b6876718e41ef87850f02330483d864b08820ecc667489b97da0aca1e6c6390f021e14325844120f60f7c1eb83cd23160a3a1d9c3d7079a416c1474151876618e40a8889b07ba1e143c086210c96110485e4bbf8542010411a4bbb805a00823c5ca290cae288a1d9cbbb07661e2c64c4bbb876618dc0a8889b11730f74101862087670ecc66747e9830207a21d9d0a1076632f2373d07d10750f4e8438bfb17050ece1d983d31991160e7c8881687a71b9c65943b38e1a0f341e2835d02a2226c850877f0d8e1d3c1e9902b07662ff42c18a7918990f4e38686050bfa0f4c1e283270b0604ec28b85890999160e38683cd078a0d743bf86050bfa160c3d18c108dcf0f4c0a8889b21060f147bd832304521dfc3c186eb09ce0c1c61490a10f0a1e040478fef19c23d64806904105da42b413b882b0ca63e2c307c4310c17023c20b415182a21e143c086150c9a192c30786050c16111c1458fcc8c17226c3f4823d0dce31443c287810c2a192c307860b0c0a17f42208bf3053e31123f4c6e72142424a0a8cc511982054434988b9177e33220a8cc510dce42b444d902b060e1a5c3c287810c2a192c45c8cb702a21104659904718f11b9e3738c510fd222e46608bed1f9922e634a869321d6333a3f4c6e7047a1e143c086150c9a1e0c3bf83cd078a1fa45f188b919821a541ae90be91731a84353901f17751b9e44d87830efe182c30286e70fd22f8c5e08c290d2622e25e0ccc90dce2efa45cccc109ca22e25dfcc9907a60f141928be48dcf31443c287830f02182c30283d3078a1b9c34a869d0d320c9464c8cc909ca33041878bc1178e1a945e446e79136183c30586050bfa0f4c1e28bbf060e41e4373832518520fe46678c99196e330409a8bc308de31140208f5c978732dc30285fd1966160c2b58bdc977f226c5df8bc30a422f146674bc38f061dfc5e186f119912f168758c50977f31443c087850c2a192c44d87830efe2fc461486930de22efc6338bd517a22f845e28bde97a32f543c287830f02195c5e88c0717a52f4632b87830c0a17f438786a317b62f4420e858298cf31a41868ca4978b1c3c6518c67061a327a5dfc7850f062f1432b8c07177d2fc65f8874f199d2fc65fe8ca718da01140968f5c97832fc432c8bc08dcf1b9c64085170d3d2fce04a846f01f62fcc1fa40b180fa02c266bc587085d328e09a8fb697bb04d43c1878117b63edc5ee4c8187a60f141934c51a14232f2603c3f10c59226e8dc91c7113642848dc8cd71036328c6408c510f06) (ReplayFast.packedGroup 6 0x2de437d88c1118e41f45aa908716fa190c5c085658b2a1cda19fc1f903f62d8c2e181ff161e20c41a185430ef607bc24c859317fd06ee0fc81fb019a2d8c2e181ff161e31d441881b916fe0d0c2a1877b05061a840f7856503762de424c8bfe837731d42b281f903f603345b185c303fe2c3c41881b916fe150c3bd82830d4207bc0dd88c1119241f444b849f16fa190c3238b8120c61cfa0ddcc75106206e45bf83430a8648bc14140cd98ea20c40dc8b7f0686150c3bd81ff03f207bc0d58597164e06ec5c080cd0ae215a419f8ba30c8622b45d3433f8932028c41d885f086903360fc81ff164e0a0c90386a103f61bec4638b55210e2e9c3218645019a2e8c5c980a5186906ee63a883103722dfc1a1854305061a8446241b98506481c63a81f903f606e419f81ab133e26843cc83d903762eac665433f98ea481c35081f903f607f44b4896b0f320f6491681f903f62d8c1ca85c303fe2c3c41881fd17022eac2ca873711ae237c4728b550ea61d543638655210e2df4313862515622dc20ddc1fd03f648b20dcc283240e31d40fc81fb14de29b43cc83d90372302c37e8bf4837307e45d281fb18ea0a0c9038a6f14da1e641ec85cf0eee48840ff8b3103fa2d5c5bd81ef059a127c84388b111661f0c0dc8bb10c56300402c8541021e06ec44b41b980ae0cfc08781b921e12fd60ff8b3103fa2d5c34186270c4a2ec4558c07900ae308c610874f183d1e662ff83c30ee21dbc351c63504390a0e1e883cb0c0e0f541e18ab10e9632fc3118bf5181e1a8c6068c8d197e0f2c3038ab10e962fd460786af0ef2188c63a81ff03de07ec0fe8b7b16ae2cc49108be706e61e641418bb08f330b2402b833f0f32202c126428383fe2cc40fd8b7b181e18ac313821b1802302c5db849d01420a0a5faccbf0c460f2c3038ab10e9631d430683d117021a8c5bf870b199631d42ff83d103f207ec1e583d507862eac1ec87710db218d4341864d0c963234308860723160a2c1ef844695632ac465f4bef811a15b490d4ab195620f44306870b0c46492c5fa869d17de32d25fac6370bfe0f0c8e24bef9562188c1e8860d0e16492c01a85ff03f6181c1e181fd096e13946628155026e149c1938c5b09ee0c445fa86a917dd471639987730402183430886210d060f7431791c50c59492e1e883cb07aa0f0c6465249861e290a558c3d107960f541e18ab1197e188c6464ab184022ac265cc4f524212ac684d87590d3231d40fc81fb0c22405c65c83df07ba32c48c88cab08a22ac2923c1f903fa00440c45245812610b2921c637248503f614880fca4871a0c310923d0e2e192a920c6830ce148fe3b7923d8c6a1a0c339523b8d361454266523988ea47fa91bc2cd0cfd48d65aa8680a4671d3c36b52318c72024c220842c97c704b43cb4bc184c6088a41fc6fd0c5d0f1627983c48fab115414f8bc08e7b41f439e41d38b9e2f8a0e8c1d1093e0b3441f83bb03761f0c3ea8b83039e064a0e8c2cd03a607441dd87d5032548865368a6f03f22e940fd8395071a0f645f4860d0bfe0f0c36f922122a948be35086faa45b1ae435b8156a45720f444284fe96ff07e40fd8ba903562dfa5c0c1f903f62e02418c1f903f607f459c81ab16910c5641a8831062944b60b08335225a076a5d5c1f903f61c3c5c0cb81175548a614d912ea1bb02342b890dd0e9e216a913d1b907b51eb62d387aca223021c8884b6583e607dc0f88b0900d62d92912c5d10a4902be0f981f7010202ba911c29f0cc148863b78cc10ee5455e09191570249487e16c8126a43b0214098800ca43704d43d4521987f240ec1fa52178116003290ac0490019484e19090a0a4230234879520f87ee128c1fc520d800a00040e7816ea4170e14167828ea1371a6431b87328f031e0413a5027a13615bc8135209885a128421752078c6e1a543a08730a40b00dc22a8f9ca407209c43882eb097a0bbc267815aa403178c3b748cb811a11444658f629ef7128434e8c6d0d3a45147bd84caa3ff18f421751fd80563de27f6c4bd1fda1c4a8fdc5d3085947e60d28070a3ef07fc0fd8033019147d627b8782a3e707fc0fd91eaa3e31d6433851ef89ee21ca5ecc00b000e2f628f6c4f5061a21ca8f3c1ff03f203e263fc1ff03f211bc07c4c2798fe01ec0458081184e07fc0fd844123ce03228f5c031019131fe047808b18fd47a637e86c0a3cf00c461650a78fa2429a8f2c5cf072a07628f1c3730e75478606882eca16b129c85a51df80660a2c1134be18b4a17445f051dd88160fd28edc07100ee12c486651d9868a30128ebc07700e2151c25883daa3ab006c16e82d101f5474e166849f0cfd42761ee83df0cce129423f452d8686150c0ca909d021914a629685f90a5147461f083dd07be176424086090a45473e1f083dd0a8e148a8e6c0d50722076a8e5c4990b3220f28e4c3430ded471e2f181ec956326ac55881ab12ed438e09990e2a37315342a283f6a36b162c2c485d322ff143c1fc51738bee180c242428585120a141b2515f8746176c3748772a2bb0254237842a8cef0fe433a86770c7632ba89bc63d08ea10aa886c31b205543d627a84baa1d712c431850c389620492127c24f005e45b46028151217f08fc1cf8345028942f61d485e303d542d616980ef024541e61d39078a15b177c852c3a30edd)))) (q (q (ReplayFast.packedGroup 6 0x98c112813f24e9060e0c1823ea61b139c877530b97ba09d2984c47b23b940ce8199188a60f11bc8ee50bfa2da094460290bf04454c161898236a6073e8440b8f82a6030e8c191515d8dde1bac8ae83f8a5ff1cac97ec39d0ee519de23d82ad0cee428293bc63f24ed488631e9220a5f721747c952f990264bde4168f82a5eb38541868e76a5e31cd497852f38c7e43a2978c2ef0d893dae022830d1ed5436e022830d21b54ba622a92e8a48b01049225081874e19bc83d4fc18ada420427383f90892411c8cd8fc0a5df3f447ef52ed861a441a454c6f911520ffa3efc08f0fbd4bae2b88ba4888b110c22252e9853e305223cc47908ce0f6a973c51b08f20fe23efcf930fbe06d2955d2ab05d94b962b6887710ba3efc27383f908923e22971c51b23f311dc1fc42578022095c8fc4d69810235a2922c797248949e608880c8a4ef49dc2bf857924f14b8601f917b853e45ea94dc03f25351f9e40f87e6a5bf1f6c0da52dd90ea22ea93bc42f24ee10b296dc50908120fda96cc39f0561402e5db900aa5af0a6c7ae52d5807e3f12969c6ef22bb0e8c83d500ba2ba11bc1fa900b07f14b467ee81e8a453023491452cf8b0a1cca966c39b03d1400e2299002a59722f436a52c9826e04e471e52c7826e38ea895c291225544c689882eca58b13d47df52c3a58220a64148fa4903b207415152c1811609ca95dc13925754afe1f48fbea57b40f41414f81826e387a20bcf81082d4aee09b8e12a57317840f450cf8892433a95bc7590e654ad603e8daca5670b745be52b180e2430403b52af80fa1e5a956d073046d4aae0da87dd10554aa601e80471a014a9e18390a0a54b011c22c829f2547073c3c052a1902e09ca922c8172221211614f8459108910fe0088017087e49142d580cea53f010c0428796a26344c4412529d8222031a7e9cfd309754a6e042800ca5330c1c5ed4e09826e38225f8c84b10ee2fc294bc50d17fd4a5627a8872a52713cc1f65291826e388a5bbc31116ed4a3e41688d48f0f15b40468786a51b17dc301847ea5170b4c1b25285802e4a12944c08b1a214a1e27a804707dd4a160888f9901f24a0e1d281e8a20313d4880528189e60fba93fc5f70c021492222c44507b549f62e991aea4f7145c1fb5279812610ec1ed845f085532a6217842b0ba232a293bc46b087549d6008840b00ed49ce182837f02a949c60fd81ff018d49be0db81b2a4db04bc935c4f5008e3f625f1c04717c549a61ba8304a4cf0d3c0aa5265838e05527ddcfbb0975050e0a180cea4c7110c08e80caa4c300c422281c7019d17f61e083cf04aa17f292fc40d00e9496e1d386eca0c70e5c1b2443b8876418a8bfc46b22fd2f9e202807297370e5c92d4b7596ea2f9c0d58b9aa4bb04c41754f59885e48247ac525b873240aa92cc3a30cf1495e1d28678a4ab175c0f352539b6a36e42288db2a4a307f40fd8152a49f0b4c092524d8a06101c1fb524b874e1dc291bc28d050e0d927cdc56d1f3548be2b68bc8a45b1d6437652298ada106287ac12f21e948862369219885e48642154bf19ebe2fc41f75203880e142c1fb52018b4a16b421651f1834a01da8bec2f7062245f28adc08d22b5478e0188158a3b3152c0ac51cb8126118421d842aa393141c26451c787de2fc425f4f7b8b0230247bd842ea38b102c1fb4f9f8ada02347cf512f8a420fda896c08f04e543461218bf4a153022c0688fa4a13b0c1c379507f85da1c54183874d0de5418e21f83daa04f161c066500ba07610ba7fdc58124613fc616a82b09fd3054c805815a8f0f1e1c25e4f83811641fa7abc1f52259338609a9202990b1ddc64248ad8efa22b20dec1f503790cfe0fb833e8f03021c3c04cd7808a335a5f2c1f117c919062d086409993022c8974cc5811648a2652c133204d31a60188c68991b02247c1458d859a16322b4c2c10ad132061a391d898ff023c7f44c35826e2eea611c63b20412f7e0158bde89871de426142838a860a0a610c5a323c5307e31d91f0981f150c8e4481b8276206a606c63518f1302e31a8c80981318fc6704c018d323fea5ffc6991ead2fd6024823482bb168c0ae4bb7812a31fa5d8c5df21392eae1d49200974f0ea48e3424f9f9a093a5d1c54919912e062598ca496ff156427384cc96fb129c0914b798d0618ba5b8c459054243425abc3c1079e0c8a598c5990869163624f810b17f648da2c5c58d0bee162a587c3c1051d2ac627e83ec92d70c8481548c58a7e1be2461c5a90e9520c616782b08f3300cc14582228d7b0b0433f45698cb619fa24cc5d50ee10f6680b874a85070d0c37c41d18fa206520dec543068642a20ddc699202d06e62d1873e819b31d40ff81f903de07ec0fe82830d42481c0dc80cd181a1dec0dd8a6f14da2e945ab8b310f32150c1ec85cf03a20dbc1b581bd06e62edc5f38c0f0d7a19246048c03216e472a0e8c0cd03f22e940fd8c750506481c5378a6d0f320f641ca81b9181a07f45ab83430a8607fc598877b0d4207bc0e88bb7058a230a0e8c0cd03de31d40fc8ba503fe2cc40dd81fd16ae06e4606877b068607ec141920714de29b43cc83d9072a150c0e88c0b0b9e1a843228647181e300c2d1873f09321b9a19fc2cd093e3fc20ddc0cd03f62dea066c1b905061a8463a81ff03f620c45bf85430686033458781bb067e) (ReplayFast.packedGroup 6 0x2c8c58f81f503e62c7410f820718e230fc629808b284e04ac90681af8f921f640d74c91840e3242129c25318820a64649543383ee07c4593543187064334a17c1f703e2404c59350cd870602f48668603039550b60f881f5283a2d22a15c37906b5433605e90cca85346c40168158a7eb02fc9fa5171a2e2237212fc34504bd509e095803f22155096256864ea84708f419153ed89664fb2993c2071cc94abe02092af264d50861d09360a55f0104957541b87060d9416b941aa83f16c4272541d86f2404aa0dc2d900e1506627b84baa217442c9c75417812630d2a0ac1f503e607dc0f88b3700c62c22847c349211d418e1a29062a8274544960541182661e5aa07c29b046950363a08637240e1cb42ea85a50b09502e40b882b2582502610982eaa21b453c04580d085570aac88651db805a06648ed5407826a009492252ad844e088c1778243255950160a981590b62072a9a1c5a50baa0f6a913c08502564d0a814cdb71be215c46ff4e679cce39ae735856d0ade3c52735cf1d0ae23c32733ce871cfe15ac73e4e65a05239ac733856b1cc940a681485710ade3b027f0cfe10bc246a48154ef59da639a42b88ec29ddf489c2434eeb9df639d42b88eea9dd33bbc77a8e730ae23ba2777ceef0ade15ac7384eef9dde39e29f3d20127cd500e2d3841d0b11500673a81cf1c614ffe42a93fd913a2f5a9fdc34f030d149e29485270a8e0fd29fcc0f725734ae407d53f78b6e072a9fac5b503954fce19c8834a7e3178407681e6a7df208447853ed85c2048a9f5c39f05aa0d929f4c6830c9e192c1c285af0e954f9e2a28f58a7cb16942a293e38ba20f6a9f0c4a707e94f7e25184a50c594f7600e801302b116e60e385b8a7b712ac254862c834306840d193d98c664f5e31682df20894f561d08324a7a74824835842ea00b3efc8029228a7a3176c39953cf869a0d4431953cd85320a7c77850e7840600827fec56f25bd08c67fe90e6844308c413b824304414f2e4258877238d42a609890a89eaf0e347ab4fd78b9a3f5a642c5c719094eae09893aaa28304cc8a050038112400a422c04310894b0e09892c2915b07dc456433f8efa0cfa5f2c77717c94f261019020a78f080c10e52f387be4bca7bdc63f1ef5498e015926298d304e463447a58ef21e922b4c4910ad1472e31e91caa78b00ac08880749ef30f747bc53c382220244877847b01f23e642ee9282a6330f7c98c53c1853240325d7c299175d4efe34a863711714ef61bb835aa7771d0439552d1812a0ab423a92d101fd4e9e0db93a6a77311b41fc53b7881618ca898c2510f313eb61868fac835b011c27a8135061a4edc94a81ad22614ede09a933ca76b47748e2840b04b6176431985490a4d4ece31c900aa7630f7c10193af8c7e412a9d6c25b047d3d1e2b68f4697770f745dd53ab811a4032976c04525d94ea61009016a74f0bbc0ad53a584c608929d1c1cf136d4dbe8ee840b04b600b49b753a1840642461ef9090a73f11bc1fc500b812a402a9abd357234940963a09024a73b0c3c894539b8d0618b20a1c011002e050a9ccc7410c9946960248f711eca0fac8d28bf4a62b1a5498a5397862644a236ac6d507f61bd43195395861a0bb29c9c049053609ba7ddc4f31f763f2a137d0c705de0bac41288271eca204c1378234a18f3014113824304ee431c11a53918a8a1bba154c31d055240aa9c7c1f103ea05ba9c6c7770ef21c429c5c56b08a249aa9c4c47518194e1e2ac9230a70b18f410e538389e61e0a978d2f10f2147a634991e8a70318e410e537f83be03e29bec2ad18191f9e3f390aea6f71a4c37e86bea5e33e8446882eb25e21c4a8f7c31123dd4de61318798a6ef18d43284f318ade3cc29bac7410c953a4e045808f1d254dce1458bf6a6e315b47c4536f847a42d403a414388820a2c0a191dea6db0b74092536b8bb61daa9b4c6930dfa45729b3c74f0c094d961488f74a51f4a3c38a536381a23f2a8d2c24323493eb68ef879905de090c7d682e8a6c30d1c192535f87521dca9aec08b26794d6e00f801d19814d6632793578cf6198233bc6830ced4d5600f801d26a543862b790e0a6a718dc825535184ee193a9a7c39d06b54d363ca8fb8a5ff1d0497f9206a62b1d043624fc580823f12071c1cf01c54b763c88fa1262a335a919c56b24664b7425f534b8b0a03329a4c25104454d1e404824a9aa702046a95345811a02146f85343839e06d28a0c56d228248a29a0c42d019a10f41ed533f90ea438a99ec045061a478299dc2ed02d206d299cc29f04e94b5e02292d6a66f09dc93052d7861a4b5a99ac08f23c14cce2b58bd0a6631cd4328532f91021402996c08f08354bbe020808725dd409e3cd92e486bf0f0c30383cb06be409a902c08924093bbe2b68eee8377007c00e81baa65704446845329a0c21bda993c803046d4c962ed8770a5eb0c4497a5323861a0c447795321810a00fc0e793210f2149160439244a5bf021401f81cf25be1e42969d2d30dd545de5e29176a6431f2c0bb531f8c7e10ba98ec81304ee4b027c1c8171f054c0e3c8879726054c5e3499316a6373fdc211c1db084623c28c3c29b0f2e200c40b9186a63318fc81053178dfa1b0a97cc87125f221da98acbc505d14c4e14d918784e2461c11a53118dfa1baa7c1c82b1f054c3e2b88418827f)) (q (ReplayFast.packedGroup 6 0x37c429879d04960a6c7fb845d16de1b7c05b40df87fe037c1f286e116d106be405884f04960ffc06f829b07ca3fdc5b486e916dd0456031804d00ce2d9442685f30be2100206fc3ff016f0f945b4817f065101b603380630be60ee40f981f703e2013403680b716122d9403493ed16b62dac06f8b6716fa42d416c8b5f16ba04540c0c80911561a0208ac3b9076a092c126829904fe309206fc1f703e207cc58485f30be20ee41da80df16de0e8c08a85691ea62d7c32a82d3056d04561d18349116222cc419879d07fe092c1f2822916d205fc374832a81bf17cc2f883b90cae19fc06f88b080db019c0368115074205ec2f081ec822b07cc03181f100ce07dc5848069023601ac5b2804d022a08a496c8b5f05320a6c62781758d0618c209ec093004104560f981f116b617cc2f883b9076a092c40680df90661002036c06700c601b45b291dd022a037c0f981f100c6019c0fb813d00da2d9c5b4854b02fe01a45ad811b023a0d241dc83b5076217a402683e702ea08a411e824b073e0adc32a839f100e202447288ab1ea62dac3348b6f1fee1b1c193417583e207cc5b481f5060e4b645af8181187230dc045812b035e05d20c0c1ef08a6116414c8ca1193a024c62693e323fd037e033806d01bd04f65848fe3162d045627383f900ce018c0f981f1016e2d945b383e501bf311c03381f700c607c40f98b0900d204544ab895900560c1c06f803f18c205e40108c7b01264eac66840df80ce07dc03181f103e62c240348115010e0c1c06f87b70f9606640fa81f118c205bc0958c7a822b0a4414c823d193502de033806d874205ec0f2406780c607d40f981f1166e0e8408a81e503ea07cc031811503ee2bf409e84b100ce048c1e490131671019e0f981f503ee018c57e813d00da24bc49881f1166e060408a8067004201ec1d08307016e024c0f58b3d0bae17845a18b3f082a312c63e825f0262403212fc291053208f464e413d83ea07cc031892f126207c459b8181022a3f8c5a08067004207dc57e8b3b00ee0b7459c90670bf6175c2f0812316862cfc1f980b701260f9459e841519a1019e0f981f503ee2bf4015806500ce4fb4318411583e607d4031892f03ee2bf40f88b371262039461a81f303ea018c0fb8afd03e22cdc59c83a1022a07bc09e836506f6337c19381e906c6178c34c91c0827b07cc0fa806320b22ce2031c06307421ebc09e825f002e00440c081e903ca17dc2f081cb078e0c8c3098071047603ea309c7af00c6097c1d0818103d217dc0e583c706460794075894084bf1ebc03183a103de097c1a2837f06ca184c08a81eb0bee072a309c13d0c25097e09e87af1202097c09e81f503ee0de4581813d115e018a12fc25f027a1ebc0fa81f712160f241bc838716064fb409184ad0ca5242e09e87af120124161688070920300b4a0248af81ca07d401687aa84bf04f43d78063074207bc1c1825f005a506a12fc3cf04be0a3a397c02d21cd04f603187af12360e841a4817b11fa04f40fb8cb303ca07a42fb85d70bc600b40e5814702920e0c1bc8387098e1cbc19189912742420c07888af00422404491890b264e24124c8c06307420d240bd83231283096ca11491b82f60d241d0806903ca20be07594228f5f018c1d087af069205ec47e882f0222079247ec203064520be03187af02f60e840f480630f5e04f40bd834900560e840f781f70bae17842ee8147029207140f284c706ca47f47cc891b23aa247c491890b059e089c25c8901192224123d7c02b00c60e840fa81f70f5e044404888f500e223cc010818103d217844578f988f5f018c309941d016600ac1d081f503ca06043d5c93f12820082309c1f503ee507458145ed87060a3a129c39f2515087e16c828e82e31a5c362406382e2018c12981f1005a04f40a38995043e0e0c16c80bd00d23014147425380c6094c0fa81f703e22bfc5a280bd022a0e0c147802d1902184c5a4406382e207d40f88063028e24cc49a802d1f4d018e0b8825303ea07dc0f880630056044457f813d043d018e0b8942d005a04f4031821f83ee07c447d88fd0041018e13b806300d2087a0b8c25303ea07bc0fb81f1002e02440b88aff022a2d241bc9063285105c60b882530bda003c048806904ee051c10fc21f185609fc64345ed84a602442f6837928650be646e882f05f117b62f885ed03ee07c40e58147029216dc5918b2916561ac485c8f7e82e307dc0f88171163e0e0ca17417184a6024400781f503e204540b88383051e32043098b4900d2051c602417184a603a408b8095012207d40f88b4500d201ac0b885b5088d05c60f881f5168a094c04a809100f6003c1838b9518e605c40cc8c5882e307c45c78b9703e605c409580010f564e3c3e487d9036210541118c8e8f5707c40fa8b45041a051c5c841718256442c0238171015e0fd46184171825607d40f981f10f561ebc3e387db02e206c4273841507e63342129c307285a50c4129806300d206640a3821f132201ec0598c2b188231646398c870052509a4c8d431285a094c0348063028e087c09e81f1132a2c844c8899b040e321a590c1f1285a094c031813d03320d248738b570c2626824cac993132a00824d0c99f13420082129c1f703e250c4a168349060e00b40cc8147187e41445908b2704a6184a61fc1f103ee) (q (ReplayFast.packedGroup 6 0x32247e692ab061a325204dc77f0136005c0fe409b8efe181c308809f06c2026422384b702ae18342ff81ff03f21edc5db8cab0a4a213c07c8afd09ea04bc0ff81fb0892107462b8b8d01362cd2427c029004a32245e08c1c8f6f1dfc1b08afd025e310c01f8995005200946448c1d1f9a325418692ac8eff027c1b08afd025e10c463a807f0efe310c0168035183a322413f80b08eff003c01186070c22027c1b08099088e2bf409781ff03f22edc07c8cab0892435220bc03124e10d8605384b7109d07f60fd81fd24a2055417784cf1791029e6168441013f2bf40ff81fb014e105c31f8c7506c2310c04f8c2d012603248fb842b004632242248c150c460a6465f93b11929027e1e583c30f6e2bf463a83611886073c0ab83d103f20f0c3bf8029004a322460e8fcd192a0c8c186809f173d1dfe4ca8361882e030c0538afd012a2edc1b08ccf181232ac224855924d632d220bc0b9082e1dfc6168cb103fe07ec1e583c3162a0d6c5b98bb4962b09fc644808315fa04b41e583c318ea0d6c7c180cd0fba3e2c2ac8419162702b40d94417817200d464480a7204a105a588c02f17812c362b8882e961713d43d443d5812a44da1b0c09523cd030e0618afc86bf156493640a98f2e3dca04fc1ff03f602a404f8b0c846308c43c640a786c20f541b08afd025a0d7c30383cb014e1d2c65f8c750c722c24644803524a21944177827728252c2613f92c286bf04e41af40a786be0d8405383d4901b426495043d583fe07ec616809323d5029e09c83cb07860d7463a8361019a309c2ac8afd19960f5405387130c724cc2053c12d11a623543ee879b105a06cc139933b014e1e5a1eac09907960f54406828e9607010c3cb4afd82ae316a4cdc6990ddd26560ab8c75188620bc62d499189ea4f2a02fc24900be08da402cf5b00922012434c0490f2a2fd23c7c27f20111dd62ac87a8898b21a47ef415782ae1f243ba9247098a004c1f086210f1e004c1f090168eeb1f240ab813b03f207ec0fe877492830a64664478f8c720d82070c78f01c124c6323863081a33e9401380d09237092411a490b80e641143194157996a04d40fc81fd026e061c0c4830709ce055c2678fbd0975240641682ec82af04d40fd83cb078607f40ab82ef05d220ac43a84bf0f6f15643db48f981a20baa394c72920950d7e2ff835e918f1a0c60f48af8d324ea205cc361109e1a741f093a90171222e34d8bc290db4444434cf672251214e31a918a909f17fc1e586070786213a2c1c58304e120ce1348630817302e41ea83cb051e1dfe8f9801900360d843e486370bfe181c87485848eeb06242608154882f188c65f43618bfe181c2c48360818704ac63a40b987aa0f2c14780b9018610c40ff81fd0eea307420b825b00e1105e658808f192a07fc0fe807307f6102c65580490efe105c621844923cd1dd61ea83cb051e030c4298cb1011e322405c827703fe07e401388330eea325401d92450f2e310c40b908501ed214e1e881fb079607f40948135196a49440aa84df060920ce6448027106604b462d483384ee316c6588039011e463a3bac2030bfe0f2c30383d507860a3c22088330eea04ec427c35b269520ce30685ff03f207f41ee801f07c2061c0c483210a451dd60618774905f04ac96f4821825e3ff2406c03506064942403c29917e90d8606683cb07860d823e5c12d25d91f261e583c30f6f0d6c06647af90ea3e2c0948653a1f612fa309c54f220917ce01a82251fb6089a2f8d0b500f117a62ac8c3c8ae7154c8aa4401812a03fa1ffc23f05a240aa1f3c54b0aa213221dac25104490ec616e8126865737446ea84511b9d086e10d86c484bf15142d783da83df0e840c581e682f30e043a54141831607a2078c6ef0edd037e38d8baa816f111c2d9864c80db01b47448f311e5501b60368f390ae23a2a036c56d0ad63a3a033c83b111615ca031c0b70742019c1a4817b0646019c05b817b074201b41a4806300d220ba031c067016e05ec1a481f703e6018c1d0802d11fa01b406f80f1004205040948307162a05e4a118139052203d465981e916260fe458b85d7163212e466a8c6519060fa49c7808b23861f220bcc067016e05ec1d0806d01e208ec95c40f18452019c05b817b074201b4069834900c617cc1dc83b10bd207cc0fb80f101e603945859423162632cc0f48b1700de178c5888b1b07ca197422e82a3104221b206fc8f900d203ac11e40b780da019c1a4806303e607dc0f8804d161250544ac8b6512ae01a40358111016e0e7c85a80e716ce00840bc80df04520c9c0f981f116b617cc2f883b9076a18cc12586e1101a2da4419811587ca0ffa06fc179073e0d2419140b783e6018c0f8806703ee2c240348b5b00da255c5b28959282a17cc2f883b9076a17a40268b5f022a21a406f86c703de08f405b8b6701d200840bc832883df255c4ac80d306920ffc429879d049608a414d845d16ce03a4010817906560e5c5b141af87ca117206fc11511d607c40f98063009a019c036941516ca07dc584806916b62d7c4ab89590be617c41dc83b5076217a406f8b6701d2008420081790692214c3ce824b04520a6c7fb930116dd037e08a886911d6018c0f981f116be019c0fb8b0900d22d6c0368b6501a617cc2f883b9076a0ec42f4804d047a06bc46386f916da) (ReplayFast.packedGroup 6 0x1cfc30c87430f5a0dd42d3872b073a0d841f8868f0c991d0e3a48743003a1cfc2d383630c3a31b41008a6d04fe10f4732474386c60dbc53a879f0e860d8c4b4479f8b721a843d2474987e21d241b7873f0b4e18742dc86190f5a1cac1ba934e8e930d8c4f6474386de0fc42da8b5e8b730dbc1f886190b7216d432845b98b7208043f18013003a05541a7830506ea1cfc2d38a6c8e7f18641f8836f0ca116e610087e3002600740aa834f060a0dd41b786030c0217dc30e80190c32156426587312682399a2d9ca7514e61a94534436f8fc600740098201070216dc1b7926706090dbe30e87e3003a16a426585b30e86163c1f885b70d421ae41b78619003210b4733436f93f22b945608a9913020dbc29d80ad215e42dc3f2456580de4112261c0a1014627c21f8c4c30e920fc2261c37d0fc600740098201203a0f3c1a79265051d0fc61be87e30e7e15641f885b916c10fc61be86010bee08041f88445051d0fc63f184c30e7e191c2b282d7059e0b640f9861d003a156426586a10b1e1e945648aef1252289c3be849f0f3e2b643188aef0c0217dc41f83d30a4603641f88ab68acb191c2da873f0ab21a841be86010bee0804222821f051e0f0416785648e7f1cfc43085b50b4e2602430c37d0c3a1f8c35f86a10986163c30c8b61038e25e44b8864b0c4a21844b6473f8c3a1f8c35f86a10986163c30c873f15d22b242d38aa10c96189454688618a72224426b887d10c12d8630c820116cd1cfe3d284c386fa17dc2c786190402026410f828f07820aec1e782cf05b60c1435087490c9616d42d3856509862b845748921143e0dcc24f873f11be0d6c5aa87ad0cfe195432c877115d5130e1be80992046080410f828f07820b3c16d83cf060a1a843a486190c9616d42d3843d0aca1f8c009801d02aa18746368b610986278c5648a2716ca297c1158b688f3f16f425c85310f3e20f25b4c61d003a31b4101861906b61eb47744b65944e24a4101801916ae05fc0bd8ad901ee26fc25c80d51b6d2d8630e801d18da18641ad87ad1cd515964c0898911ee257c4c18b65093e159446f8b5510a11f8e30c82010b5a16bc3f1809916c20df45b3c64b05b60a3a3f1c4e30fc52d8e02681948fc708040a685a516c616c42d785ad0c320064900801d002619441be901d203e0efc1978351068a2d9c5b487e312aa42c420f88e102ba1c345b5c35d0f552da657a90b1083e23840ae870d06ba29ca3f1c61d0c32150c3f18b6906b61cc25b4c35d14e91f8e2fb858f06e642c43f187e5083e1f44470819302ba057c386835d03d22da452b816113692da6386820304023994774824913992d9e1ad896896cb1c341ae896896c718748a64b618b5a16bc5afc6190ca12d761cd904886830d0437c4b5b859a04325a4ccaf0cf12d161fc920f0ba60d924cdc01b003240422ffd0710a2e17fc59e46f1864214841fc83f7205608fc315899b21021bc25a1c45527fe106a5a0c1370332062259fc6990c764ada59ec4c924fa133259dc3e10d3a405a05ac3dd005608045888263027e02d459cc40b00e92cde1e3834d280910862f080ed094e4fc485e81eb23520ef41df83c107420e6c09281231f461084049923d09092cd602082990f0110862538125024604dc21083dd194e2cd2210c4a7024604dc0928199005a057c24384810c7a0f7c59b8c35194e2c540aa815917fa0c142a486a10f5610845394b35833200b409b8b35038e054c0aa84e306092cde58f842d017e055259ac199005a142c1b2840527c22f9a595c63f20152ca609a808908a641d2593cf6d17e92c9625184af183d005600980150c412c8e8e5857906c9094e1ba83608137026c129425f8136097a590c09b27d52c7e04d93e69637026c9e94b1981363d6258bc09b26852c5604d93e495fb026c83145f3813617ca4cac09b1ddd111604d8444909f026c85f48418136486223cc09b08f11f7e04d92768f93026c7bd443b813610ea3dbc09b24411dfe04d9236850b026c14246118136475a306c09b2075181e04d8fda828b026c0a245ff813631222bec09b1889105e04d857c87b7026c61443d18136301a1e5c09b20d50f0e04d884086cb026c1ed436181360d920ffc095247107f6060921e83f713cc64641f988924a1a0abc637279103f614d80a8819b20b49e540c38f2e20ac8c440b9801a217420d80dd015102c622890de814f24341158906813f3e2c8cc409d8a86427a04dc09b0ab21f2204dc09b185a027c6218091013a02e420b409f813630b404f8441013e32c4053843115fa31d4095929b25f5029e0588c43014e31d2058c09f0046026c616809124e2110405c40a7800a027c2188afd039e02743ef8cb0813b029c04dc09b196a027c57e815707a207fc0fc81fb0c22181c1e18099088e31d40588023005200946448c1d027208048488fcd1886325419181cf061a2d8404e8b248163181c308809f0132111c0588cab176e2652058c6070c22027c04c844715fa011c0618c7500fe1e5c40b8c75013e07fc0fc83cb07860d6c0668995083a03f47ba409b813e2bf43088607025e0d8404c844701362edc655804709ea31d403f87a90c0e184404f83610132111c04d8bb719562bf40148025191230747e691ed1929026e57e8c4318ea073c04f8431013609dc1b0812f0162307403e89950052))))) (q (q (q (ReplayFast.packedGroup 6 0x5944ce4bc192da25f41f28974976f08044e58b97264e295a5dace2b1c6a13cc7174b9f926e08ac49c4b9793d602f44b24b8d8bba061c2944b7384064d825b6c5c90b9e2b724f4c6ab067a1bda460c01d118217842ec89e916da063c7214b6d91822dcc23e85d30bc2176430e801d099a11241838b6d05363d2c8238e9a96e723042e985fb038217e41e585e10bb2187400e82030c322e340c7818916da0d2414c8325072e1ccc5b94b8d93d2390a5b6c01d04060ca40c48a0106920c941cb8a0a947f0e5c8d049e9918227a451f8b6d05320a6c6f784771c0528fe4f4820302be0ca430e801d118217642e984cd061a2db4529829909ea37f24f4c9e9118211f4101815f0652187400e85d90ba613341868b6d14a60a6c27a8f4a93d3230423e85f9038211e479d829b16d9230630e801d0406078451f83f913d2175c2f181df099a0ca4460830d14a6293452b8b8d1d1a15b479b4b8d861a04b4047861909ea11447a58bdb0cf123060f089e903be28fc46049e9947e0fe40f0808f003203fc5008b8d1c9627a40988e14971b00640f080ff05222db251fc1e10032177407f829116da00640f085dd01fe03e416985db0ba218741018619147e1ccc1cc9241056528fe2e88363147e397c74e85131e9e15b45364a3f8ba215e470a851314da15ac74b41e18c3a080c30c8a3f03c217442ed8b8d056a19c416a92d905620e643998b91172e15e4746851d1c292e5e79e851d1cbd2e461868a42971b07842ed8a3f0406186433c8b911bde380c28e829b17192e4630c81e10bb619e451f82030532285422a8f3b0a3a2e367218329061a281a0f0ca3f0c3a007430c83f91bde0a640f08a1508aa3cec33c875f0baa3cf42668a1f0ad63cda0f0ca3f07f237bc14c81e11c962db6096830d011e403251fc61d003a080c0248a3f05220ad45c881e11bce114c5c68aab099a2db45cac4f51c852e4610182b50c3a18642e885db0ce20b5415883990e662dcc2298a6696e7381c2bc8dbc83c3080c15a861916e6178c0f08b8f9fe219c25b6cb6d16e607343c04b6d84060ca45b68e54971b114c148855917a128fe30e801d0c322e3414c829b1c0619e47ee875f0bb6175451f8e07099a36a46fe856b23d92e3630e801d0c32285422984511c0619e43af85db0baa381c2668a1f0ad637f25afc61d003a2d7a5bec61d003a136c2644b73803a080c30c81891402063c33c8b6f86920e8c1924b6d861a29325b4c2d105612d9e2a4939a96cb1c643254b5f8a9a151c2644ab583820fdc1fa85d914f711941b24a3f803a080c00c86190312063c500834901fe0c9492c8e029403007410181892346063a4f4c2031c6a01241008e25003203fc07c829111ba21a49958d5e9393188c72e49c58c3a007426485d10995256e30e801d0a1e0fe42e984cc90d30924013886891bb09fc0148fd1237523060e6808f0402389430e801d0bae133470a8e550ada04cc0da87dd2815223602c8057145e18ac4e4487d803a004c00c8a6d035626823f1c01d0026069c0aa47498aaa0d4c9eb45b785ae41120f7cab507ca2a2a0e4c1ef03d5070630c81c90b5a16bc0e085b70ca11bee53c865d141507060e484dd038116de30c81c90b5e169430e887c8383186400c81c9240216bc2d281c114da187430c82010e6239922bcc57114d90dbe2bc842c83930dbc00e80130c32056c0e381c90b6a16dc5b086508383186410081c10b6a16dc325865105b6071c2f643b1902e1f740d941c18fc618641d885ad0b4a19444e2836f038228b21d8c95b0fc60dbc0e08a3f0e921874101861904021b14519888d05ae1bec1478435077a0ec432586270d0628f415986a5140a3b7414d8f1e87630dbc30e801d18da169c21e83b08df70dbc5198a3f0c0217dc30c8099088a192c31386fa911b0dbc0e08a3312b61f8c51f87490c3219344f4862704fe1bee51e86a50f4910d610082d70869159e100843586ee0a3a1d8ca370c3a18643988e66838307043f1836f003a004c30c864b0b5a056a0e1c2d70c9907064ad87e30e920b7c0e083b106a615948228a8d00d2189c57a853f067a24a41b5858f05ee1bec4608ff503863e3c550864714010ec6009801d06de054a0e0c7790e920b7c4ad836f0c4e18a44468a8b14f62d7c46e88df11c21f4443181c1153e16b439f41c1883e0dac0f986030b1e125444b83b1086a07044488567158e169457243b18132028c49383b1009a01a44a9833b032d29ee4ad87490b1e17bc29c8541158e254c2d68353153e4114034892714f62d7e0ae870d06c629ca53dc0a311be218c21b488d86d6163c4468b0f11c214fc2a1853b083e250c53f83530b5a411453d8069038624424adc74906de163c4b1895b0fc626243138629130e25b429f8b0f867a2234353917092b71d2430085f70c3208043f1864b0c9a111416b828f06ee25a23a4c36f003a004c3a485af02b51f9624b86808fc7004c2d7836f0fc51d263a487e50b4a16b44ad49c58c3a186443e495b8c3a18645af887d86ee0d8c9a7872a8e930dbc43e89c905ee1d2243ec36f041e28b2430c48d082a116a41fc203059e0aca3f2c36f0e7d1f8e00e815a8f3f102c89747498402278c4ad87a5013209fc4e689c50e870ddc587835a8e7f0074009815a8b730bdc51643f1826a0baa1b7c7e30c3a0dbc2dc86bf06a2) (ReplayFast.packedGroup 6 0x70400e80130c322e7c57584170e96054c9fa864a95d7070400e801315d52e7e0e0861d003a004c5b5c4cd15d713940ac492d803a061c2ee818a913700741018125185633fc0ef8186814f013c0e0870906ca1c0c1ae8c3f0e0e004c101801904020d541a8834b06ae01c40538c4d1456312c6158f5526fe33fa053c35700260d54038804f03821c241b2870306ba187400e80190c320d2c1e383bf014e03e444d85dd0bc6077c2eb862507f20d6c21784cd0e6630744468a4d148a294c6048a56911b080c61540a7987e0d2c7aa80a7069630fc7aa88b706ae0d5441b801300e2013c0e0870906ca0d74383820106a20cbc1e383cf09262234312892d1456281c06c8cf905ee33ba496c2c90402312c1158a0d0a82065c84f87d30132202c14789e70499223645b86190cea2234511822b14b522de526822b14292236100888d1456281c32d8c44911b00741008c4b0456311432b8a290bb6178c0c58bdb1882265a41bcb9f12790d760278c3f03820d541a583570e120d941ae8837127a2514479805b128618944a8889b1eaa2e7c446489b8406006430c83cf077e03ec07c82b30bc619c2446c2030c323d5433a82e30cb603646ea4837809e0704384836506ba223461f8707003a080c30c834b06ae015c612890d122a1c0c3128925106e176c2ee80df0ce224b40c388fb1eaa195c0b082e3045638c241bc057121a187400e8203003208041fc818b123a059461b86cf125a17542f184cd01f22ed47aa822b05c50d761e7804f009a049400e80130406006430c835506960d5c1e383bf113619ec1ae893d106e03fc15986710ebe2daa41bc5e3180d0d761e7804f009a049444d867b01be30fc1658127111a1c1c0e0861d003a080c00c861904020d541a5832f078e0efc0fa835d0bc6175c075835b085e1334399874b145e20dc45b8aaf159e287c575865b190922de77482491cc920de04c8a61140e297c5db8393106d0d7633d80df187e0b2c3be85bb01a6026438381c10c3a007410180190c320d541a583c7079e0efc07f82b30ce21d7c2ea874b06ba10bc2668a2f18722934529899d14ae2edc2488537116d30e63be801d002600647ab89a0945f0db453a489b879e013c0268125040600641aa834b06ae0f1c1df889b127a25445178c07187203fa603c61d003a080c00c86190bba175c075835b085e13344a68b9f0e663ba244dc703079e013c0268125111a30fc383835506960d5c02e889b0c4a301c62d816502c22a0c2ee89a298b70fd430e801d0406006462d80ff141a17740ef85d704562a0c2668bb498b7080c1e783bf18731a0c1594a2f840600641e783bf0bc603fc33482b29137187400e82030402296c06f83f903162b4c0b28c370d9e30e4579488d809a013c61f81c106a20d2c1ab83cf1276223402e8909145e04942a983651136189451d489b8b7628c449d8a2b003a080c30c83cf077e19ec165849101be062c51a81651136281433a822b0cb638c244dc0d304060acc0758655133219fc1c68839a0da076a06fc203003218641e783bf0bb6177433882b301fd013e61f835106ae037c027893b111a017448484b1145d037e1aa889b01be12cc31840df86ae0d441aa80df1072226c1a58a2b187e080c1e783bf1896314c159489b86ae0d441aa80df10720d2c515848b187e12c4257890914760b2444d8c4b921228c41018019140a03ec11580d919e1226e10183cf077e3d5415980d30caa226a06fc01300e212c403b404f987e006430c8357009e312c7aa8c5b096212a425780f90ce21c0c06f805718c1037e30c8019003a004c06f87aa98c3186448780df81be192a62dc04f06aa314e34486309897313c02742e39272015c48340d19b82188c6eb404f86ae0d5461f83cf077e080c159834b18a6312c2fd87070032186410087030ee6316c1fd84b10952100c07d842b18c223cc614892d120e013c195865d05c6021c77b80d11d4931861018057128a315c49c4c5b8406006430c863107ea12cc2558c2501f610ac4a2893911e6315e06c832a98a724f4603805709622432625cb9f0456017402b8a0d0962241a41cc5fb187e1c1c1018201077e313462587030ee6314c11588389897312c30485fb0e0e007400c834b06ae0efc3818689189e45247aa84b1028203e2625cc5718b620e610183cf077e20e45148c4b0565316e00e835106ae004c30485fb0e0e0f1c1df86dd0ee61a2462791491eaa12c4069835b280a316604c8a7107a6243a62bc20104061c1c62685fb187e0efc148822b18a61b74627877298a70d2c41c8a60989f18643448674989b34a417b8d1290731ddc3838201187e080c1a58357065e0f3c1df8c4b056631146268a15149a25141c582bd045607d469482f51071313632e86570d1a288a625c6190d1219c2622cc451a3931262518c47894a18c2622c2f71a91310e47f801300e2275c49b89cb003a00640c3898f01f20584620c0d719d930fe1aa83c7077e0d6c4e64c398baa13341878bb4986f389417b8e5c986323fc616c059139d30ae188830d1a5530a653e84b11229309e02d8942984b015c02e8910983b342c682857919f530562ed872a93cf271c10389e698130f940364c07939601745224bfd8bba148a5edcbdb14a605844d84be7803a061c1fa893d128625244a2893307ca05b471c4bdb82c6)) (q (ReplayFast.packedGroup 6 0xd82927d28f2311491e36f90a481c7021407152419f1e0a7c9fe8810a4731a6c266523784ee2c42910c093006608040a180209f5f0c0c7d7521f812204449fc4fe5853244440208fe484770b441cf823b0565486601e80250f2d2efe0438bbf1ece44d2906d40f1ece3cda905c30f046d2e260cc8b88a3ef03e494180fa91170f8444551f389e63f62884c027221147ae47588850a01479e0f5818c8eaf1b3c3ab4c1987ca035c6f74b8b9cfa39ec7438e7f1b62114c9994b89801e01ca5c3cb8b170e166c2ce8b88970f2e2c5c385a318312e2e2cc859f0b422e2a0f1c01b08fa078c15780fea3af25bc3d28a8e91eb016c02e88f48d6f1adc2d784e4a3ab0f8400f83dd17191ae61c086b8993b1ddc6394c4387223272618c1911862310a8e1c48f0eee172c8e04c73892a166463950318eee40c28e0c5990a72223c4318890a377370c1248cf28eaf0e3c3ab4eef9dde13fa82bc5c70eee0e3c3678cc320ad468e3bb85c70d9e415a35cc3510d720c128ccc3950ea5465e215857f032d2d9e2a38b66a32717ec3048524a303176c89b517189560d928aac5d30bae03fa0a5c0110642052a89bc6950c6e4eea4cac5210d36265465e512f825e4e2a558c0471561449e04a87c8a21718f49685105894612c407c50fb88c610aa4cad20f20e204ec2ff881b27724e7c8bf8575132943a60cc818680bf009c02f4a7b88ee29ea0c1c18307ed439e2da8364a1cb07041fb920f19460d9279ec4a71e79435627984ba9fa71b6c5bc4847826a13cc42383ef1fa61aac8cb4c1f8c76307c33c82d525b1434e2818364a18708fc11e830705224eaa85fc559200542ee2e88588a1730bfc1b050b78606137c34b86c31872056285ac0050006454a859d34904a2464a857c25d0445404634e83e1202135a6047808b1ad1428e8698fe6a06b182481a50858bae41ac2c3858b012a03d42d3842a9fcf02247f3506d859e46fc147506b8bae46a2831c1cd20b3139c0c7503b8022402628a8ffd899a3fc626483f9241e174c2d291b906c90eee161836907753fae19a8165032506fe0d581be9fb742ec39d46078732181a665c06b19951f7e04987de95fb0dd457e4f7f8ba612841b242f98d620be47bf4fd18aa61c2a7e6c54f27213ef682e83f09f4f0ef41e482b09f1f021c99c4f7b967e3ba27b9c3df282d226644c90e523113d6634d84cb099215d428283649eaf136c8e44f53810a073c27a8ca49e7b03bc9274f3985a209a41df82b09e6f0a6c8dd4f31868a0c941de83049def00d48c04eef910a23aa752c7b90f093a7613b886c9d1f18fc34a88b89d1310340394e07a4e605626a4c3c9079e0c12695d1b302a934a658f84ca9a17045c07c4cdf87f2483c1e54cd58b02132a668c13300fe00943c84ccf8d2e137c2644ccb85a6430a613c3a9184d2e7e2e38b9e997f05ec0f64cb585be0d1c1b04cb1a7520a3a655c7590c7619ca1b7c63f06dd10960e580310196109404884849943127462641a980d606a20d7c48f035d32762e780dd0cba4c6a64dcff727de0a8a64ac35304d120e62b480dd072220e222ec4910cb615a47f5845c99230e342e681da991f0ef41e482b6991b174c2424c89874e1dba643c64b2416193a4cdc99b0f6d32161cb86069907474c5fd8b5a9903007c2f085d903110ede3df87a10fa2223c1db819498fb0d541b04c7b8d2e137c84541b986e606e263ac1f30b461b9c0ae4c738a7240da638c38727e931b6380836498cb0ef43a3877098c31c141b24c5b8d6e1c2a459c3c71165313606a82bf0219312e0b08335032927a629d89e8988307c424980d71881312625c85bd245531062e687c0987f0d9423c851d07f130e61ab8557200d30ae0bd8c278bc607a2612c5ad181312a41b241fd895a07f2603c55706ae1c2a5cfc6cf0ea506be2e281ae96ef07d42a1889696d71b748904b5b893e2d6a0ebc5bd02c6075a575c69b0a2213321ecc3d90e3a230a459c3c907020e141348035044d22ae9e68dd291370dd41cc8360911b04d47d08c2f11a20bac25e86b10e25202e34190a29013114414d8bd08fa7023c893479d80fe4ad2384d2090a2e1edc237846b098e48044ca435d96ee4622126c71504ea1d3414890b281bf0bdc51a404f81be17e4383804f0c3a176400e85d3099a0d5c1a88aea832f154c25183648303311c1b240df809e07041aa870918920d92053cc25184e23ca027c35d009e30fc0e0801d00260d541a8834b06ae0cbc1e787090e060d94053892d01be06043128077024e092c49e8a2b148a15040a98197036e1f4c5cb880b040e0b0c126424b911a0c3c6844181809e029c1ab834b06a20d543838c3f06ba1c2406f81c106ca187400e80130c320cbc1e383cf077e060433885db16d5060610182b3116e092c1158a23059612443ce818104991e761158a05003a004c10089e7051e02f40a9424b840228ac52d8a07059615a445888b3083e1e74126820713d60a3c0608099172e29241b585a1215d037e1ae8c3f0e0e004c101820106aa0d441a58357065e0f3c1df80df1456293462680770c4a296c165849104962024455867f0ad219541598a0681bf029c02781c10e120d94381835d0e0e0074009861906aa0d441a58357078e0f3c44d80770c4a2e7c06f812302a64fd405e864e976f2854559865915752dae2ea8b6a973f) (q (ReplayFast.packedGroup 6 0x173c21187508437169c2c285fb088d078634a8741262a1afc1a8810b07c20f741be86a10e1a4dec38281e10c8e0b6c313862506c2086c1478253073a0e6c57e8b9b073244dc2f582550ba2148a2f5c5eb003e139c0c7868e8bd726bc4e089a50a7217aa347c68f141e27445498a470d9e08ac0b68e348d1f17240f8868f15962bec64e8aa28d1f14cc2e481f101321e943478a1312e627545258147017a23d4115816d00f233fa347c779092a167c221c83b083f41f439b425593662a5c56d8abf150a2b7c0f885cf04a9094e98a810b06fa078416d86950e821afc10d828f0132189434686830c8e1c149bd83e107ba18dc350870d0e621cb42ea8bb11f2a4d7c63085ab23ae094c4d98a9715b62afc55681f10b9a09563bc8c7284a7475c299825312b207c437342538f4a29da10dc3032629078634a8741262a1afc1a8810b07be18dc32581e104360a143cc86310952111c2d387ad073a44da0f0c7410c6e192c34a86bf0e0a4dec1ef810b262a0d440f0841f04aa18c420682530efe111c1b8c5f70b4e4bfa129c6950e821afc31b864b07c20f7498a835102161c1420f82550c6210341b8903906fa1a841e0828f0132030422285bb04a61d8c2e985d70e5a2bf41cc868f0f4a2b2c5788adb125614c44b0425582161d0431b864b20721a5435f870507c20f7498a83510d4218ac1e182d72046026422180c1088a0dc42dd82530ec6174c12a85d70e5a0e648eb868f0f4a2b2c578892b0a7225862ce88ac8d1f25644c2896112ee25fc4b3816d1071107e31b864b083e18c41e182d7204609a42228b9b0ec61cb220fc3dd20bd07863a086370c9607843bf8287088a302c2e9825283c31d0431b864b06fa0a3c81183c1059e18c43398c0d09460f2c9de87ac82171a543a08637204a042c1ef83e103c21a3c2f1841f0e621eb42c246e792f6262c4bf896f12ee1de42cd87370b8a123c373441f83c2409408583df07c21a3c1d486370e82193434a86bf262a0d4420f468fa26e169c80a41e18d2a1d0435f90250c6e1934255810b07ba0f841b8801f262a0d4434781e1151e1cb41d186df064d2a3e1ba8397164232d4a11468f8c6e1d0434a818f151e1cb43478afc951f0e8c36f862504aa2826341877286e315240fd91370dba3e520fdc5a70ba20d920f0d3150d2a1d0435f8351204a18dc326810b06e207ec0f0437187c218dc3a0869506e2282439688e1003603fc07c82d3113528261ef85a707c217542c24371803644dc9038bb106ea0e7407f80f905a60d820fdc3e107ba14a42a492250dba44da0f0d0250c6e1d0432684ab0d2a1afc0f0937b0d061c1497f85a706c9078608583e1003e0f741ef9025086218dc3a0864d0d2a1afc98a83510d421c349bd86830c4e189434782b9047e094c1b881e11c5237340fd81cf134a26bc4e089b30a6617aa0f0c55907ba0f7c0f089ef23de47b46f741e18baa1cb444d855907ba0f7c0f091ef061a47b4504829f1e7514f614c8a1684a744dc903876304a507862ac8aff0112106442e879b1fbd042e81286370e82193425584310d2a1afc98a8351021614f439691370ab2169c9bd86830e0a189c312868f202e3dfc1b2825526aa005444d801904060fd42eb85d10afe03fc0c78a8f028e2aa40f08ab913dd078618981e11e8a3dac748431389ee0c4c5294ab995fe022455c4aff9c8e120c7274ab98832215c6704aa9831e080c25b8dcd03f62aa45da90051c5907ee7388e6f03f639da554d2270fb23382547c01901fe080c03b915713e620dc4a28895065527ce1018bdb1862029c6848cfb1a0e331467f4895912a2c1457f80dd160127be6d18da71b3a20246d045eb8b36135c5fc87368a7b409431b87410c9a12ac34a86bf262a14f42d389ee8a7b18dc3a0864d06a214f2162c2c506c9042e31b87410c9a1a5435f931506a217ac34a86370c42070410180190216139c9aa84c9204a1d0432684ab0d7e4c544f9872d06ea0d6c470901307320e6c1fc80ff0de6202c382818f06ca15fc4fb8a811ca6384c6628e2e950313f47998e8b1ed63b8a4fbc2031de607847a149f38d2a18dc81287410c9a12ac35f89ef8baa3182470c5a70ba640ba343ce4b1c9e114c6d445ef8d9e3bbc3ab45eba26e14f6903839d083f0dd44fb410b8c6e1d0432686950d7e4c541a88301021644dc903839d13ed0b160e0862082171a1c29793150602409431b87410c9a12ac34a86bf0b4e0d942e8810b157a1882085c4ab0a5e169c1b2857f0ba2175c7bf85ef0bd61a8438685390a7a27bc39b88df11c21e8420f8447013242c44f9814727ea2d3c5a68b59160e035c162810a93e718945c249ef8c4a305a343d315060227cc81286370e82193425586950d7e1a1c2d38c608d0f4c5418086370e82193434a86bf06a21a843869137240e0e741b086870ee61b744f749f38c6e1d0432686950d7e4c541a889f3226e1d8c4fbc68f06c127ce31b87410d2a1a8438685d113df188455e8ad924a227d21b8c18f13de2a144fb8adb157e0dc42cd85391fb527be4f7853313e60f947998e8b1dc63dac72449f395722aa492889f293df2a0454789ef0a6249461b8859b1fb5095631b87410d2a09542ea872d06ea404a12ac351226e481c1d1875b15fa0c9434782550c61425e141854307e7425c0c9431d8a2a0fca18bc31d062e) (ReplayFast.packedGroup 6 0x1c3439689bf08ba013c35e818f133a0e3c3678b9f11d223ac83e87d10dce1a84358842313311b9e35e899d137e14c4267861d0bce1b146108957028e3fac49946bd84061b9a22ec9bf099e26c430e801d04061afc4dd86a50d9211742f38a3f031d179e1018efd06523974186899c88bb0074101818912660ca45ed8e5c858b471461c41b983720b1430e86f30c320be422e45e58292062217cc01d0026006438f89a083730be4821804f0c3a1bcc0e0801d03720e7c47e81890aae17942e9819706ca1294027863116820b4482245e58c3a1bcc16281b9073e1864399841d86f60d6a170c20308c2118c15a41b985f2410c162804f0c3a1bcc0e0801d040618640dc83bd06f623f439981890ba6155c0cb8365094a18c40cc88b28373187437990130372410c16282f90bca2db40f8804f0d8e070430e801d00321864100870d0e66174c0cb83f70e020d947bf848b094a129c07b82b90826415435b89cd0c9e0b5c14785b701320134170919911d223b442f87a116aa10745988a19189a246220eca9d10a22842170caf315222a94566877d238106e617c8019083a410c2f281b901ee090c027861d0de6070417090132136174c0cb863085c3129c170870106c20d941cb85d3213517963418caa883b0be4821861d0de6070430c83f7032e174c2f241b9a0860b1417c81b90486070400c86190572107421691970c61107617c861d0de6186420e85e5a0261cca0dcc4a50c4a0fdc32181b885f30b1430e86f30c320be422ec73306f6404a17cd043058a187437986c7003a004c00c870d0e3e0be41c483c1073e03fc4d0804f16da1794822804d0c56189c3a8845d233223ac476884d16aa179c50a8a7d1566126c35e45e78bce286c5068533091e04522f3c56914e111765b68add157628a45488af301ba11722f2cb6d0c3219e410086b914f207c410182010eee46644728a671416037432e8dc71baa28b44e682f3048a0bc441a4565803a004c00c89a085f3007430e86f32086013c47e815f058a1c7c009801905f229ac2e389a10d8e080c3868395233223bc53387f51886076c50580d3183e0ad217cc2c50e3e29e2162d043009e187437986c70382007430c870d0e5a1cac1cb88fd02be06242ab82c51efe0be4a1585650bca179c39b8a8d15b226fc55b853307ca47ac8cc45e792ae25f42f28bc112da466429991ea8bcb17942f3473785f2070430c861d0e56410c00e86f3009e1cb41cb88fd0312155c1628f7f0d8e1c342d185650e7a179e2f385c70b961cdc541473da086186430e872d0e561bcc1cb801d009e23f40c48557058a07047bf85650b460dcc0f982f90eee057c363870d0f4a466439e88e88f4b26c44d4878b134515969de86190c4a193217cc1c10c3218743959043003a1bcc027872d072e23f40c48557058a3dfc0af86c715ba270c57c8abb0b9207c43bc835b277a0f241b3837506f2280c520898d0b461e2c54884a90aca105c4f28339040e0be4566931109c91e2e29983e5091e4cbc3d34751976e1e2c32e865b15e51cde55589a9157614cc5f24729934e2a945088c4315290b1630c9043009e187439686f3072e0b143284423840249a21bec6231e3d0dde2348364858b0ddc3bf8b6083c31df43bd8aec8373006430c848723f60ae2085c6950e824c5431b86bf06a2042c1be81e103720b6c1b082c5073a44dc21185d3094a18840e08c6083a71d540e985c71361108e0dc931502160b6c34a87410d7e0d440f0837d06c20b1457e839b0e52108c259839d226e18dc34086470d42188465881c1013202f4630937b170e174439b896d12f2257c4ba898d12ca25f424785390cba415a39bc1f30f4a2b245468ab71542470c57c47298d2a1d0435f86250371108e211931502160df434a87410d7e0d440dc82db06c20784162839d226e191c313872919621d444e989d713b6273c4f2809923850b1631b87410d2a0954382868d05891a061d383990e59108e0dc86830d2a1d0435f931502160df40dc864708460064009801d16c20fd40648147030e1a042a487370a56271429447378e824dea340c01d030e090c009807517ce4dec4f944238d2a078480b41b983c21a5431b81b90c410f0e2eb90668773176c97e437187364ef20dcc7410c6e192c34a86bf0e0a07849bd837111ea4c5408583c307720df41a886a10032080c3d6863109520d942dd8255028a303421180fb0e6e06e455b8aef1252297c51380d90456196c6ea44238402030410f42558e62175439641b98e1a06e446f8b5504aa24548438ab284ab1c340dc88df16aa40e412a82cb084509564c18ad3124a2b140f9849304a9108e24886808373108c0dc903912f10f0e38287410c6e192c1a886950d420f0c31090230132030422280c50ec61cb40a289590f4a257c47b89751256260a4accab715de24a4513892b81b20f4a1b8c69503822f0c1b848f589423dfc1e5913687731a543a086bf0e0a18dc0f083b90c421eb63a086370c96070431884a90c1a46041b243b983c21a543a086370d421c3431089d713ba278c4ed89e10922171412a8423077248d446f445d87ca11723a8c1f103ee2c721b8c6370d2a0dc239bd0c90dcf0e5c192414587320512347c3a901fd17ae098941284ab14c412a4443839a139c5ed816d1279108e2cd873684ab1de42cd844284a7)))) (q (q (ReplayFast.packedGroup 6 0x37c0d5833b17b62524161804f069e0912161c15d0e362b640d586a10e4a007430e84cd0382108c51a86b10d4e2af456b854f09c906ae4d8815d073a1c9456781ab0b861c6c56c85950e1a0b0c56b804f11fa294c1c69049146a0db419882c48587037c4d8815d073a1c9456781ab0b861c6c56c85950e1a0da45298bdb071a0cdc4a482c3058a0db41b98a35028e25f2162c77903e2080c39d88d711c61fb487881d90576034c14a82c485871de40f88203069e0d4c51a89dd06da1cec46b88e30fda43c40ec82bd0586034c50d883113e90da638d8ad90ef20e740f8820306522d5c19183470d8e1d6457e82b3065e0d244ee8a35143625241b68391057a4184607433b84060ca45ab86df15fa091656b86a7146906ae0d5835b06f225f206fc15d1362091406f8a52848b1c94567871b15b216541ce81f10c3a080c386832916ae0c8c36f875915fa0acc1978ad7146a1b0450d86a706da0e4420f8e3281bf0e341838725159e1c6c56c8595073a07c4100870d048a037c184833b06d228d461b836d0eb21abc20fc77904061cec72c88e3053643c450d82bb05650da6211804f069e2b5c84b89488677170c56c85950676412451a433b8d422b643bc81f10c3a080c177836d0d821cec02788d711c61fb487881db05760a4c06982c586c23e9c50d40df8c3a080c71a86ef009e1bf410082031c3238cc21180de848b0e3400e861d0e4a133438d8ad9040608041878e191c5e04d41228e3305ee3e9451a882b084621d402790ed0d4a2b5a122c203003a187439284cd1c5e2b3c2e1871b15b216540e080190c321c34350824505de0db436286c10e76133c2a788d721da337c58d87ed10de38ac71681db1ee23df2122c3f1105621d487681b9899e042a0aec1b902ba091416282030652294c18882e7861e38a2162c245037200740c7818906921af4535424582ba09140dc82030e7a0ca422e836b11be0b1417382ef11661d04101832908ba0dac16286cf05ce0bbc45986a116da187430c870d0e561b1452f83690a9e0db420f86a1003a333c19d441f8fde41f439c433b8d9e0e5410183290e1a107c83e833b09e613dc71c433b867613bc2768e48883f080c1948c2112ca05242218bb5098a076a19dc6cf072a1ddc0f8870d11d21f3c3aa841f1076168c4b28149127a0cec449441f8caa0704101848b06ca174c5268a81089e076a173c6cf072a11741b5804f16da187400e82030c3208043868a2b05ce108c35c86bb104e1a843958a5f099229444098369083e23a43f787550caa3e3c0ed861389ee2a0220fc59b083d0b16101832908ba0dac027861d003a18641008a61061e0c441628a4108461ae435d872b09920da45da42c58402080c70c861d003a004c30c82ef05ee38cc6678613176a0b141b481590d6e1caa46fc15d0372080c39e832908ba0dac30c861d04021cb435c87411167013c00e80130c261c2a39ec1b90c3a007430c818f03120d2435e872d0e8206e400e818f03120d2435e815d180e1c7e53c86c914e5117636486cd14c10dae57b86cf14b90da61fb85530e790be600e819d0311094e2ac8f8682cf12cc338415d848a06e400e816704a611741b4801d0c3a13245b682030e1a0ca417c8a6114a2294c0968443233223bc3fa815d23ca0dac27a84b914ae179c3738ee686d7080c3738ef282bb2db43868203065229848cc88e920fa0e5452982f9088604b4528801d0c3a13240f881c10c3e1864100808b039e05747798ecd1bfa3dac8068f4b05220a4c33c836b08ea11f4515904d028e295c0d5896482bb022c38684b905da295c415871f0fba297c0ae81b290a3022c09a80492822502a129c01d048a06e41298307031e1eb4721484d9182393a3d6c16d14d51cde09881351d2d179e1fb85550e79094e12281b90e1a080c5218a7906520e540af8a0104a63b7a0b3c45d02ce290c30c861d02ce1cb412281b9003a080c386832902be28040c48349064a0e242f3825394f2282c14d829904a5179e10182011d4e188c3a08efc82cf06e400e816706d31cdc0c7416788ba09145b681b904061c341948a6114a6466447787f505f2059c1b491e50bce1b9e04393c08bcf080c73b436988ba06e41018329048a294c221814d14563b7c12281cf0372080c1948a5302ce29841ca8b6d03e21c340458f6b201a0a44149836886d70bc4179903086d3080c19482ed267a20947b2916f0032080419c820d206237241b3836b06d203dc4f58b97043d0be65b68203065229848cc88ef0fea0e5471a81db01a60a6417c8a0688bb06e400e8307031e11722b2c9c91c4911767218203061a3b7a17cc20307323e9c1ad42458372080c38689b113861174194899d071e2e7c47587d1048a24cc29b8fea848b06e44e182f9135a11742b289b10e1a080c194899d071e2e7c47886cf0eee08042a8814d1332091418686e71d4e3b9c17b873d226e179a122c20306522674198820118d638d471282f321e20a4c13c8245132e264c4c783530c0d1b9e4d88203065226743678201061a13d475386e705ee137c2f3473d83822d1222ec1b9003a004c00c818f03120d2435e89a085f3270c4d881b90c3a00741018619099e132422e82f90e6626d425c86e706521cde88a86bc8dcf26c400e8203031e26743678ef3061a395222ec9c3136206e430e801d0c32) (q (ReplayFast.packedGroup 6 0x248454c89f907ca035c0528d50889f006407f844f09da26ec4d389a3135223ec3bd859303ee1e2a276c4f909da1dec5394443889e006430c9209091613ec25884430a6a29ca221c1e10886006407f84ed134e26a44dc88fb132e105432d80d91be513ee0f0801901fe113c27c844309da269c4d189a91372265c2c984150cb633743c544ed94ce13b450544f98a6a14cc54544ed83e20e4406e87c124a6158c2af8df0888726d45578ae11072287a1edc6090916187430c873115d22bd482485bd0ef614d436083db094212ac1eb84fa87b726fc0f881c11542164c62484e515910c2e0ae801d031e080c1d1818906920c9436f875902be075c0e880df0e320c2c22184f909da18242fd848b07b6128425584ad07ae113c0f084fb0bca26b447d859b03ee1e922f2c1f10d7a179456286b115651af653f8a0d14fa24442cd8391188117960f885e514322854358c59b0f1517960f8839110722a9c48a859b01aa1f0227dc9bf156e2bbc41c8a2689f317ec0e080190c3216149ef842a89df128c31644ed8a6a14c4563444f8b9217144d444438c12070430e814d0d821392185c15d0e4a1c6400e818f04060e8c0c48349064a1b7c0af81d703a2037c25b8cbd0616110c2278957131207c42e489870ef6122c27f88810f4e167c9ed8970889f00742f244438a6a05244c3430b82be122c0f9899f14e629d42e4877b0a6a168c91541d782ba007410186c703ae063c5b7818883af1b1c0e8920f0916037c0ae861d003a080c19481d720aa451426485590e321c94185836909f613bc0a4870d0622297c3bc8c7512c90c2e363848b04060804386830b061e38ac7168e0b18aa386427684f9011e04c4a0587dd14ea31d40d9441f8c321284252864a8617080c0f7c3291485075e36382030652074490780df02ba006430c820105f20c3c4ce81ef03ae13cc1858a4d083e03e407f84ad0966044c643441f8406368414c80d7140e24341d3831385a60ac2185c2030652006483c84a7140e03dc14c8da083af080c17c8329003239240eb8a4507ca293483c84a7140e03dc14c8da483af267400c91050962128c0eb8da483df074490780df062613f478141d7921a035c52641d183a207bc0eb82c38aae069c16142f9976a107c77384f51de5075e0f783f7003a0be40c780df02ba070430e8203003218641b283cb0eb617543b1875f099a2c6c1eb80ff06162ed40eb841f89ee13f477141d78406075c4fb430b803207040ae83cb06ca1d8c3af83d701fe18642ea8b1b003a1874266875b03de0fdc17c818f01be0c2c42688c113ee13d4797430b82ba07041e582f9061e26745268019038205741e583650ec61d7c1eb80ff0baa007430e84cd03de0fdc17c818f01be0c3c5228a070d620f9406e83131bd507be0e8801d05f2063c06f815d0382080c00c86190aaa107c66f836507961d6c2ea87630ebe2c6c1eb80ff03de26745268a0701ba0cac358830b062613f46f5430b918237d20f7c2030e0a0c34188932303af13d477341d182ba07040e883f7080e337a0e8c1d702ba0be422780df06d200740c786bd0c6607440f78535061507be0e881d70d7a18b40ae82f9089e037c1b4801d031e080c2218bb51c5607bc82a86672321110e1878e4b03de41e43338a250536396a185c24304061b3419b8e351c961be41858049117e1fb484b8933128617241f281db0886021c14c80e083a300740e8914516fa105a0e8c2f9127a075c52e834301be14dc4ce85c90d7a2914319862d05be05742278369003a063c1018201176a1ac42fc8739149a41e43338a070ee6121c1c883bf01a640b40ed804d03a21fc239cc3e51c711ac60e0836507961ac235ec15d05f2113c06f8369003a063c20f86bd0e4a290c382c203176a1b161878e428d7b037c17c836904060574227801d031e107c5da81d70382006430c86c51636153435e86d30e7212e43828ae48e732b1c382c6cd1c851af635e8a568d8b080c5da81c100320804721830f14ae1b141e590790bbe464433384810a9a103c31780f727ba0d3416e902c8da70c3c72a46c584062ed40e086b106ca153435eca51097238f2358ca4d133a00643b1875f07ae281c07f80dd0ab70a6c6d343d7840600641eb41d782ba0be422780df06d200740c7874d0382187410180190c321bd43588cdf06ca0f2c2dd85d50ec61d7c2668b1b176a2134187899d0da6293452b88bd127a3ec441681d7148a189452d8839140e0f5e15982b505a603e20ebc1f1061e123c29983e518c639247239129229e156c1eb81d68d63013c00e801304021a962a787051c0d113e0e0861d0eb631b4377444383b6473406b893920f2251220fc01d228a2d7c20b436988862f6c49942f982ba070400e820305f2013c1a3834506920624194875b06ca00740098633067715340ac42f982ba0e8c0e0801d04060c8c19281890eb61b7c1b2855503410b0e3a4863281bf05740e0801d0406037c0c7818907460d24192875b05860be41b242c382ba007406f818f04060e8c0c48349064a1b7c161834f067641121a7c633095e18ba19dc3c90c3232d416b82c5a7b6193a122c01904890b0e5a080de823f080c08f82b281bf037c5354245822e03da08fc11f0026080c00c82b505a2441403a414f8c3a08041bf814f060906ae705830f1c29037e0ae871b15b2) (ReplayFast.packedGroup 6 0xafc51144438c3220fc32641c38c3a0b8c377804f0d1a01bc1d4861908860d840e186308887013c1e490450c610db610182d505650b8e03785fb26be1a2403783a90bf64d7c1b6804f079e080c30c82e301a6157a171c36d009e110c57682e3078e0f3c2fd806f26be195430f861d09da27fc65880990b1913b61b6804f08862bb4171806f0bf64d7c32a84ed27b62a7a276c0a50b19110e1b682e3088622c43e184ed0ad2034c2cd85fb00de4d7c0e88469086207dc02781e1078e0f3c32a848b0b2a167c04c8b831566156c2e282448b3f10c430c8201190d166e1e383cf04022b4c5c18099014a0a3c4fa4595840214d42a1853b15a6252455e8b830132028c0528149051e25722b4c06f075217ec9af836d009e0f3c10186190abf0ac4277867489db0b8c1b6806f0bf64d7c1e383cf0caa187c30e84ed0abe27c454e8cb10132163406990bc8abf013c9ed44ed86da013c9ed84ec88870b8c03785fb26be195422191d315a5110e171806f0bf64d7c1b68535088619548e9804f27b62a72221c2e306da013c0f0806f0bf64d7c1e383cf0caa110c21891d30ab718645b28ae089db18649a84443886207dc24586190b7a164c447886326a2164c245861f0c3a474c4fe8cb1013210da171c36d00de0ea42fd935f05c60f1c1e786550c12122c30f861d0c3224744928443120632c4222864b12261c6449085bd0b2613b4458867c89db013c49381e109162ddc4798353069d110e49286550916186413b82c70c9e19fc25084a9114e19d448a891110ce3d5406981ae85c712cc171436d8bf601bc9af83a9003a080c30c83250d12037c61390bd028205741b087450c96080c10084a90c6206641344313859e0b5c62784a318a5037e34486090c321c2c8a4862f01be128c16886748617186432742e38c32129c17180eb0ce90b8e1018619094e0c4c33a424590c2164c89141d7809a320a0e8c4690032186407d84b30ce905762348019054e046407d40df8d12080c100862f0c5a1034134406f8406057406f81d10c12483c0eb830b06da013c03783290e16390c1b48c39009a047c206863100d2099412283a720f20452122c61907b6110c3b08c4f06c212843a2864a822b080c00c820105a209a468582b080df0db4027830b03a2483c06f815d04061d743ac86df00de0914171811509da13e616882b289db128400c861907b60ae45b2920886e7080c276411584060f5c1ed811513522854559877d05820dcc48a80d509db156c6ce4373949a28541c581f10402040416e8c29205a0d84299804d00d20d9c4a28c4b066a429a08ac3d707b6122c100837301b212c416e902d06c20134034836709da03745038a0d127214cc08a87d7189513b64ce8997137224cc1c582c10cb607d419a8ff281b313b44cb80d911f50dce10180190c3236846ce8da707ca114414d8da3141a12a421542e383a2483c185836d02ba1d743ac86df00de091400982e306e6497a276c0dd01ae241a1b9c30b06da0744907815d0eb21b7c037875d048a43aa171cc3921d6080c00c86190c62441425184a9056a10ac27684f90abe0dcc02b82e3122a196c4924373840633fc68183731a09157e1018837112a367227cc203040238c471182491a0d13b610182b5131e23fc4f089d7138e196c06b8da6848b080c00c8619094a12ac25984af07ae10ac08f8c390c4e09140538cff1a063414683837388a222da122cc31126d047e2598013211901be0ae836d0dbe1d643ae830b03a2483c06f83691872013408f824506e601bc03486270887110c4cb89a311f626e427689a90cb60f9406c8dec89db007400980190c320ae490487251341110e24580190c3207c42e4816d140e296c522890d0efa14cc06a8ca10f761e84433888f0886293425082b9149248242cf871914bd110e32d81ae86e70914026848b002613b41b9844302da281c52d84f900ea29142538533149a0454407856889f312c4251890d149a035432d8c828887080c00c8619133a265c11586310962128c25488fb135210ac62b4373802612cc257807486db0c2c0e8815d0c3a0db422183730616075c0e8920f0c12037c101832906d20d3c1a99007009a01bc03484f902da2914486862d094a306452644f989f226744dd89a3066e18b424584a5135213ee1f288a888870c2c0e885fb02ba006422144ed939605b44c74373861607442fd815d00320dcc221d10507b60e9c22186690c590dce0e8815d04060dcc1d382b105a20d3a1b9c3730616075c276844f141513b618581d102ba18741b6c75d06d9113e1018e35053236a2221c61d04061dcc1598b570ddd0f6e00c80f7094e03fa1b9c1d102ba18741ce830b03ae390c1b6c6ef11fa0d1c1a7430b83ae0744907848b01be057430e801d04061864386815f031e06241d18349064a1d6436f830b099a110c39883db20921de41b689b515ca28dc0f885c90a6a32dc19e86a71192236c44b89810b360524560436d8916080c00c85bd0b2a113c1b985350a6213e41b6910509621f8415a89270fda4734512437383e216542de87790bea20f462487eb207a0db465b8a330292258c1b981be86db16545638a3d06da05240df8986889f26ec4cc853506da32dc353910288870e8c38d93df27b6006430c92090916004c1eb80ff088612cc25786450196113c4da8aaf150e))) (q (ReplayFast.packedGroup 6 0x46348f18be10e650296009801900c617740e0854706ca12a40658287095e186432580c9070602641f981e1061606140be86a709160f4405283a90e320d841ac81eb01a603ec27c8655098613ec2c68aed12a22acc26a8a9c89f71a9c49388f3122a244c26ac5430b7e0912261c9210b1a2b82212c2c1059a241a1f9c1850c3200640e0806307a217742a38365095210ac257801307e6032c02780630bba070430e86190b361dfc8908b6b0736146496743f380c6186400c81c107a217742a38365095212bc30f861d0402192c3278c870e8e32c407d83c103d50c2e03185dd0382151c1b284a9061612bc30c82010d72192a185c0630bba07042a38365095212bc30c859b0c9e407c1a7418580c617740e0854706ca12a425783d10c3206141e081ed0cfe193a161c6dd0ee5061603185dd0382151c1b28185080614aa0d1cf9100c5061603185dd0382151c1b283d100322c940c280fb03cd061610183a50565029603185dd0382080c00c81851fc60e845ab8329014a0f442a38365164a12c415980fa814b018c0c2820306520e8419183470dc218ca037c46707e9018e0e0820300de02940d1830b06ca018c2ab83f307421c04192406380c602940e0830b06ca068c0378bff083a130c16183f387e6018c185806f0382187400e86190392062c21244c387e6018c05281c106160d94037861d003a18642aa8ca30392109661392cd084a11d496744258c32309c92b81e887e702940e0830b03432df41b2406380de130c1d4861d03460c2c05281c106ca10940d0801d0aca1bbc615833d00c61b1c0af855b14e50cf600e801306b60de41ba8152829f0d0c1f98c0e80c701bc1d4861d03460c2c05281c106ca10940d0801d0aca1bbc61586c702be14bc00982011292018c2a68e07128e1a8435f8719129a16f425c859109fe135443d888280c70ea461589530ef6252485e81c106ca14bc00989430c664f5c039806304ca13ec2108361067a2514632893b0b8a053c4aa878b0b4624ba27dc9430026013403980ed128a123c27d45658752155c36f8140898701bc0d1830b014a07041b284250986068600e841d0341109603780a503820c2c1b292cd0c321874613872d03d20ef41e083a10e661ac400e86bd20aa156439c93f111c21cec38284490de61cf421282770c8a166c2b28e151d1a49b474b456580de309c30e830b03d20e8437982030402159475392c31df91596100806f061607a430e8c2707421bcc7b585648e7b004c10180190402032414780a11ada357c7b58d7a8e77309c00e801304021cea382c01d0d7a415435886190c3a01bc613830b259a1ccc2ac81e907421bcc39680a503820d9400982010e0a1cee19d82e30a9e1ae40ac4739984e18740f483a10de60e940f381c106ca006430c91f7085631c432187510e0a0074009833b05c6153c0aa470584063be479d8e5b23da3d2a35ec06f184e18741858619259a1ccc05281c106ca2df42c246b7949a281c32e8a608d63186430e806f184e0c2c966873303ce02940e083650c3e00748dc8b2b20991a9e0fb81f511e519fe00c82d9059e03ea320c48d0c8119f62aa862c8bcb006430c82a722d51656270810a8abf164462444c38e02410a0e1c01d038506860c58ca30aae068220ec20327a90cee363855706d60b8a185c06f0c3a18642eb85e306161cac1cd841c83470cec1e383bf014a01bc0e0918d06160d940d181e8814f029c47f8c2d126d0cee027806f077e00741e3918d061605041a3863300de0efc00e83c7231a0c2c0a08345014a07041b2801306750dc607691568617187430c85d70bc61cca0e1c01302a9029634685fb00de007410182010386013c05284b10c62110c16e8269022e0722052c06f014a070c02786090c3a0074009861904020c2c21c84c306e2193435c87410e161bcc1d088fd02f6054a1b8c61d0c3219241b8872c898712a425080a50bf601bc0e0861f0c3a007400c8619098603ec0f581c90736157c39944c380de029422e84f90c610c2e05281c3009e182430e830b0de6166c38540a18142130c4f8430b8386013c0378013074223f40bd830b0b2a128c039859f8b6e18c22cdc61926e9165603780a508ba0e84185883f0bf6006407d81ea89df080c2ca445d84061864339867108d20e9425182b105a218c20e1c0a50c32070c277867083870294037861d0dd6070c1b582e31e4213bc22e87508b2b03d415a445d89f218ba1b5c20307424682171c45d06d62b5a0e1c1c30c3a0294375806f003a004c317856903163a242fd82030c32080431684a30ce213e417181ed077e0f04134445d88ba2b743658a528ad30e845b944f984060e9427c455b8686425a171c01909de03ea052c2e3014a1b7c346861927b60d3c316840d068e16dc327452d80ae14b2261c0a1098625720e1c4b10c59029600e81c30e3215a430e84cd04020b8c37786b9002616540ad40a1814a02842ad40a591ee02944b8456980de15a485e45958c121ada2b4c2e300de070c30e86ef009e0ea41c3836127ee0a1c08c80190c1217ec00984450195157e0a4904c8ab7244c261c4c3015a240a276c2d70c61070e3468619038612a432541c3883e1a3430c81c3095a192a221c20304020b740348268838701bc00c83a905c61d64346844301f62e9c2fd91e70332070a087c10f059a) (q (ReplayFast.packedGroup 6 0x191433840d9814609dc037806309ce070430e82030032186406c8645021e047c0f0829110620e9c60583990e8211241e885d90e662ad431885591646090c19e83c306ee0f4c1f9c6231e590f0e10183d30c463bb219ec20304020cf41bb8dc11d46021c2c1433d84020f4c75b41e180c6070430c86750ce632ac1e883cb229212842cd410f80de080c00c820107860cf40878291053e03dc14d8dc0821f0cf403180d90c8a07040f083d10c5a08043188741009e2dac2db804d0bb20d94250848b04861124051809909ce18741018619021e181c15a82e10e6611e42ac83f306ee2f4475143f384022f4475b433d8786018c06c8645038207841e8862d040218c43a0804f01461dfc1c485b7009a17641b284a109161ae404c806f0406188c1f9810f0c0e0ad4069833d05e20bcc487833f14e1043e5118907142210943f28bfb021d0fce101801905220a7c07b829b1bad0f4e0478582878703643a0831286ef0124593431384020df475841e180de080c00c80f9056a035406c864503c21d441008dc704ee1d0470092c31b71078600c80d90e3601bc10180f9056a03543228c590145047e07c847d06ed03660e0825506ca1a3412a80a30c32111432540a380de070430e82030032186405186470c92095408f81e101b20d9420f80f90cea1a0441841e181b2078216dc50906c90956031861d0c32174460a411f81b2028c324811f1262080405186490c8e018c30e8619086a0b5c12a872d051e0ef405241e1814619240e0861d0c320b64256856704aa0d920c2c1e10c59047e03181c10c3a1864254860d182a0d9206cc0a30c8e061403140a38402018c0e0861d0c32028c32282db16c2159c2f683bd04aa1cc4396811f01b212cc5c08365162a1f8a08fc669107d036630c861d0e5a1cc412a806f00c6070400c80f701b210ac20f866706ca121c284877281b3018c0e0858514120704282868d06c9028e100806f00c6006430c864b190e047c07b80a30bb2176c33a87511bc6035606c89a9122a035450a40a380c607040518365030b15242a3862c814708042cd861d0c3e1864325838519620b5c1e0806f190e006408f80f700c64ef40c289cd0146087e4cf890f01aa282a051c2010c32192c1c281c103960f049de811f190e087c6a58969121e028c532421f8402352416b83cf0382080c10f8249069e18c41898dd516d60f443a8421f8b7233e20c2c01324bd046670086231b8d01be1e9806f00c604641e181850c32006400981c10bba087c256842b003a3e445f0817d1a550f0e1e98119030a0f0c03780630bba070430e801d0032186410083f306ca12c425684b308563e4485e8be102fa1cb431686b923c50fce03185470a920f4c08c8185078617740e0861d003218647c890bd0a0e1cb42c2842b0c8618b21e9c42100dd087e1b2854b043d0dfe027862c843f048c09082dd0c21068e2a28154830b046403185dd0c3a18640f590bd07361cca0aec4d502b1047e1008385043d046608f801300c6177408c854b038218442a2801d0402099c0858e06823f01bc03181190a8e152c2a48545003a18b45c084d523c5046603780630bba07041b284b10966046408b83f2814b0b0c316406f80de018c2ee81c102ba152c1b2817d014a0064316834f094a1a2427c80fb034501be03185dd038205742a58365091605f4052861d003a004c00c8619040230e4026811f00de061435c8f9103d24b3406991f7077a1ccc250846317c2056c9fb8099121e04241e987bd15122b1454e885f11210cf648483d3147501be2ee83a900de07b636e852a830b018c2ee861d0c32309c966872c82bb018c2ee81c10c3a18641008185067a0dfc0f6804f0a921ae41b28b5d0e5a0ea416190bd02ba0d820f6c0a5002601cc26a833c80df17740e08365156a01bc9af852103d913569e793d8896b080c6a6830f1ab10cf60c284d5070e018c0e0861d003a186419e93f723c612d41d487330e82130a25ac0630bba135400e8185070e4fdc8f1825f0a8a0cf405281c10c3a18640f481eb09da130c222855b0e6612d427284690a324d7a276c74109ab0294009807300c617740e0861d0406186410093dd0a8a0d9426a86c1009e0cf439683a9217a0b0c0ae826918a50cf61cd833c89ab018c0e0861d0c32130c395873107520cf2261c54509f5061605280130032061406480c70c8e13b426141e1809e167a0c2c0630382187400e80130c3207845ae84d51a5615140c2873109f713042724185802608040f080a500e6061427d455b80321294342836d01f513560f080a5002601cc0c2820109aa13ee35c863289ab018c2ee81e116ba02940098073030a187400c86190e5a1cc41d490bd0c62135435f8b1517c21294255842a89ab07042a482c306ca19a40e844c3802601cc1f9c203040218b40278832870712941b285490c650d66009807327b10c2e03181c10c321d0408590250c9a15148b8418583820074009820304020d349eb82691a921aec69540a5830a004c185806302fa00740a98359014a0c2c031818502fa070430e861927ba072c8d8913c86b302941858063030a05f430c801903820f442ee854706ca12a4215801d002607845f091b283c300740098152814b0c2c031818502fa186400c81c107a217742a38365095210ac30e801d002603240658383014a) (ReplayFast.packedGroup 6 0x1ac05240d1826202a2060c1870a550296185806e814307c40fa893280df037c05280a100de018c30c81190182034434181e08233018c5b380a081bf0294050806f00c6070400e80130bb61d843ac80df079e0d4c1a681c281bf018c05087590bb60074009820101be151408c40df8382037c1b24255809e44820e1c25506ca15140ac40d18382006430c836502ce070c10180d082cf11a40b3811e81a30e645b440c181820704068836484ab18245b981c1003a080c00c861901be0d4c0c38255156a14aa12ac3d10a8e043c1b280f9095e0ac433a40a58142018c0e080a507a209542ed880a84ab070403180a50a8e0d9430c801907a212bc0508b2500de441433a8f5501bd07862ec85db0ce1070e3398181894a19e2068c0a100d6186434286710942193a052c175014302941df80a1068e03441e3806317460704319854706ca0d6c06040d1814a02841a3806317460d3a052c0630142457c5d1806b0382080c05283c116ae0c9428f850d06ca186434882c4814b028403580630382187400e80130c3208040688361072e03043968733038602940f0825507ea12840c042558c1a12bc32740a58c120294035806303820074009801904021304703815b0396498c84741e18c12464c18f852283870d9412f811882bb173c0ed40d18142018c5d181c10c3a080c00c8619077a23f4192851f02fe143428c836502ba0dec3998585038603420aec20301420ef4192806311fa147c0e0850d06ca14640bf8ba30c3a1864395858502ba070e25684a906b1057610180a1064a018c47e851f038214341b2817f1746006430c80d188560f442538358814b018c30e82030c3208046a483451e622bf418286e907021cb2050c06b00c6070400e80130032080405083d10bb2029406880cb094e0d942a2854b02ba478c7038d49069a455a0aec0d10382018c05083d10bb2004c0358019014a032c25383650a962f7c2a484d50142004c0358019014a0344065801d00c617640e084a706ca152c2a291e28227080c07782b481a303440e08063014202942ec806b02ba044c30c818082bb018c050815d0bb207041e8838303820f44318415d81a2007400982030402057464a901b04d10576052806b0c320b7c32740d1814a070403180a107a201ac30c815d01a2070c9eb86270c9d070e0e083c703950616101820105a209a41df82b281a3057405280a100d6018c0e0801d0026186410080d10303129432740d18bb20d942a2854b01a1057603180a10bb207041e8815d0a9206020aec1c100c602841e88632824b17641b2850908fd029603180a10bb207041e8801d0026080425083650a8a152c70393cf02b10286035806f00c6070430e801d0026080c00c86190402028415a83d701f20efc1cc83a701821ccc0528365162a04662a58e06814b12cca1240a38536378a050c01900de03fc03181c1003a004c10080a10182029405180d50966431408783650a8a15242a5863301a3099c70340a38142006403780ff0146282c14d820304020342052c0a1003201bc07f8201014a04645388a0b0cb6299a052c0a1018201bc03181c101aa043c0528125009e2dac1d5863105ba0d82092c1c100c60284060806f01aa043c31640a58382018c05080c100de0354087861d0c320ef40928381014a1cb2092c3c70382018c05080c100de0354087861d0c3218b45b5872d0e66130c1c3873e821f151c25883648183018c30e86190ba24f42050c06f00d6018c30c81250182193c00c80ff0026080408780cf27da03540508d570c46352a087c1c1003a004c00c837906b6072c1df80cb084612cc1b2854523b103060928313021e006403780ff00d6018c27381c1003a004c10182010bf2176c12a87510d6e0dec33d835b077e108c0ae86250e16189c1fa86c70a2213940ad81cb013206146e680c1053e21144f38ea0830b0c3414d8729132e285450c8a29141a07c48e1415d86b60efc3a880190cf61adc07f81c10c3a004c376815d0396032c8628185033224b20c2d1dd0386061403481a90c6506161018185053e21144cb893902c238aa0c2c01901fe080c195818483870c3c186884c830b006407f8a15135225140b0837282bb006407f8013019e4fb406a80a1096904961898063024a176c12a86430ea10496189810f00c6070400e8013040204941b285450a96111c0ae835b077e381a0aec01d06ea327a092c4ab0ea20e7416193da821f01bc031861d003a006430c87c9085610bc2bf872501b21d4425581fa81b315242a586ed030e149a060ca05146203744cc40a384020462035c06f00c6070430e801d0026006430c82010146036416c80c1017a043c1e8854709620d942e885db04aa1ccc322838506b6166c1df8399203a03fc092806b02a5043e05180d9021e047400980bd00c6070400e820102ba18c431680690a920d9412a86b902a5057605180d9021e047405e80630382191412a811386ca15143f1410f830a043c2db815d077e013c9cd836c821f028c06c81851e7a043c0898063038218c431986450a9209541b2410f8406043c15a418581b2061405180d900de018c0e0801907b603fc2ec83650a8a152c0e141a38a96068a0e1c0bd03850616862818482bb0dfc2db40d980c6007400980d90a8a15242a5854700e60572087c61d0406186441886810ec2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62405380630032186465483f9085e15641018d2f1a4634048f68d3280df186400c842f085615ec4228619003210ac0e0801d00262d7c5be81a309b634ac8f18549038a4fd403741a1895a068249cc01922a924de9fa81a28c5b004c31686330cd6061408980728fd7006430c84a30fd519f62ab867c9267153c37f85571c0d24c62b78a6c925f187400e80190c3234a4266492b83821eda494c0630382174c2c449278c3a00741f38507124b07240c449218d36132c58f92388dcb177c372489b8406226a48ec29f0151246628e80a8922b04d435786b31fd9244e021928092230e1c9fb490d895e0d92484c69b1eb215ec265472988c61ca2483c29f05363742455c655053622aa481c13b19b123fe7e58fab241523ee0e7830d06b123de18791b691e7018c80848e3a79a37e2450c69b19be1baa093c5a70b5a131a05dc3650a92153c450406585ba12b405d8065024d238607591a891af0c1c9d64429812a187c214843b11ad237e019813c91bb02548fb810f07e9236e34b8c3d0b521afa28dccc51dad0b6e28d82da82b749bc0ad48d7a3ee049c8cf83c123052306031904a916f211431c8725116e10aa21ecf75201e489a0fdc639087a10e40fd8b18916f117c30f48b380c62cea213c5d10bb2109a453c09521f5019e2c8806691371a5c5e1450b8a160d9220bc69d06ca105c28984cc90f704cc43d4895826a3e12448cba7046d1ede90787b707ed223e27a9002910704cc04580a890f715bc86b48619c1a00fc6d846e58dca429230fc57b0c3d211621e843906c920fe0968bae907b20f401480251a2920f66b7802719cd1b8e043808b1b611476043808b1b6d018601b806088db0fd41fc851d18110786236863d181a202c34181e10dc632244cd87170c9610e421e83f50f6f101c1b246e388da202c1ef87b7277200643718bc283c318f40f093b890772e8c1a58fd107ed06561a18194907300dc85442d785ae31f241bc0230446301413b82ef2169206604a83d503fe11d42d380ff03be161a407cee10ad63b623f5d2010a9a0d923f4c17b01ed1f96044879685a70c3c37340e7801e01dc03880e705a64302332c69b099213341f0821d0846126437e84d90cca2c5c206862c8fc732bc85683f88fc3010c22c8cd31f1d1f5e22984888f9f0c3c26247bd826a1ee627993ca8f4b139c85f47a1839e1e2e27a81768f0f018c61141b183e207cc0d84779805604f23b9c24325611d8e2ee817d03d11d7e2a581fa8eb714cc8d1406986a601a4803474987ba414a3a2c34d11351cfe2a385248c1f303439e84490c1d1cf631a8c508e7711041ea413d87be04f239cc08705323e5c3c4472d88aa0a7c5e840e382560a7c7c780e310211c96904872508591ca623983648e4b10f41b2471b803e00749d74719826e386a384c08f025215ac3d78705902e20ac5ee86448dd3022c0408d668d7b3f740f346bba2721e1235cc085007e2062348cdaf011a3742346c691008a1a32348c6911b3a00ec6764691808200fc34846b78a962f7a358cf9103ce17841fc4689853e1a22348c03719fd1a3601f803919e11a2601f92a28d0b009c680467fa04e4b0216fc30d05bd191e3dc882a8c8b023c13a40a38c8a028c6e6464585320a7c76d461f8aea0d9224cc6fd08461bbc1d184988c2317840e4460d8d1618ba303c3a10fd118162ec8fce8bff0c840c745ef99be1bca2f6c393193516fe04088dc876f07d41db455f8a62157a1ecc5a907b116f609d870881c3010407045b9a81a042a2dbc1312219168e09690da8b3f04ac9ae455b810e4b820d5c55b0355017e01d805e8777171c2f7433986720eea2cdc4552145165e04586048b1b02245a14583825e47d22b3c63527d10c2e31b830a8ab7057c97a450982564c8227dc1331f3d13b6099878685cb04c417244d5811a4c3a0dfc597037d130e09d85fe89830f7c9c244b5825a4b5a174c13505d105761ca815c886b0f7c9104425808a4c12211c6932621107e1d08cbe87df1a7466a43ed810e44d21e9c1391ead0f0e1d08c2a8763153c62d4383811e09c21c0c5d328050dfe1a38c8486f71a6c81d43798b4e3dfa1bbc54d18490dd609882ec86b304c4955433d825a3eb2195c1351f750c4e096933c86171a5497f42d98dde176c37641f9811e3e72029c86f1ee207e416c803d10ee04a4029808100190b6616c830b237e3592185c8770252014c01e921685bf0c4476f42d9807a21dc0948053001a485c0478e7c84d3022c74242378de61bb493f91930bba15241b2405390de04a401e84f51ee208dc13483ef08923d8c012802700a60b0c8df80111ade213c6bb42c380223b5c4278eac846f0b0c11b801125f10b0e16c8237004e000c27a8871102621bc00f801d02520b0c0298ea718463aa465281cd1ea637049b28129002e03fc224847520ea3a8a029c7c71ee200f4892830d00a50b660018877105a21c4409812926150b16008884e846f009c11b8011109e398211bc86f09ea39b47b28f71007a449402a830d046d09a6013826885871f1c7b8803d07da0c44029c05302e509a643b882d002204a4758884f272a3b6a12fc3a5073e061a0e1c01300e6044c335862c8233013402c805d1e7a4f5c47f40df84fa43c2052c08b02620ec47ba406f80e61352035c5d90bb619e2031c06f00c601ac2e8918080d7) (ReplayFast.packedGroup 6 0x12e42438655077621f44b48147145a1b0c3558f18877710e40318363217a079c20f8a7902be0eea21cc06f00c60d8c10185d90ba6178406f8a6b14da21f44b4843908e20ad450585e7097218360a48a688bcf080c45588e28873018c1b1806f0ba629b406f85df0bb204c430e80d5087215e42b78df105a61b9c84e8f42887301bc06f80d5003a00640318363002617844d085d314da1764098893b031e0c1c3738df70ada40a21a7c1c106ca12042a5855507ed07ee2e981fa837f018c0e080190c3217ec2c39208822b028c50540df8c3a007482d406f80de006430c8115085610bc06f843903f5037e031836300de299c08a80190c3210ac21780df141606fc53583f90ab20074009857b0baa175c53c86790df6268406e8ded127a37e40af84f3188507ee03181c10c3a00742c383e706c906fe00c854b03f5037e30c8019022a10bc215806f04060ad40df867101be12ac3af41bf803a018c0e0861d0baa161c1f3884481bf018c1b18a6b003a00640098619022a10bc83589a103e208041018fa720da27b415a86550c3a29e44ac8777072a290c379818f02da1b3c3ab8e351c4a23c413c830901bd0456031836314ce01bc0e0861d003a004c00c8891134204542c489530bce17545358a79037e256452186f3031e05b43678686837f04540e080630b12175400e801906c6004c44889a114ce186450586790df603746f14115803a00640318363002622444d08a6700de0704536860d0a9606fc2ed8365022a282c06e834f0ed61b743aa841527b629923aac203120e37ca1a7c1c10a96313c1b241158bb6018c7aa8c89074e1b7408a834e837f01bc031836314da299c00e8019002622444d085cd03821874101861914f2255c1ca82b51f4e3d544ac86550ce2290c1d888e911de3fd43fa890d128a132c61e814d02921d2c5168969145e06fa1d8c06306c629b430e801d04061d547fb870f0d8e0c3c3658a751dd229cc1d884ca921b057c7aa806306c6057406b890f19964314221911c8c1b007400c806306c6004c44889a10c3a13344a2818f12b6251c00e861d099a22444a2818f04061b7c48682b525b24144306490d928e01bc031836314ce29ac00e861d099a29b41fc806d07ca298c2aa80d503821864505829b12aa19d43b2890c928f01bc00e88910c3a13344a2818f069200640318363002626841018a01064a0e8c4ab489180c60d8c533806f0c3a25944a380d5129a1ac40f283a114862244186830f0d0d2536031836312ca29b40378947217a29e4533861d02fa05ec1fc8a6b0de6290c03686cf12ba25347a38f4e92bb36f42298e90929b15e42b78f42928f187400e894d02fa1332037c06306c60074009820300321864037894712ba25844b1867914ce268450586fb12ca29b4775895580c60d8c14c895492cb018c0e085d70b11258e00e82030c320ad412f8b8e92c3018c00e90bd031232bc0c3495d928e01bc031801d039a06240c38953195e256e4ab89598406186415a8fa71eaa2c84338495780c60d8c5338619141619e437d80dd12ab36e46f985791c09251e037806306c6070400e80130406006430c8947096e25343d58a6713422554536858912a6256c2ea8a6b14f2058c29b8957141619e406e89ee92af080c15a89510caa0eee1dd8a4292ab018c1b18a67003a00644a680131342255450580dd0c3a1564266895912ba290c0b0895712bf15e46d1495d80c60d8c533801d0032253400989a11416037430e84cd040618641948caf247619e437d92530af237ca4acca671416037403182030c3236ac6ed81610536290c5a48e0492ab156400e801900c60d8c4a6801313422544521816112ae25547224957803a080c70881ab1b32114c91d8e0e92ab018c1b185791c752546101895092a7018c0e090ba92a32d5c96c494d8c3a007492a8f910999251e0378619128a3e4485e81e507420e9433c80d500c60d8c00e801300321eac5358a431416059414c8372928b0354031858b06c60074009801914da2684312893b0ae215bc726883f1be124ee49d856d1bfe073c72b493b9bee073c728462580c60d8c2c58a6d01aa189474c8e171b7e04d45d746258c4a36dc41f8e128c4b15ac09a8e11175e36d206ac0630b160d8c1018ee914d901be03183630382187400e820300321864217806f0b0e32a42ea85d707f2062449d86f301aa0be453540d59276035403180190c3201bc654801d085e07042c385d703121d44312493b80c6006430c806f1952007421781c10b0e175c0c485d50bf21874009820304020ca45ab86eb25b2013c33c88fd077a126449d462580c6006430c8ca907f210bc0e085870baa15641b1861d040608044a282b51f4e3d54338906d1642189437982e31c4a38546d4813125de08544f6494580c60d8c30c8679128a0a6c505494580c60d8c49e89438532282a49dc4e5060a0562091c06304063bec73a8ee51de23d4c71840d580321864215801301aa01cc21781c100c601bc2c385fb12760b7422081228ea32f6c186836916a5035649d8063003218640378ca9003a10bc0e085870bae06241fc85d50bf61564009820304023ce433c936d01aa24f43a8862727ae46fc59b493d840637b46fc8da723da375249dc01300ee24ec86286309277004c03b8063003218640378ca9003a10bc0e085870bae)) (q (ReplayFast.packedGroup 6 0x1eac08a80a11f2226840918a4302c201bc0e083d114c61764053861d040611841b28549028e282c7aa908103860464376824b19fd051e03183630142070403785d9014e11841b2854907a2004c00c809b003a1eac08a8f911342048c521816114c6080c0a382e7089d051e53986550c3a1b1c376866714e20b0417141238136018c1b18013003200743d5806f038202841e88a630a8204547c889a10bb2029c1018caf12a20ca43708a7914161b1c53983930b9e0d0c091865508c23fdc1b288eb0a8a40f453486f713d21a842d981791459048e0318363022a2544505820301450286101806f014e028423882b508d6037c2f081150136018c1b1816314160dcc14f82990245028608a80a7013601bc03183630c3a00740098203003207240508147096e24bc264855907021fac3d58a6b134229940b18a630a6e172424a8e0d1c52367c62e81310532029416985a12455058e00e80130032058c3d54147822a01bc04d81470382029c0df8365043e0b6c243861d04060b8437586670ece0c8c1a3862e85c7126c5ea42e1803a004c100804f0a9e1bfc70342db8c3a1c04377421f8382018c2c38147003a026c0e4811506c6080c194821f14da290c53581ab05f21b4c187856f1cbd087e5ed83691291051e00e809b03920454053806f00c60d8c0e0861d0026080c00c93b907ee0ad40cb915d0ed60ca417187ab14162f6c2274115813601bc00e833b00de070408a83d1188e045403785d90136007410f818703d60f041df81c107a20d941b88549028d045603785d90136007410f818703d60f041df81c107a204540098201205a1084039421f80de07041e880a70136004c10f84a7094a06fc03985190c620d1c82283c116e5087e03785d903820f441b289270a1a152410f825f868e18ca10fc0a70c32006403785d90382018c2c3842d06ca15241e88013003a080c19283bd078224dc0a341ed80923db47e441478136004c4854115814e026c03781c1003a080c15a8f5505c2097c23881eb06ca06240c3850d0649029e04d806f003a04540a385fb2352029c10f8188814f01bc494809b028e128c00984a700e6045410082031e72029c0f6806306c6080c6968d0f0af2349a10fcf55003a080c12f8187064a1b849ef41ed80de04540a384a3094e24a404d806306c625445c8834e828f080c08a82b500de19ac0e0814707a217648d68364828f07b406a806300de0454840809b06c6187400e81470bc206244a887510de64924426414783da0354031806f022a420404d81c1003a080c240821f03920fdc5008329032e1d441718e42822b026c03781c1003a04540f680d5028e0b6c19dc61103110b6e2ec850b090107b603780630382187400e80df167a434c240414780c60d8c037809b022a051c0f6830d003a004c10180190f56290c194821f0bb217840b1ca6b02c6268210fc1c10c3a120416d86eb032e0fda0f6c06f1252018c1b18a0b14da0a646d18d990ae236aa0a3c11500de24a404d806306c6070430e801d002600641e590bd12c240d48dc84cb01aa051c4d08a0b14da189449d829912bd051e30e806f125200740e08115079640d48dc84cb01aa018c1b1830d028e32bc521414780de177c495411580de24a404d80630382187400e85fb0c12129c2518147022a258410f8a7b0676491c1a781ed167a1d4406a434f802601cc0318363003a006460e87ab14c60164487433ba7be01ba10fc1150bf601bc4948063003a0ae410f923b0ed5045603784a50c3219cc08a421f81aa01bc494806306c6282c14d8954822b018c1b18114828f026c03784a70026128c03984a50bf6080c10081eb077e0f04419409b80de007430c809b0bc242f48d481e7083e05f48728147069e0ae42528672828f026c85e861d00de17840f3817d083e1bcc8d4814703820ff410f836506763a1210fc08700c6080c00c8619241211842ac821f1cea39e473b829f26cd087e03183631285026e10f809b00de070410182b505c219ac238867d06c9087e04d814700de0ff403183630382080c505821f05320a7c2538e7503f611c44978a6d06ca39cc2a5855107650ff60a3806f00c60d8c0e082031b5e282c14d8db908e211840fd8365125e29b42a585511b6e0ece53584b914d1026e0a3806f00c60d8c0e0861d003a004c10180191252026c4d08a6d141607c42e18391087236d46df81d91b5e30ec2b585610fda0a6c8148db901be2cf41d9834f07a236cc24584a7094a298c3d3890f14e20ff464144398136018c1b18a0b00de087c14c84a701aa037c1a743b388ee11941a7409b84060ad432a806f0cd6018c840892906c6007400980190c3208044d08a6d14f229c40f88395076610c42c984970136243c8e988b110ca10dc1ddc099190d0ece031836300de0a440a38449003a2994250834f0bb2037c06a8625031e0ecc18384c51b69026e031908114f2080c15a86551eaa3e9c2538ccb01360d3c5318a430bb21d6c535414780de018c1b1861d003a051c4948a6d077621f44b481490996399a08ac203056a04521ddc06f0872051c1a784a5003a186485e91a903ce107c339817d21ca0ae20a3c06306c601bc0e084390c3a00740a383e706ca080c23082e10229051e21c806f00c60d8c0e0861d0b0e06fc53683650a5e152c2a885550aae29ac53483f714e6) (q (ReplayFast.packedGroup 6 0x282c44e8fa102261984175890f05e60cfa086c06306c6026c5358a430d9a14d4050801d040206440c58e250c46053a02cc0a100c60d8c04d8a6b00de007400982030032080408c80f501da0e840bc8a0b121e41ec0bd82bf14f21eac3bb839300b20c945b9804f068a27340388a730e3e28b402b81bd05e6347a02cc06306c6026c53580130032007408c817902f61eac29b806f01ea282c1d0907b14f20e4c2e380ed121e0afc2f080a101a6070430e86c725a6065c531849d00b204343dd83b711ca22043a984ff096e15742c38a6c82330c1c22480a100c60d8c04d8a6b00de034c0e0861d003a004c00c89a10b92046483d8a79072a05743f887f5110a23bc0c286c725a63fdc02788fd0312155c394847912522cf406a8a6d00da0a6c3fe80491eba14cc09a84fe830b00741019117065104660318363013629ac00e8019002626842e480a100de034c30e820307120ef41df83a3073e076c53c8a0b07b603dc3f687f511de0464194818903f6110c2668a6d030a15542ab8632830b01bc03181c10e5211e406a806d02460a6c27981d31d2a15c479f411994f21ddc53585c903e2018c0e0861d04021b1c9698ff70cb229c43138423139a0c143a582bd145a28bc9f940a180c60d8c04d8a6b00de070430e801d04060064100815f01420c34521832916ae04640bc816302ca0d242248929167a4b4c47e8a6d0aae30e41de839f1cca11e450580f700da0a6c08884f5051e072c6ca8f3f13da25a4056878e82f3080c194861d184e0e84375804f0645059600c817901fd0466031836301420c34521806f0382006430c811902ca10bc2c385d7127205e61cf83d682cb057c101806306c602841868a430652026c03781c10c3a1ca4969804f0aae23f41d081628233057c101806306c602841868a430652026c03781c10c3a007426481190e52153c9694119803a1874266857b00de070400c8619030902860af806306c6026c535806f0382006430c80a1023205e40b28185885606848fb41658136007430e815f014205e4264806306c629ac03781c10026080c00c872907ce153c3d592d302ca07ba0bcc06f0136018c1b18a6b0232004c00e86192016070430e82030032080417c8587037e10bc1b292d3009e24ca08cc61920161874101801908e610bc2bd85d70baa24e417c83d7073e1bca050c06306c6026c535806f0382187400e80130032035459e84cd0b12259449c89a107ae05b41cf8a42813701bc03183630382007400980190c32026c50580a10bf217642e885dd163226841eb80f9077e0e7c521811902be0584186893f01aa01a40d48aeb0c6630f412a411980c60d8c05085d114da17e430c81c100322c64101811901aa144c7058e370ae238b208cc06306c602842ed8a7900de034c00e8019002617744d0815d0fea23bc3f7885f0bb2026c50583d714ce046432b8a71073e290c1ca85d114da16ec18787530e1e29d43218a65091a10542c984328233018c1b1809b141602842ec85dd07ae0e7c52183bf0bb629e400e8019002626841ca85d114da17e430c81c1163216ec03780d304060ec477588ef061a1fd40ae40a180c60d8c04d8a0b00de07040508365023212cc2588117030a18c208cc06306c60464533809b1416492c53c806f01a60074009801923ee03e448781dd09f205f41b689cd0f56051e53880570cae320a08cc1c101420d94245806306c6026c505924b14f21ddc03780d3003a004c00c872907a2129c25284a109de1624531890f14e229944d08a6d03ee0b342c983950b9e046449f812520ee2e0c3dd87ed03b221f44b485390c19049630c8201077504660fb854100b217d43e28b5a8143018c1b1809b1416152c2a485470c5a018c1b180130032007404d8a0b249629e40508a43014e18742a486ed0a8a01bc0e0861923ee149c47084cb07ae16241de89370855028603183630136282c1cf8cb302320f5a04dc06f01a6018c1b1801d0026080c00c8291013632bc6598a7913420454297854b0a921eac539834301420ca40af815d0fe21f440c940a1813601bc1488019196603fc08a8119077a018c009801d0a9615142ec80f707b6070405041198a9207041e882030232097c19141198a9207041e8850d16e618ca050c6190a0a04942c3842d27ea055204dc29100de018c1b181c1014224fc2a5809b022a17743b183650752046208ac1c1003203fc1ed85d906c9026e0318363014224fc521829100de0064186822b013627340be8353088603da050c06306c6290c1c5829100de070430e801d040206440fa83350142061c49681dd264a29e43bb80a706ca045408c8589061e08ac53689cd0b82048c28c86ed1cca0a6c1498ff711e243c41b3827d05ae27b2091c06302460a6c7a885711d35048e14d8f44814f018c1b181c10a1a141c2a4858714e629b43658e851e5215bc78d40a180c60d8c52181c1003a004c10180190142058418683111342309c2ee80a702320d942828ede8233018c1b18a79052201bc0e08203022a16245368eeb0df6196453384a514e1045600c8619114e118c25680fa814f309c037861d0c32035480582370a5102861018e2901370a6c71f406f80c60d8c00e80130406006404d811501423e443d589a10246290c0b0806f056a282c1b9829f05325002037c09b00c60d8c0098019003a) (ReplayFast.packedGroup 6 0x643a687770136282c157806d14e61bac65989a103e2173c1ca8ff711d623bc472903d0fea05740af8323065e0d241a288350f5628b417a8c0e80db0164037806306c6026c50582af00ae1b1c32a80d3003a004c00c804f0dc223f4535815f0b8e01b40ef89a1072a4c6a036c74d00b201bc03181c10c3a007400c861900da133426485890a9e1ca4215861f095619c2036c06f00b243bc031836314d61d340e080190c32161c53681ff00da02841b2846902ce117453384af07ca298a050c04f00ae007400982011265026e3a680570d8e016432a806f00c60d8c0e0861905220e4c0e8867908ea11f4494836514da17047fb88eb207a1c04031836300b201bc0e0847d06ca015c363861d003a004c00c8a730dd6152c14187aa80af0164037806306c6070430e801d0c32080402b8bab14f2026c5058fdd03a219e41c9836508ea03b42978929121e29b40fb82bf0142290c659841d14d62cf4197804f068a3994539871f023228b2050c06306c6015c5d58a7900b2186404d867900de11d44948a6d0b82282c0e08fdd03a20d9429783930ce61954050830f061208ac7fb89cd11d6189c81e86f914e50286031836300ae2eac53c80590c32026c33c806f08ea24a453685c1141603b448782bf03a23f7432a80d3038200742f680d50d9602ec539409b80ae0164037806306c6187400e8203074a026c0af832903d2290c2ee85d7061a29ac87784cd05f1026e031836300ae01bc07a8a6701d6243c24980d3003a004c00c809b06d610742b487ab009e273453982c90a59026e031836300ae01bc07a8a6701d62eac53c80590caa034c0e0801d0032290c04d91f701420d946518a63014e29ac3ab91bd035d029e031836300ae2eac0538a788143018c1b18057175629e41c7806f01ea299c075890f092607dc2e580590c3219c43bb865501a6006425784ab14c610ac532896514da164c122875b0a8229ac0be893e8137018c1b18057175629e402c806f0c3a007410180190bba175c0ef8a6b21de13348ff86cf109a0be202bc05900c60d8c0e0861d003a004c10180191342015c53c809b0cde32241d385f90bb6175466f8a6b030a280426691ff14860be40b6830f1099026e031836300ae29e400e80190026268402c806f0382282c07f80f707b611d423e8667079624a4852876f14e214bc5368a43077e0f0416085c300d205843d6854b127d01a603183631486282c1c880590caa01bc069801d0026006410081db0fe21fcc3e8881f05460c2411589cd088640b45b187aa80af007400c806306c6016403781c104061d34034809b14860ca402b80ff07b611f41b280a114d606242ab871e8143070402c806f08fa0d94031836308ea24a453685071ccd015e00e801900c60d8c00989a100de034c10180690136290c194815f02ba1fc43e887f5072a1ddc0f8805904020e7c50082a7064a2dcc0bf83c7009e0d144e687ab14e628b42a18195067242ac02b89ed12d2243c05e828e8137007400c806306c6004c4d083950b9e1d3402c865500de034c0e0861906221b3c365815d14d629cc3fa8549009e23bc08a811f02ce03bc1b285d123fe0ec2034c01d0032018c1b1801313420e542e780590caa01bc06981c1040608047fb88ef0fea05740ec815f025a0ca45218161061a05a43d6893f1d4e152c0458115023e0a4403480a9139a082410685ea80b301bc0318363003a026c53580a100b2037c086876b14f2044c0b28a43031e1b3c721411380c60d8c06f810d0ed629e404d8a6b02261c7c367804f083a290a089c0df00c604343b5805906c6299c037811303ba3c8453c86fb0cae0db4538411381be018c086876b06c6016453380a11cb607a41d286fa821b037c02c80a100c60d8c04d8a6b00de187400e8203021a290c0898a790d9e04942eb81df099a29b40d58e5f0ade3952092c06306c6026c5358059021a290c03780df022629e436783f914ce028400e801304060064100818f134206ac7128e4b188604c404583e90152048e10a82172169044e03180190bc61db41d380fe81bf016404d806f0c3a006406f810d0de6178c3b483d701fd0436037816503be05e206fc6c700c60d8c02c8a67013601bc069861d003a004c00c80df14f21bcc3758165074205e40bd87ab021a238411d836d121e051c4e6410d80c60d8c037805901be29e404d8a6b14ce171406981c10032282c07d86fb07263fdc476886b035e298c258855306c9037e03180190ee2492c3474059813601bc03181c10c3a016406f86f32102177c83d83a907b60b6c1b240df80c60d8c02c8a430142026c535806f003a053c53c86cf021a11cc2f080df01aa063c426410d80c60d8c04d8a6b00b2290c0a78a790d9e171c3bb8113021a01bc06981c1032e298c29981930e520d9449481230916129c25284a114da282c4878a7114ca04940fb82cd0b2641da0c9c06306c6290c050809b0382187400e82030aae153c0c584c90356397c72a85871261053e2ef876a8227018c1c4838f20f629e2086c06306c60164539810d127e026c5358a430d9a01bc0e0801d0226063c07a8a0b0246067439441238136018c1b1861d003a24a459e80d5024629b208cc77b05ee0bcc994411380c60d8c04d8a6b00b2290c36683370892028410182010356389471a8e5b02623d8414d8811102a)))) (q (q (ReplayFast.packedGroup 6 0x7d60098c3483df004c66041d98026405a0ebc0131695074e009821c8043004c01041d1853611440df41cb80261a641ee901683871d64341880b247a112414891a50383204432240d58a3204ec06a84cc837f22749ab41af825e50620d5c08f00b1058e228848880bf39f40b18e611cda06ac25b858b1d0e15ac742805f090639ea02fc0131d0a0c3c09a8e870ad60f7402f81af178506f61079106835f0d8c047900d17d20a44092405f9d0a0c3c09a8e870ad63a043a7923309ce13c427584f7238a3834688920307f2483c1fb8249004e48140a783fb176636c402f8629187e306c2c788ac835739b40b18e7d1cc239fc0d48e7b1cda39fc7428e871cc20c3c00983e10c463a0c34b8bc3030a3a020d4c01307c2188c74186971786130c74084b51c19068660690ad24790616024829b08a2061411c419784ee183a0cac517014d061633187fe803b00741fb41639d0a058c736817d1cc239ec0c281938c463a0a0c2c10b099e0caa0bec013167639fa0bcc3fb2789043e218810e82cf139c7d141658a2e206c09d8ff082c7051c74186231cc1051e1ee811e824b48f43728c0c823f004c9a94115862e0d8492d902a8227096c2058174821f09dc39e40e982ea15cc5bc40b5805e098c8ee80b522ca2ce407493ec821b0f1c7f440f58026090206fc0130d360f8409d8cbd064248e406f86f281e3175439191ae81db004c31040eb85de0ed2072c035109d037e2ea91af0e46188206ac01307c2199410e8723084502ce009802d1682066461a8fa3074201c4798832501ca054c1e780b3256102f62eb8b40817701049a640a78d2e04ec7f887f6803b00741fa40a18d36402204dc01307be4e02037d39b10161bd480c406d86ca29ec20283f480d3004c3bc406388920d7a02dc08f004601660fc90f90f51015e28b813b098d013e5e38876803b140c23c401984fe46da009c06f00c60d8c0e0861d003a006402c805700da026c3b2876700b607441b2801314e2199c07f8c270a1a1594078401380c60d8c02b861d00da070402c809b0eca01bc02d81d106ca3f34534852f1486282c1c586c701a6007400980190c3219ec160867508ea24a453684cb01aa0c3411589cd0142243c07682dd1342170c0ed80690fe2013c1a6903d14e627a451640a180c60d8c0368a4300b201bc02d86190cf619d423a861d00ae070404d876503a20d947e6801d1252132c06a830d14da1df453487670d8e006408081f7093e4fe42af850d14d5016e031836300da016403782a700ae026c3b387650c3a0284078804f0cd229c405380eb121e034c32a80bb139a070400e856506ca186410091d3190622c402d87c314c62e0c25483ba8177075c82240a780c60d8c02c809b0cde299c0508a6b0b8a015c3b2861d00da1d9c0788a430caa01bc06981c1003a004c00c89a1071a05b40ed87f310d606bc5318553220a0d92050c06306c6016404d866f14ce19a453884910efa015c3b2806d14861b1c32a806f01a6070400e801300321b7453983370142268407c81f10b9a0e340878a63118a14fc45f88c910ce1fb444b845b03b2104c2b1858914d90286031836300ae026c36e8a7300b219bc533866914e212443b386c70caa00740098019014e1d8c5ea87aa8137018c1b1806d1486015c36380590caa01bc30e801d0026006430c8a790de61bb43bb809b071e013c50582a7055e0d841b380a101d61d8c07a890f0f56299c3388ff90c4e2734353833511e20b2487840a180c60d8c53c809b141601b430e80570dda1bcc2a48a43071e1b1c02c865500de034c0e0801d0026006430c89a1023e059c2e780ef06ca3fdc533851111de32a43fa80d5061a3242036c0570d8e016432a806f01a6018c1b1801d0026080c00c80a1075e01b453980bb195e32cc53c89a10136173c5058ff7055e23ac47787f502ba057c1918349257a1eaa036c05700c60d8c36f806d14f102ee050805700b2018c1b1861d0dea1bac05d90810cce282c1608a708177015c02c861d0dea1bac3b380a100de018c1b18203003202ec0bc832301fe0d1c33489cd059629c205dc06306c6299c02b80590c3a1bd4375876514d614d405086c70caa01bc06981c1003a00640af80df14c602ec0538189220a15541b240bb8c32282c33a82bd0c522732053c05900de018c1b1866901d629c4166890e8143015c36380590caa018c1b1801d002600640508a79195e1b7c5358a73014e0f0c61387ab063202ec1a181f5184e057c3bd853500ae01643b387650d8e195403780d300c60d8c0e08a0b03a20d9405e8a670bca17141b0836701be298c5af854d0b0e20645348a6d01aa12e427f829721e2222206fc5c507ca06bc4438500817b07d4613815f0ef6015c36380590caa01bc031836308ea199c076892914e2243c536849f05c6157c531854d14d1029e031836300ae028453c86df14e632bc535853500de01643b3801d0032029c47e8189017a03fc07b8667088618ba05ec0570d8e016432a806f00c60d8c00c866f0cd2299c07c8a71088612444e68bd30681029e00e801900c60d8c00989a100ae028453c86df14e632bc53586c700b2195403780d3065e0d243d58163014e0e4450580bb8cde19a45338a7109222f52053c5c903b61fc43e888928143015c36380590caa01bc069806306c6187400e80130406) (q (ReplayFast.packedGroup 6 0x113e31f83df0887087c759443ba4061f7a21cc07f010a352a20ac875109213cc8e3436f812a0f7c1ca41e7819a18fc8058eaa835b139c0e68b40819b03347fd81ad03ce18fc21c80271a660334049841507be18fc0f381ad06de10e401182930bf207ec94292c908ea3dac78b443980920f7c217d0a90b6e3c640e98f1a86df024c31f836f085610bc2bf843a86df024c239872908760dba20ac0cd0126105409c87c8882b079c06681ad026210540138de1175e10e220ac63f026201241ef851d0f2e205c10f90a90b6e3d8420a8f4c887338f412f8d3288671124080878487b711242ac91f2835b03340f38093006218fc10683df052606b4219420d80920f6c416914e835b04cc02481ad061a13d49e58fb1105a45bc10682e882b704cc26784b902b510ce10f8e428767485c5f840cd8766025421980cd1b0216043e481ff0276360c7b58d5a819b10cc1d9809503ce012431f83df0266214441e81f51ab60c3427a80cd05d910ce0f38049026209fc03f8029085b1e5c40b92c088433ec49e5441f8c463c6220ec29908390ece0f380490c7e0f7c1d98d4f005216dc8548de703a637921d9c63f07be0ecc098841e8767079c02481310765107e169821f1b0d107602485be882f012422c8cd31e6d10560f78f4a880b504440b85b71ec2380a1edc4f317e10eae01d804119e50da602280411b3d079e1ec83db06d2009c3ef85f903c208a431f83df1182480c59581e7056a0eac1dbc6231a6d0da61ec83db0fbe17e40f083690452480c59581e7056a0eac34683df0c7e23041db90a91e3d0ede04583b687571f7c901863f07be01a48e292db0a9603b493a832904ce48c422087210e3a1c9c32883ab0efd0ff63118d8487b70f64595863f07be0f6c02088c107cf188c6f243db86d20f64595813303c208a431f83df1182028c31185bf1b090f661ef863f11820dc21ebc03b19e90f2e018813c878700a46be43c184fe49121dec0451c710eee01d8d2e876f504440183b5902e503c1058fc687670a642df43b1808249141058738875f04dc71c4395805a00821c1c139224d0dc63118f0686d318fc1ef8371118208741c183688727188c6fd4383965608241c187df240633147b58e548707022c0988cc5281637f40208797070300a46c043718c7e0f7c460821d06e207843118f4886e7102c88e437187be18fc46083698c463cd21a9c2a10b190d3e09d8416866b00c4149425788aa094e1508bd682c730f40b18c7a83ab0a6c2d141cb89be042a0bec135025a384a0b1c4e704a501b6096802706a5017e341864c80b7058c0be805f1cfa016c73d806d1d0e072c70684f5225e2ca47f78e81254e36c20e5ce871cf612dc73e832112d60a445c5933321421144740406d82c605f4730805f096e0cd40c9405b82fa39f40b184b700be072c2c58e671d0e0d8c3788e0d07ba04d40478e6118ee016c6d886b110c21cb45d280591d020754014802725c608046b28d111d064b6c03682f7111a11140e390b5179221646018b7b09a21904996405b8de2383409a808f1cc20aa497381e9174a0da402c805b0052009c6b28d11069e090408882570efd0dae2b58f9c85b7024416d436982d205ac7f741cb8396058e0be805f1cfa0da474283711d0e1f5c0b184891b620dac740437182fa0da47308e85026a13cc73e86231d06042c26784bb10e221dc409882d07e2084c89642a5854a44fa1b5c44926f90da67308e7b02fa12dc02f8e7d06d2162c733808f1d0a0da47438363026a0dac7408677022636c4688836d806e009c1a0436b8e9e4d9c60882910fc640aa1b4d3bf03250d9e87c908886bf09dc148838282fb05f473f434fa5b64b9c22287a2866b1a6437e85b90e821b045cd904882fb0cd40be8e610c463a0c37e834e86a700e41a0434f89be30f463d88db0a2216221a0c08f266a466c054433ba75a4a648274339919a452c7ce4335866a05f219bc4511ec6452c99640df8a32037a19ac3e10d360762173c577229905f60be8e7e80df11241fd806e82fb0b9c0be8e6100be39f473d83e1066a226c0c943359d0a3a1c740874f08a20b842ac8c3d03250cbe044910885cf0b9c73f430994f611b2173c2e71d090c1612d93b685cf05f41738e6085eb009c68842e780be064c73e808f1d0e0f7434b889b09863a04706874f025a0d748c484e71056471484c8d1085c71a5c07a42e190b64cb216ec04716150b6e018802080bf017c73642d78a2a4da2164cf651ee21d6431d80491f922fd418382911802433c33c41c185d606fe5e488270d5a23620d4c29b03a2070202fc1bf035212dc2c5805f1cfa398473382c88597139c84442c986c629bc0c98693059239ec40481f71d010b260e18e0d061a12d441f88731d024c346d841c38dfa1a4c0e1869301ea3264290866d0845070e64c852125a506a602f8e7f1cc239f434d83e103ee3a0414d8645102207440d48e7a837f017c0be8e611cfa18dc34c80f51cf6012404781c31d02114414d81bf102204d47e382150f110b0601882408027004c46f42bd8026239a09ec01302790a4e0098fc28507004c445425f80263dca12ac01307b1092e00984c0848b004c8b4424180263de211dc013177508ae0099090843f004c810421d80264bca104c0132631080e00992428403004c35141fb802647f20fbc0131785) (ReplayFast.packedGroup 6 0x1f1c148829d052a46240f9823d20560c1c28482e502de139c29b82f107ee04643158ba889f32c3403690c304b633ca05cc41300b602e46e08ea9161a386205cc0b90d1a47148ee8515089238a401f8ddb1bb240cc86f40b98262023c3c687d909f238dc6ce8571017206d227cc08f02621e5c40b827304ee0344148800d10ba42a4307851125d213e416b8dd68a233bec5868dd48a1b389c7128d9b0a1711549204501832e09ca27fd13b1a0113e6714808f025a247499a83111bb113c63118edc89df112412644eb8bfa4eb48ac904e80d718ec877867900d61d642934489811a04cc24444cb962609ca264c4e718f512e614880a8896715b404693ab208e44ac1ac44af826e38fa0dcc27f0bd5007625984af09720074066805b025202340dc44af819a12bc02d43b58f121e5c7b283b4895f007409c801d097212bc00f8623023e3c62257c421095d131e016826723e1130622883c4890f04d424344bb8492009c66b44ab99ae083c3e544878f2e205c41583f108cf084c139445d8076023c217c797102e4362206c06b0e910f4e2679166869f156489b401d896600720dcc049028d0076217801d019a016c0988049019a06e41a7808d090e1a741f0863703ee087c2db8f20869f04c404583e100921e5c401834f03f634c4124940f08b90d3e0458797102e35fc13f8f3708b90b9e0488020822f0b9c34e83e107a60d3c0fa8117081a2e22217c01d009212ac066805b1e1a02340bc433581220cd20bcc131028f1e5ca0540d5848605e200ec8b301aa0f7400e80cd00b612e404684ab1a6600ec21780d10c760a6c78b40d581aa188c0e58f0681ab12ac781401d895606e406a930923ba102c8e2814708ce1a7400e85150afa15dc2d7863707731cac1dc873081ab033402d84b909563c0c0dc83e103f635f434e808d04fe04c431192c11e0e205c40a87971f4201148a78e3901aa3c2225cc4ab019a22cc78644ab895612ce06684b18842016a255c0cd00b6214425580cd00b612be09984b106e2080c9728bc7095d12c62b681330216502c2678bec895f02340998f071a6e4b9401d800c8957033402d8851019a3c041ee8637095512b634a85b90e864e62255c8c10201115e34a80f4889b13cc5ca435f981a0d7c39e4067889a115c29c8066893b0a441e2449b88a2285a236c46d1c7108ee11d91dd08162e24959911c837303340dc805a84e318dc8129399086219ec865410f88a602243418299234a204442a8271021e182a24ac67b244512462289370891704dc7214489801a21749b8448788a20ce223ecc3d0f4a31ea0c0c63b0eb2060465544798c463902238c1f71c7d11b628c8f08837b1e247b2830f037a482a22ec8f31e1d06e645981b8889f0f246a494048887145c5a042e78d3a0b9a0dcc1b90843085410b85ea883b1ae48009286882f08541088fe488130a645e8439387ba1e1a136c1b710263382101c40b0da106e60dc8de10262080c0dc8049053224620dcc20304da03346ef80490c4613b40dc8de484db09b41014373860e418a136c133253e20ac40b808500920a6439c826d040e0fc2101c373040637ac1ee811f072510163118f4087b700ac8ee91c51672176408e848486e70334101837287830f740fb437380824d141b94203878203346ef8ddd07ba080c01d86d1081633ca101c637043e15b404781330452003442e8f93265a101421884490e7a080c605883087830214020837385320342123c3071f71079e34a85b8828f051c20f41018c463c42070c153283e0562066c21d019a038475740cd82020e0c066410182023fec066c0e1019a39fa080c0cd1b62079c0668d6500821a742c083df04fe0f04094812d099a139c706810111e6105c74041e781c2033431f83df1ad636dc13f821f1d2e0c3c43641018d3a160440d8e7a81c3079c730813503ce0dcc07080490c7e0f7c10f91bf24620f6c74240e188ba0dcc04981e70c7e091c0008003000a008c17a8db104be383407084f502023a042109397088504061868b7081c339ec23287df0542069c20480732236040412180e108920fd2123c37303ce18fc1ef844f048e04a46d880691a2209244038803109246fc22489130839091e0f38373089e01243718db10f120a641238e81237e1a0c22491a4848f1164123444388863a12227c44f02520f2a227c465237e11246d88247853601040439245089e3f1439c8789017609f41c688a5048e1ecc911833f0f09119673d81e11d010dce1b981e71cc10dce0f38d6506e602540f3863f00521194024827f010204d43c6921510264f2c79b84f31d023a1423a88c688cb0dcc22ec1e70c7e402c73d4373826a079c1b98d64883b087c74243c1805209fc04083c10f2e205c79b8db903de188c6dd437386e6079c20e8db086e70dcc0f38db11cf6359470681e1005204bc740827f0ab5113e043804105321ed21b9c1e706e636c473d8d651a22078413f8249177e3a021b9c1e71b6239ec6b2804103c209fc740920d04860dca169c0871239083604a83df0669079e22781e705a60254066863f041a3acc04a83df00460a4c0668e1b1ed61172227c1e7009203342db844e88c702541ef829283cf079c169446188b21f848318b3488870f7c3c342d38262033431f83df1b860b4c221445d8f0e3ac20ecc69903b1116e70d81f51079))) (q (ReplayFast.packedGroup 6 0x145434d81392476422c20991af0baa1bcc183816500c2000c1c28353024e0b5a155c06107820184155883d02ee1a6c0b285150006104c09c8c6918f648ec02d85890baa1bcc183812708f10aae75a80271a750a868208277255905de28682a100c2008c0bb8517078237a46d88f831f1643dc86f42a18556039403081770a820a822a4c7cf1d090b5e16b8d1085430aac030802302ee0a847368f831f16461486f45439a4600946bb42ab8a1a0aaa2a0c299000a000c000900d060e240c0e691850f0102ce09d851707ba02ca286c1770887145c8e240b388863e8c63d942101650aae030841300b60aac21289411d66009c69c42ab882601840bb805b0a2e00141fc82ab032a112448180b9060e0a72212d1191d3d05de0bb8d9f084a02d4212817700c203946e6833d0987353c0128cf2884b05dc03084251b9a370c1298de6884b104c212817700b6130c6e58dc90ae2493c3a781131b8d130e2108060884b05dc03083c199e6009c6e14247848e009c0148ce2848f33bc0128d4a82ef091c0bb80610782390c203c023000a00041878e9d25590f06123817701ca38a21c2cd5b004a34021a9cd3b004a3622123c83f048d0bee69c80251b0d0b5e0128d64848f05dc12382a181ca3b82123c177016a05dc1238d3900c2104c0128d8718d21ac474291b506c6073c975424780c2000c188812701ca39b20bbc06102ee091a108c00500020c3c108821720e6482a123c2471c35095612d90c284a70c340028211042e41cc212417782ee01841238eb50006104c02d81cf0ae2049c3c9831108aa3b42123c4130961089609c8020824f073c093417787ba084c0308005082605dc7598f291e4a3e9441587dd00b615c491341778622018400280010826016c1b186b1039e46245ce88250fc620ec3e38bad17521b240bb41278ae20d6205dc30f2559018605d8061024e1a6c0b28d9e824f22cc05d812700c2367c6f18de91bce41c46d8844921b9049e05d806111e60f0434b8635024e367a053c803102e4c4a030c08f044a018409680a7061a0dec02292dc844b22cc0538225011e08a405185a2844b0f7403088530d2e029c096808f008a1e5c203422187ba22ba05dc8b3044a02ec110869b0a2a0224053804104a611541508255025248ec2ac8fe70b3621543a68f65048e1bca12ac69b02ca145425b8f9d1c8a15642b892bb2471094e34d81651c7d08861108413044a0954053813120e20b5c22487ff113e3a0474282531d0d0b5e28b920f20e212142f08903060e3ee47404255844a02ec053825504af04c4706425580821f944518e3f1c86095c722413f889204fa112c3dd042602ec11081310c6a049c7064221a5de029a0cdccd70486301417787ca817701840538089008204b418687e510061f2c17780ba82930bec11240bb80820a64110924480c322cc0a4806101760b5a0c4c3dd0425020e0418d4a8293052403080bb032a029c6cf84b51bc5052603080bb0292029c0448195062614347114149832a022405381491c863c8415085a28293022402081bd025a38fc72285e906a502ee1ee821300c30184053847708261a6c261808908f20a642d140618826150428b84c3238a1854093805b014e08a483884130a2e483c24285e112063cc46468057027606240a4819b064a0e5c5ba8191060e112493d83fb08ee04c4046804101764874622885d00c2437c1248ed2824f41c4901813b0a2e0f743418a7b024e1cf42b3864b070a095402b454188f2029c23b8089062511e623c8e1a88ef0f9c6e1440790060c340228cd70472090c148817516f248f460684070e1611dc1df876e85573f842f082ab03d514fe85c82268a671554492413f8ae2437c42c8fa111a241fa05cc0b91d69029e05380e5027e04c4736434b806a42da09fc0a701ca04fa193d09304a208f41cf85fd064e0d2c5bc82b6827f22cc053813f016a447c6e6413f8a6604fc006885d1c5241c42248e6d21be3b8209fc413027d14de22490de8a6b0b7c99a45339dc237345868e6c827f022434840b5827e0f7401780b50041029e45980a68a5f14fc454423b826e08ea16ec12f05b914b62de90708a4f18e4392417d826205f228ec3e11135144e1f082bc8a2304dc87444ff8946181227cc2d10e890076102801c81b317e406c41f183e21f021fbc1312815034604580d085cb13c474f429da07e437a14ac13100b5084e34b81f68173188c79340a7811e104c05c85170276029c1fb83f91ffa0fec224805b06c604c4861824303f2084c6e591c51a4200dc03080d1123a06441488ed3024a062a109c13b0a2e3ff430a80a107ee18a410982ab23f207ac3b78cd920a219ca109c517026204ec90783f91fc2323466c818900ae0c1c0a681492082084c5ba41f9826207ce86f87fb10b205be1488fa122c5046675892411d65029e05c841300b604c428b91c520e2029c22481191b823aa46898571006e07e208cc1191bb63bfc41c8d2c823304c4047857121be1fec0fc88590fb63e840da8fa501b6375a05cc41300b602e4098811902de366c1a090c3006e096c67e416f826205bc1a090c30072096c677416f8262023c209803f25aa20bc974879701a2217477a88170522140208cc6b1023204c41a090c304b613fa08cc363023213e46f441198262023c01f87e5039e1e24068882b1ede) (q (ReplayFast.packedGroup 6 0x41c422481311f9620ac7c590df198a3c8a05cc1f9082622cc030813b0142016c05c808d026215c48388449083621647d088d124ba3f2c38986af1e4910a614d814e83f307e4459805700c204ec050851721de03947708edb1dbe41c422490dd1cd906560ca806083f3104c459805700c204ec050851721de41c4224805b03f23b8476d90dd1dbd07e6209806120e2016c2248195116607e405c4403888601821fccf130a363c3a1a5ceb1198a3aca030c55100c1075e0eb8ed6864f0f3c159422580460892189c03b1a01018602b806121de143c23d88b301673034644880a80c302cc72180b300c212d4790414f811e19147b4900c816701840598e3f198a3832059c0610166053a129c1390695053e1fa8045025a0c3c7ae83130536094c193406180c23b7c0308e2900c222cc0a7831106520d8c5f58edb0e9e3b820a7d36b029e0fe21fac08f011639f21bdc12d008a4ab413b87d2864f3c3c7588e81011e16dc820827700464ab2171c12d1dae348c01c8534843b1d3c7ea406180ae19dc030412b839a024407f406180c238fc0598061025a3c3c7908e81011e430c0b2918904b63ac441590991a69018603080572766039402d4061816622cc1b180611c86022c098812b02cb424c94c916c82573914095855f1c3d04ae861808b0caa1d3c0fc857108924d9c1fc83f50cb64dac3148c128167015c237939f0a06143c46e860323ba10a2030c0e5027201847598f1300da430c12d8d3880c3015c160812b06220bb4415808b201a0a44820904f107a1e5c01c8d1504fe339a02bc0b300c2145c901920f22fe187c1b284dd00ad02ce03085090166059403081e10a9506263a7835c816702cc201832682cb01841ee81650d360b8a0b2c1650a1a15220b2c50d0312087403081e10166028c296869b06f605947148041026209ba296c52d026214cc76f854125dd14ce4a08ee10aae3b6a296ce291282390a286c40300c202cc193852d109d142634d80f4831315440c44485a17a07941d086f288070dec42780b28313100c0c4883f1dbd06261f180b300c2078410e84030146057c19482b506c606245d58f91179e2ef43678bca8807057c19380b2843b08740304189856a028c363850d1cda0624232406180c2100c6ef445f8262030a201c45f00c2100c71d87cf132a3c4a22fc83f080702cc07280611dad075e7b58f0e8313021c20381d481eb18e407a40e388be100c1fa40c380824d8a059c0b303c201847568061016607840c48100816702cc0eb80611be6038c6e340b383ae02cc1bd802300c212147618ed1018614b4711448583ae1214071c62301c63c7a242c1d700c23c3a0ebc4850166003c28481d708ee06542bc41d780c2075c6d14509890a057c2848533090a11dc34b85771b9914ce24280611bbd121605985630ace14cc24245778c7222e2242c567001e018470f81d78a2e0f749079071090a32340eb45638166158c2bb85338af214b6008800f0a2e0594907927b20e21854235852d0a66187a2b1c5770ac5075e02b85e103ad15de05985678046159a171c63901d9038e31c82e28167038c05985771d61030e0618e688aef15dc6e084b51b3604ec0508dad198a37222bcc63905c611e2061c12d010a030a2bbce9f027202842b4ce61063b250475940b381c602cc09c831d1bc515960428312863b3a0476d80a112823c82059c13901c602cc18e4509896a367a18ec0a10a9502ce0718509063a0f7405080210ace01ec7c78817016604c42a4c5491cd902ce97791091a4602cc714431d827a105c18e44eb82620b4a071c4eb01c6367c0ca847689d7142427580170c722104235924d116d13ae27580e31166028475a8e1b20e2112408c44eb81c614242758565027638fa2b2c13d1c7e3a046c1819516123c7a275c0e30a1222cc27584b7259113ae1ee80a1027a008403d856509d6390c7428d87032a2c2479244eb89d638342abc55720e113ae098924107ee1124884907109d634022b2ce451d0e36240ca8b091e4d038e28480e30c7222e434b847681c71594758813901423acc0718e608acb14242b285688ae704b404380c28ad304e409683dd014204f40108f211b0601ec188827f2081159628481390ac9159e01f812d05a5159601f812d07ba028409e802100f60b4c0968029053e40341888d868a1304e4284456380c2157a284c50900c2158c7618ea30142016c6628ec68ac7142403085630aca377c03083dd1dae0104050802100b63c4c03d8131037915960138e3b1a621e7c05945638a12018476b8561896a3c3a061c03f0185157e71d81950201155e22492408a1304e402d88b300c20f74050802100f614242ab8ffd07f21a5c224855f1d863b1c6e292411d91157e03081008aaf145c71d4509814201842ab850909ce3ff434b81008aaf3b0c76380e31b8914266ef812b007e155c2848797102e0c447c78f448aaf057c2ab455b9afe00a4756455789d605dc7878f1301c70c440714551827202822a5cde71b62028c6648dcc8a2b0a64137450d85be073c5cc4061916601821c2c4550d110c7674f80291aed0aae19e8d9e82ef1a1470d406182ee14548e2841302ee1a6c0b2851500c20aac1c284c30272422c6348b3d09b60c74450862b0f310e16155841302ee1a6c28a81392116137426d8b3d063a2284315879902ee) (ReplayFast.packedGroup 6 0x55c74f42dd8afa3abc730808b05ba3ab4190c45121e50b762be800102523984045834b1d3e3abc029863f05ba00f419d8d1485bb04a400b83b280a7000409c8eb11d5e3ad4000812905ba000c029833b026e155a029cd15026e386c73084f500a631ba16eceb51d5e0464730808b0ade089416e8e9f1c360c844b5829111064eb48b0442989fa062208cceaf1d6a15f4759874f10f63982000c0011d61045e2938575085503f634b84d92391000608b80010abe03f46e18451011e0a7c70d852d0b25000608c811701fa00046e18429228a139c3f044298ab21cb208cc0fd022e00042288eb51b8604642bc872c822f03f400081170852155c047852d067510a621485568a5b04b470d442987c20b9c2968e1b025a0d02173c02305ce20f219cc08f0675045e07e800106720f840118021012220f408b8428867303f4047841300020ce402d8131044a0cec74f4339811e11442098d15007a10a414a8338885311442098eb508523a7c02d80df21ba3aca214c42910120c3c2ac85671d65168e04a8020844b0124112459b833214642b38b410af607222c7c51912d6159c83585fe844b0a6c068416f88b249020a5c519029632f207ec0011d5a03f470d83e1096a3a7c0b78225012a39849528dc282df163c02380691ade02045f18817025a05ba2c7c4b51d3e169c2c745938fc21e040b6900c8b1f04b42d1858e81fb166c0348d6f010203f42c980230456370c14f900d00c21f8207ec59b00d235bc040859301fa166c0348d6f0b67020419d459b8b36169e011813d1079166e2cd85a3811639822cdcd15007a166c74f829b01a239822cdc58f0b2704c4730458f9a2a00f429ec7970a8100060008eb080a3114c29e40019d5e00040288e1b008e13d42c98ead011e163a2c9ce1b005a08ac6e1841d1cc1155e70d84b51d3d00060008eae8a67022c19d400180021144209808f026a016c248856d10b21f6c823889506e70dcc0da436f826a0cea000cead000201420d6c0950729000609a8e6106de0004011822b1b86116414f8781035a1f821b7c08b06de03f674f804901f90dbe299804306de370a299c08b001a02a427582911b8625ac04a857d0a65014675880510aae14b40478eaf1c3613d42c7cf870ada39822abc051011e11442098eaf1a2a00f402d84910ada122442a8f871ee23d941f58055281e3a7c2ab81cd0f25155e27385ff0af90146756858f0aae34546e18e61053e11642758f8f10223dc43d980508b1f3abc09a83df012a00840118d151cc200f40459411102e20ac01e80d11ec20a4417690fd1d3d163609a812d1c41162609a8eae8afb3abc2798eb28af315642b345778ada223a265c56d026600f4047802519a2486427d87db102e132a2b3c5192471158e2b5872c883b116414f841c80a30fac02887848abf010c0238d9a8aaf010c01e8cee8463009411845518ada2f422a5c56d00b5152604a8729263d150640b816f84ea05bc3c8453585363d6a299c639279514b601e804719f9146e30f851789b6242228acfdf1ece201a215c639012a1ca4422842a89e309fc8a942e385c600741b681350826013c27885151a723ca401d856b0a2e016228ac413009e0db409a82e309e200741b681350826145401d81bd0a2f023402d4515861e04d4209804f1a7615ac04780c3085221cc679930d1a6913c60008003004e06f469c4457811200dc02c43f988ae13c2171c5150826013c691842506da04d402b83dd07f20b8c4078e29035600dc6e683351aee09fc33f805a87f30fe428ac36d0826143e7e0805a8a1b0a7c01b85be842300dc3f241bd842206f205bc683016e1cf2184c3090e790db61b6850980ae3aba1b6c0570826016c1b6808d0262142401383f722f23b62284c413009e015c699436d8826016c0468131009e015c1b68d331d5e4b2484c83f686db015c757841300b60234098804f00ae0f74699836d1bc219dc78b82c11b022c2413f8f192582047c40b88151e3a4264468821d1c7a1bc478d436d80ae104c0278d3302620db2281c135080d11ee6cf845f808214521bdc30d06f5101e020939d080e1e52027c04f016a016a221c7af102e20ac201cfbd04e50fe61ee811f09e1095646784ef2659075e2b5805882cf47149d686e10609044e02092af178a441a030c30702cd013e0278061016a3ab2050c30d008a0a82027c0a1003a100c03081351e2a4714273811318de013c788411380c2028400e8229040a044c6ef81d72612070c1fc41d7845238ec0eb859f2786156a089c01d107e250471d81c31e25028603083dd1dae09546ef81130de238ec35881cf02ae015c2c58e67014101ae23d806a8807018402b8f0c87b702442d385ab24f10956205825b278a4dba101c79b25ed018610180b5011a015c757825500c239ac8ee8449083607e67c583f6832b20b47d891772415044e02b91c50816477408993b5275a096c827817f07b617c2093c08d061a049a05cc21108bd02861b18ba480c33b6400e8eae80af018428b8057273e02e473e805700c204ec050851721de02e40ca80e507f1065605c806102be157c75640b983f2015c030813b0142145c87780b91d0a3a041878428817307e4201805700c204ec1ee81950172091404788b3014204c42218d391e520bec01d8571230a3e72221c1f91166015c030851721de))))) (q (q (q (ReplayFast.packedGroup 6 0x48f4827874d00ca351202fc63703ce1d041bf805e8637014c143805b07ea04d418bc3f7054a0cec69842c1811a0fa2152c027007a5042151c0271a610a1e02982798002428418382ad228600c431d82a5247a3034341904f0eb21d8422483610e8e193414684ad00b6411c68c8ec71d8a00f4423406589e61b5a029d3a100ca014c13c85e884fb042c27084e3085615fc2a442798062076e9d8841e80a7014c01883d903b6014c9d0803100460f7c08f802d0c460fdc04585c12821076e01880530c460f7c08f8e8280a74e8403285ce8063014c01893b30bc900c60ed803100a604648508307055a04a4176882b104e3e2c4098f0d047b023c28041db80a617a40ed805b1e3a3c0c78b83f71f1602c478641db80a6076c0458e7e83b700c402985e9026e172c09481db1c79089619d8d3283b73c5c78182251e35014e029803103b604a409b823d009e016c1fa83f71f8234c484c8e3a847b3ab43848eb483b74ecc029c053006204a400b80d303b608f47858cad1e0215ac047805b07ee12cc13e87dd1f1621d40da81b31f264cb47df80ef8b920e342ce848d01dd08f6018805b1cd6022c1fb83e910ea3d7c27a92c683b7014c01880171d5a3aac75a800121420c1c2598fef09ea3822077c16d0a6207c2029c05303b600c413c80110252005c0778e7b0ade022c1fb87dd036606dc22092791a5e42641d740ef8022005c91891bf0c7211042ac84730b0e10fc2d485ab050e0a3432580c901de08f48158cb5060e0c5c18d844d10e509f699f83f684f3014c0ed8031003e3c2c743862307ee3c9c43a92310c7215649e38f5f09e63ca2031d23100c646fa029c1db0062046413c805301360ff40948029010200642de8307102e0dc409b93ad24322f8c680405384fa35946be8d8700a6360a13ec5bd102a234413e8f091e0a438473d427d8b7a2054468881710ea204445a812909e202040148be3091612bc9c183cd21aa1d3c2ae853b161e1c4213cc1db006204a4743853309f9076e01885cf02330ab485084750c7a10047ee86068063046401885e5276600c608c81db00b609f4151803121420c1c04582c1060e0cb46c7857102620bb413c83f6865b0c1c09880188583365c13f832c854700c478e808b1e060a8c6c785d91b290a8e2de88171f1604c490c833b1a8202c46a3427d8232076c02d85e91d82399485083071d9e023409882ed105609e64138f8b1026233c126c5370499076e08c93a100ca17a49d0802d07be0b6c7818e7f1a6616ec6c041b1811604c421641a1855a06848504119823206c49d981db009e016c045856f02660b042ee8fc107ee139c3ee81b5039a35fc2cb85e283b706c49d9805b1f823c520d8c36f0232076c2c581b103b6016c045856f21420c1c156865506c62f342b7813301a608a41fb8359208200643ee8875072209f413c81b321c60a8c2ce87e6836304640ed803106de016c2b781331ad20fdc3ee8f8b10ea06d40d981b118de438c0e6859d09ce0eb42ff858307d2437c26a848d0c0635f22c1c1330ade06d471d84f502da00646c543ad87ee21d463790e30a6204cc2b787dd036616740da85c9039a06c47c580d30bfa0fa486f84d5091a180c7848c331b1a2d1c2c183ad03e1180e29884e70b92073400c8b09060e05b481b818f18c517f678084e709ea13cc7278d930b2f063c183801886df04640ed836f00630d8c2c58091006200847338a6e86df13f4749836e83b74e840118031005a13f42fe808b0ade04cc06983f70fba21d4a0881b5036631bc871862302d6167429885c909ae21e43f681db02ba0e442cb45fd9a2239ec6b2803d0bcf04d4217c081085d13f67438f0b1b1234ec09984fc823304642f385f580b617c67e08eac8bcf4e7c27382559cc2177475a41199d6a046415485cf2142484c88583071cca04d412a8eb7252a387a2e7c0011d5504661b18eb5026a04642c58e650bce428402d830704aa173c75b45e780023aec75e874f0f06179c60884e717561db418d818e82334e840328eab02323ac22f6c065274117a60008eb88bc738ec6bf85e31a6104be097878a8bcf19540008ebf1d7a387487f81888bcb0db478644f1810213c22f1c08104fe20322eecc6f19b621c4183881326ca40aa12ac08f05da20ac4138f8b102609522ecc1f90161175622890dc87d30fdc7c5887526e23efc21083e92821173e7648ec709e6336a2e6c111005601c22e5c09b083d171e1fb808b0f2e0cec2e0c03d1a6d13f604584fc8b7b020486c45bb811604c427ed21907ed0f5627e86d51561019604a8475055a01941ea45b981363c621e6c4f30799019607d80650479169e142864e8b4700ec02c4593806e0b4a2b3c13b0acd0c1618291c527622e8c9d6457da77e11da2bcd307009d157e68f86f119f9155e1b68ec08a9f0a6c01d8882846300dc11844578ad6115a296c16308f1149e2a786ea89b3235c176443987c204ec2d143b387c20cd2041c08901050d7621c879d1ac1014e09a805285bb023416e434b804a35ca118c07d0461014e2b793828003000409c8052844b0c4427e835c80a73ac40008053003e3abc112834b1d5a114438c8cb91cc10d2e066863f27923a7a112c22500060004094857d1d660d2c188835d86ba226432e900c86971c6400042dd8ada3e1a112c00100a60b7400f8e61044a) (ReplayFast.packedGroup 6 0x38c08a8131025a05a208ac12101de045407180930096052c0ab91bf2462174c6978087006e463c99b858682d3089470740e38096038c09080ef02bb04d4781412180960dc2071c0e3022b4eb4827830705220416043900c81c7012c07181a1006e34ba071c24d19d101b6025814b1e15012e08a804b00ae3782025c1150096013c6ef8cf305c601b43788d9e815f023c6a9404b826a045411f807900960f04371807919e602bc1128d9e815f00e484c8540809701e407181e1026a091c0908d4f045209fc00c85bd034213c41838817102a0bc4179902b07fe46ac3d888d1191e0a3c1c48b9b074e0e94057938d17262ee4596816902ba1fc43f6804b020a20d211fc115029637a208ac057022a08fc2f2424d806e009c043824c847f021c09a823f004e00dc126d1090a8108fe08a804f0a1e34c208ac14b022a078402b823f026a3c5a11fc07903c2021c126830720560a4413a823f102d093604382ed105608fe8848d34822b01e408a805700be34cc01b84eb1cfd04561268f8f102a3e84408889d102e01e4071829f03c2021c09a83f105da44247d282f105e60c1c815823f07fe46ac647825926da0e245cd83a704e234dc37e8693022909c669c874f0cbe0cfc599424d80ae3c7403c8135053e021c69d91090a1a205c4518d8907da11048df863904ee11249ac4183985e05fe09a856f18de0dcc176416789ce336a03cc05702ce471412d93ad08164ed40c1817f00f218c403493ec844b04dc1e5421d8c6e115414f808704e209dc1f687d5102210c444e849526e903a612d80e92759052e10e814b1d5508760a58225049a08740a58f01054a016a126c14b06e108964598f02843b052c755814b044906b691884410e3a192a0a5c1ad0296015c10e85f50aad08760a593bf020206ec171414b9d1e11dc02b8e8f0c7e005c420844903c2076c0a5841e83b73ac409b8e1b0d1239820a5c63f002e210423584490252076c18280871d1e07841be829f0fbe1804747820908761edc273814b2462009c01b877483b73a3c09481db060a08720edc1e10c4609320d6c57d03b606b413cc0570bc906b60d681db0be906b60ed804f035a4efc1ee86231e3e3c443c382e2835b4efc02d829f026a021c7e081ad054600dc05441db84f2142413c805703b509e613c830503c23ac41e5883d1cc213ac01b8d1484f30c1409a8087043a009c01b862304f21f7c30085f90f6e139c9c387a884f34ec40f0824d86fa14346c2421da7620eda0d6c1351f82350c4148f8e82af009c697414b9a7234dc6808d110d72191c8be412b8696346208cc301193d02b60188053015a0f840ab40ad806204e40188053050602b4098812b00b502b608c80ad0296011c095803107c206840fd83391afd0686014842e829700c408c805301be04ac19c8e3a825700c41f081ad0231037e0a5843901bd0466029803102560024005812d0232104c06f852d1c7d04660188053025604b408c81a08257014c09580310826037c1f082e725520d02095c21d0256057c056803107c20b6c2f1412b8256014a10ec053006204ac0d0c0df1c7504ae01881198d360aa404a8639124215d42bd842b0ee218242828527121102b60008053050600c2029c03111660684029808f043a0464209803100ae016c09883f70fba3e2c7858f051e1215c486f80ad26ce06d42248d7d052204aa10ec053011e0464209805b02620fdc210833b0f2e00f469d8d350baa34e208cc0310272068408c41e7811a15c4126411980a6104c018805707c2000408c8ebd1d7e0b6c6b8805b015b023c098821d0ae2234c46a87dd1f161e6c0d984d5015a4b0208cc0011d75014e01888b3006204e40d0803107c20b6c029803100ae01942ad805b1ad204c41fb8797067634c401e8f0080a700c445981e70c4600c408c81e700a604ec31c805701de09e4720837d06e210a479341198232079a13cc3e1057a3c9208cc0312742008c02b81191d060dc409885c683cf014c01880570b9d046601880ef8c72144a032c0011d6d014e08c85ec806300c40298b2b00ca155c9df836d08090196018805307ba0764077805305c60192077c06500a600c49df8b2b02010196029803100ca2cac28740658062014c5958eac80a7014c03281e704f200c49ad90a1060e0464156812901de022c176882b1f16188c82081971e8109e6850830702320ab40948ec1011e0a1c82041e780ca014c2f4841f26aa00c2077c11900b50196029803101de0194850830726b6046400b81e700b612cc1f941e7802e3adc2598e6280cb00c400f878721420c1c08c82ad0252079c02d83f5058201920f3c11904f103be0298129002e034c2e781e7062e32b4780808f00b615b425983f70fba3e2c43a81b3036a48a49b88fbf01de12f218bc1e700a6173c094805b01160b0418b41e780a6173c01881e7044b4ec41b841e78b9e00c49d8801f0c7e4f2409480170c463c9409b8e41008e10541fb8e8280bf009c6994053863608940f3805300be107a18dc1e71d5d0a1e176827710563e2c307422583ce3c0c02981e70bd23c34047805b02620fdc2108797007a089202fd0952142017c01841e78062014c02d828703ce3aac1b882a58ada04d408584cf228212f42188871263a4092143c0531e02079e029828706360b0402d406585da209441588b5054a)) (q (ReplayFast.packedGroup 6 0x3a12028c63704520ad410f8051056a028c24d8de285430ae478086370542087c6ef82991e1e3c34789845907890a8611482b51bbe0a6450b84591e1d0a7e0818299014e1154752429d82620124150429584860a3e8ed8222851b04c422f4287981a177c91e421d80820872138c0290bcd01662eb805884c302ac26a425b804a3e0c098879684b315ac7c9424d8ad6223440a816884970c34712423b911a00ec6684235810200940cd421d80920f5a061c08701850846349849883e704c414e41ef8c6e4dd2035c05700d5076e07a85f2815f021c05741ad840a0b8a0a4c20506d904fe01583da815b02b4025405380a6012a093c413009d03d6130814881df081402540318062012a041c02908b901662e88b40800b370c0d68eaf03e6020c75580ef000a01640668eb1043a3ab2077c0ef01ea008c756812700820a647ef88110f663d9411a824323ba10cc59c4127907a20fc1128e1a81eb04d497740ef800a3ad42b18eb0800b0f7402c81ef03c2021c02081ad000a3b2414c805b1cca04cc7ef843d1106205c40a80230fba21d47d090e3099e3e04077400583c201640d680f500b63994002831d1d6a1a4c0938521027e326207ac1e100b2016c043813303b60f74100405981063aac02c80cd1d5a016406680f500b615b475884550811076e0618eb281eb016406680f5063a016a093c2111c3503d61c9805881133e44242405981063aac02080f51d6a15ac09a81270112016441f847880b308ec41e8058824f03d42098eb5024e016c9728eb10f363d82093c41300b6076c093847883b703a497282770f364b0207acead01063aac09a81ad01ea1a7c41f84790a42076c8e28093107a4bba0edc1e107be04d4020815f044a3ac422d82d2810706b40418eae82d30a64322408380963a7c0b48083026a114c02181db0826152a041c169049600040418759069e1d6480184e70845092e2298eb505324cca0b4c1690ad1076e8f98eb282d33ab4000824b010707cc0b480cd00960932033c4f5026a21243e68875250e440404190ed00ce12fa0b4c1ad1d5e012c74f804b049a04d400081ad07be18f40fb81690d3e021c12c8023107a20fc12d84790a2a005c0cc81da84b707d470d425980862c0c40182590892202c60686d9052243445bc42598f121a0c42183fb234a4e6c14886d9247909561878846849b000474f810f1d59091e1f0863d047f1a6c0764211810a23ea0b4c683088205a491841f380963a7a0d6c0570b9e012c14185691d3d060e02b8eaa82fb0f840fb413d80ae39ea074cc6724060c22071c6390f7101e609d858e8097012c0718dc2809701e402580e301d204f40028eb51d5a114c0f9805a827b05f403c800500060cec011883d027204f203cc04b0086038c730813100f105f607180e900963ad42c48eaf02fa000c0c18ead08a62ca43eb856b09ea3acc20d8e1b12d62174148879b0c89060e02580e301d205f40018eb5067620f41128e1b1ea639820bec04300f103a602580e3000223cc0718eaf0096038c0748ead00b6114c09a80430ada47cc75985510aee0a444b58e1a81d316247578e6127620f7c000863b02fa03a40fb8683035a20f20bec04300024a7c90e88bb109608240c18eb281df06cc9d382ea81cf13d463740e381ce0014001833b01c5039e07180e700b604c40be40e781ce084407783e68423039c0718de1026a05f6371833a81cf039c14a821081d307dc12d93ad1fa603a2073c0e302fa0844073851d050603a2108c0e30096021c581882b09b105f6071863907be096c9d6904f01da0e7c15b83cf05aa0b3c31786310c9a1b6c35a8fd081cf0f7c094817d042201a412d904f0332039a108c1290e5d076e2278772832702347c5887528224afc9b8410d8d0618d439e864d1f6e3ed41c3810c8307010c279891300de4a4a0bfc449101505e628d89208257010c22c829f0d760fb2071c12b05ea038a095c42101c704ac0718db082d31cf4325828d1185038e095804b01c6052e04581788257012c0a5812b00b5052e02581690296060c34b817f1d0213243f0417f87be05fa0c1c14b032505fe31e80ec82d3052c73f814b1a2204d4126414b809604ae098929f07ed048609a8e7e81c700f4679408380861e8203cc0870a79012e0258eab009601e402d80570be2155a03cc0790096052c6e1805703c20f2c75781db21f2095203cc07900ae012c090816903c2155c09a8183010605fc00180e3025505fe01b813508ae05fc6b9416980ae012c2c481688107020c6e241839a32020e04180e381c61c120bfc07d0a7905a60258dc3009604841ae816900ae00dc0c18ecb1aea39a40128cd110421f6c7d08c2f1c464a440bf4183809604841ae8169006e20f4169416980ae346c6778d1d1a1a15bc14f9367087a157a090c04b02963ad203cc079009d038e2b58f8b10ea0d9c20d406d8fb63e840c1404b80963774071829500da038c025816880db01b41f080e30096052c090812d1e163c041b8869718f611b40fb850b1e09048609080891a5e0cbc40b882b08ce0baa036c04b02ba038c025806d02d33c04044833a80db012c071812100da3c0c3118d2f004e00dc2b58089042200347ce921b102e21dc42e844b20de1064298859909ae21fc43185bd086d048669e8027006e021c08ac797231e20aca0440e38096) (q (ReplayFast.packedGroup 6 0x1ecc64c810308921e12055c135016e03042b5888d10b2205412c8fdf04e63774055804f07561e42060cddf1e024bbc02780251a6102de09a8051006a3c546f48f0b00820a64203804f1e5234ec14f940704623c8c13b844919320432053c051006a01240538f271e323c442b58135101209bc22f8f1f052202dc6f240a78092014401a80a71afe36046c48135272609bc22f8d83052202dc6a740a78092014408780c1014e03ec0288f1d1e1a012401a939304de3c5c14880b783b630343a684491cce0b82053c0510092043c0608081026a02dc0538051199a02dc09a8049006a05a415e8e8682d303d4028803503360dec186835305364ab41318f23050a05d45bc81db0ece3f4205bc135009200d41508f0f04de0a4431a80f503b63034224846904aa02dc7898767050903060408de91bbe03046f0410f832a04d4786810f02d23c5c0e88810832b00d422f4145854e3032060c135014f15ac48a888d22a621643c880ab04b1027e024809f014d025e73d828d1bb9014602880970272449c31f805707c2087c0a2804900a204e404b90550c7e160434e83e1043e23cc1dc87c900f60fbc26d912700ae00d411480a30e8e431c0a68195060e0304399835b073609d40c388110a563d942138bf50c92443a060c5db217a03020cacf771eb5049e131828e81d304e426f8fae812f0144479809700a2015c782805100ae0f8431b82c0812f01441f08637043e014409c803507ea03a404b8e811e42047e187829c81d339f47878cc51e25025e02480a710923e2c19b406f82ea3f445bc405181d2014404b812700de0f7401a8f1b1a6600ec0ca82b71bc2090419a8129023d06560378051024e34cc01d8d81004a16dc73f40c39e1a078478b406980d2013a04bc06f00a203a47868f1b03c20b8c78b406f80a2030c093813507ba00d404b806f066a088419e8313023d042e18684b280df025c061808f01d2014401a80c3024e01bc085803b1a6a34e46628d108217049c09a810b05ae461c740410b824e4b947c18195021503a61108050812f01440618127026a00d41d5809701d2088408fc28b067a1b1495640e9811e049c09a80350442047c0cd8234812f01440618097024e0eac09a803504520a2c07481fc823f023c08f40978186104c02883dd026e00d404b8020823f0bec20384c2818701440618135023e0754595820904da0cf40438d9e84db0cf411ace43080e367a0eac11f067a38ea08fc035023e2cac10481e1026a02d40ea821b810e02046a741d58452028c34681d5061e4ab411c827722261ffa0eace4305f60754790411f806a02d471d8d7f046a34c2061c051018604dc01a824107ba00840498e7d026a480c1ee8ddf12821b9c78983070d323264290878722e617ba061c051026e00d409a8221018635fc6c3822b1a9e25046b240c3816a047c73e8e8505ae08ac0618db0823f02d4114811f045607841d581fd814609ba08fcd311e2600ec01285b682170bec39b879681f704c473f40ed826a12f2028c0f500a21a545fb8ef70606098c07686370e82042c14286c109c2138c3408627023e07bc00d81fd11ea03ea076c0511dee2fdc181869501ea18dc3a0810b05160a1436091e909c61a04313811f03de0f7c22382f10bf6086c185406783021202028c05100de019c0768209028b377478489411cf503b60338f0300a203d401a822905e20a440a280ed18160e941cf903504da40d409a8b3f1802156427384ff244a12fc0ba851110de090c10e8f9684db1c2c5bc939b04c6128c20841139622098c12f91da81db0a1485782b080cf0144033806f1bc2043c78682090559019e033806f81ea00d40ed8761050a088c113825d2171019e31d80f50e1a01bc1ef8413041203b43418435022619cc4058449093a04d46f38d870532019c1868e43046209b469c41138c761d8438b82850c99019e6f380871b0e330c6638135009200d495691290226200c17d806704c6476c721406f809203d401a82f305e20a4417a830f09e606541e28805117a01ba17acf13021e379a179c135009218ec07a87590d060bc44058145089240d459f855906f23f642d384e7073e3002178c6830c7648f41438c0d0ec2120425085a683b70a9c91e414581ea00d41cc81db09f2051411142a781ea00d415782a7050a14fa136cb1104c6476a12ac04904a901460288f051e0609b478083df0c7e0b0610f8f09198a39ea136c29b006a0dec71c81371cf6029614d856d1ec209b4052405180a20b0478b8f1b05c7331473f42c1809200d41508f1f05823c82028c05104120b8c7868f1703a220447b08e7e85c7082434c86372316006c1508f0f1e3e0b8c71f830d09663a02171c20905423c3c65d803502be3a0415ec08f026a01242b692f91f063efc7cd87dd1f1609bc0da84e909a64dc47eb8418854304d401a939280ab0154892405180a20f7c31f821f0542377404382bc854318fc1ef821f006a0a840248de51bc2379c160c30f065613cc0ca86a925950a8631f83df043e0a8415642b7928239fa150c2a1061e25042798b711d010a8601a828d1d09014611482b505720a8402882b71bba023c15ecf030a063c2215bc637043e377414c8a1705531154782405185420ae402882a90452028c6f18de10982379a154c2a9055b1f3c78d42a9806a0a3414c8453078a) (ReplayFast.packedGroup 6 0x373211dc1e1009d06be3c88c2f035e0c443599106846b039402542298102009401c80f284474e9458882ef04ee04aa10fc013003a0012090c1310241076e01e81da843b0d149fd41fd82be0ca47398dd317423bca0b0c013019904ee0b089b281fb04ec07e4097848e07fc2bd809683eb093c01841ed850e48fa0f3c27f11ed076e01b8dce83af004c755801d1e15075609881351ce5051e04581468383021c8bd41bf8272242428b84dd06ca187c57541a9808e264203ecd7700fa37320cdce2903ea348a0cac46f03c2477469a418f811e075a0c2c04116a103060098eae8127024c0604179882e0ec20bac01300b505c60cc883c81eb023c07a4117812a045a060c63d018105a668084b51a69051689b839d240d04b63ae84228257023c8a9412788a6212c42e8f7d16fe4cb2055c13b015503567b28f7100920fac06a8bf4824b024494e411f8ada06d2089c0492339043602483bc821701241dd4103868614ba07dc81310ae233c0f340f58102362a057c08b015d03ce47c905d231d03c604580811ac903a63cb8817001a23542b584ef06d502de006887721c615bc26792f0816718f428940ab8a321a5c10884cc814b0a6c7bb8534812f11d4059405181d202949b989108027025c028801300ae2c449d2827705de17ac73d4051812e4de407a8049012e004c09c83e1006a02ac07d839500f6040c07880511c1a03cc7c18263106e1e5a028c01300a202f458893a5016e09dc17785ea81f700d410d80f1024e367a055c01307c200d4069826304460a3c13b80ab222221b40968811061e38ec72181d10d3611c207ac035012e004c09c822b043603d408980f11b3d03d604b8035002604e4115821b051a03c428a82951c1902f62b38cbd0a3202f48d740c1a39604e40bc40a589be0c0c0b8406f84c601ba050c639021d025e009805700a2030404b80f301f60cf471c8e451c7638342b8801304a604e402880351c760a2c404810d1c7d025e00980c1234e025c02b803501e602941fa80a11a02356c7068f83243238e2079c12d04ad03c609680a08183025c009805707c200d421c833507ea03c46978e7b018235f2078c01307c200d419a810308720fd402480f1021e02dc0988f83023e0bec3cb40b780a200d400983e1052610e407a81391cfa3a1c742830f029e06141488e81016e214c092806f089203cc121905903d903c60248013006a04ac0988f83053a047c3cb830705f6042c2b380f1197904ae73e863503523a02081cbf7187a03a41449068812f004c02b821d006a08a43718097020636c4098811f04de379c14180a28207004c01a828d16a213146888243061e088c3cc8e85050609dc6b28e81020604aa087c3e1047d042e34d85190de5027e022809e8187114c15440af826223e204fc30d1f65004e04f8013082600d408580c3096a4b2411580ae8217014478e83df006a3c0c024810b012a0a4c71e812d061a12d41768f5d1e2e209c148863d03fe11d446785590e2a1d3433c410b806a02be6f0828d1cfd004e04f8135002602bc21a8035015602940248045016a38e2055c21b015502be0098135013e02bc07dd1a7006a117c137829b05560cf407d40afa34e04d401a80af014b00d4137829b01f6028404080a51b0503ee0528e3e8027027c01a81370456044c01a8137013e08ac00980af875604d410d80af09861e443c68fa11026100a057c13508bd02961539388813f027c5fb828b013e02945fb8277060636049d28d33007600940d88e7e814b027c1818bf704ee0294057856b011e1a8409a8c7f04e6410440b8815061e3e2c43a88d1265a4224837938d091a171426785990a624c5c6619036815f027c18193a5014a04d4028808f1b1234ec05784cb1d0d0296786809f17ee09dc18193a5014902ee024803b1a7902966bf8d31010204d401d8025231d027e07d808f00a2029401a80bb0516477c3cc8b1105fe090c699803b067a2d449648e3d1bc2090419a80911e06185c9308fb70e961a0c3288f170862027a05dc0fb014a00d414591df05de02ec5888d37026a0fc401d826f10560a4414d8f8b0c1e3c7a05dc0a523be0bbc07d80bb0ad606fc1f840bb80a23c74052803501ea0a2c8ef879916220bfc12e8d3b06c200ec09a833d01764ab47228f29060e04dc085845f1bd1029e14580a723bd042e048833503ba498430b8187031e1d2c0ce851f088a194207dc0a500a23c3401a828b23be03ec413833d026a204c71d92c71fbe377c19a82410c2e3c047db93930d063c3a07dc2ef07e102de0a28e80814f18d43418fb6814b029c05283f5026e005c05b8f191e223904741830d107e12cc6f240b7826e04a400b80fb016e360207dc035015602dc6bf8d5b02163592055c0a108f5029605380350156029478c8f111e0e361409a808f009e34dc741803b004a4c0a052c051006a02dc6be8d7f1b0236246b280a525f231bc9868d82816f00d404080b71e06013c6998e7f018300ec12d40b7810200d409a80af016e15ac446881504e609dc11382ef038102de0288f01009e34c4733823b1cf902be02880351e16013c69d83531d0e00ec98140ab814e02ac78c8f071b0a379409a804f25de009469b40ab815e029c02880ab1afe36046c4824d1a9d02ae11480ab1e1a451c6f08f030c8a010441f87cf009e204471e8f1b1a66)))) (q (q (ReplayFast.packedGroup 6 0x103c7ca90bd168101ce1f081f5003e0f740158267043e0d847ca81c5034501c6039862900e1030e1f081f500560e9c158811b120902fe044806507c207d46e6806707ba14a417c8ba7155a26cc06e80d7143a247c1d3811b0561022603283e103ea3734033805907ba185c1ef86790ce20b5496c82b1074a144402d8e290a520be40e789b280cf019c04481990189022603380bf00b201941f081f50c36006c30b8089022203dc0ee80d50ce6030c3b18cb30b9a189c37640d587be0f843ac858b06c60322061c1110c36185c0158673211a1baa044c067017e016430b808901863f745a040c3803e0664492408987ba0f7c015851f09fe1204253819900e5019e03383df00b602fc02c806507c207d41ee86171c52030c1368dcd206a073c044840d01a9022630d808907c20f7430b83df06460e8c1cb8673094a12042e98f7b136d03561f0861b07be3004379858b1dd21d9c0c540c387be016c05f80590caa01941f081f507ba0264026852906520be450e80d501a6044406140d587ba0f8417c85291c52185c6e681cf0d7a26ca033c3df00b602fc02c806507c207d41ee83bf078e0d6c06a8e29243e37340f281cf00ce14a411f406787c20f741ef80e10ba6019c2c540e187c20f7c7bd818a81ab0efc1e3835b00b201941f081f507be067c062824b0b1603267748a6e818b320400f81df23a22492061c3e107ba14a417c891f14aa0afc083838b103a1eea05fc449052201941f081f507be016c04eced90aa23b5a02cc06507c207d430d83dd0036185c1ef8059033206940d3809d022202fc061844901f20e941598323079207a4613876306b6175c39986f31dd2094a061c06507c207d41ef80c501863b5a062c06500b206640d383e103ea027405f811101a6069400d8099009a03e448b83a505660c8c15d82d1149e041c4ec8333268e1efa061c3e107ba0f7c94680c30ba61612061c3df00b2066403281a707c207d404e80bf034a075402d808d01863e2442c87db24de00ac092877f073229ba061c56d1db102fe08883e103ea186c1ee801b0c2e0f7c7cc80f7251a1784292826d184e4b342c282f90e663ba4568405980ca0f840fa80590222027615a83dd07be0ae46e68ed70146030c50b4059817e0354015807300e218a4062806507c207d400d861707be0264026862b00b2032406585b10efe192c27287410b16027202cc02b00e201cc3158265017e035431480c500ca0f8400f809906ee16b4272811906c20f840fa861b07ba006c30b83df009a016c04e858b17c201642eb87410d0204b471480f705f207f412a8dcc813b0f841ef81451dd22b8c573894f12460b3424f834301390316015807100e601941f081f5003e186c1ef8099009a0554703862b0d7e040c06287410b163ba45718ae7129e2b0c4fd8923058e127c070410387c20f7c04c81ef0b163ba454d8ae315ce253c5618923092e0b34070c3430a76427a06ac02b01aa103c03940d5881e0f7c1f081f50222019405f80d507ba18242fc847f0056013407085451b9a0f8400f83dd07be016c0e489251c52073c49a89b3135626f44d2861307ca123c08140e1856a17e430083e1003e0f7c70385850b2a3ba40518a2081ab007c01586a4817f02fc01580d5069a103c03b40d5817e007c01581590a9a131a05fc3e103ea035408e802b01c202fa08ec3bf003e0f7400d83df02223e641268bdf01ee178494683d1028103861f0801f06a21c1c07040bf84ce01941f081f5000a007c1ef802b00e2047409d815302b243342d880bf09ca40942c58ee9040d04ee1df83c706b60f7c02d806507c207d400f861b07ba00ac17e834503d605540e3836505b22e340c382f9129638a40f2813b14a907ae1df83e1003e186c30b83df09ca17dc2d285af03d61cc410e8ee90315094e17c8ad08317373471481e52745061e0cf83bf003e062c0c391d503d5092e30d83190e0648b211fc2f9136506060008ea081ab0efc193406584ae0f8400e8eaf003a096c1ee801b07be016c125830701aa12cc03240d5847e096c06a818117e6154c94b418181aa08fc125831f060e0f7c09a825b00560fd4820900d04ee0a443d181251f32094c0c085b519020d92125c23f04b603541ee825d033217341258bde84bb0074386800103ad092e30d87590c561bb211fc25b04de03520efc11107c207d400f85cd17be077c8e7818b049608fc19241df8036077c12e426f82220f840fa83dd003606642e68bdf043e151c5fe852304bb320407c424b803e067c1a3818a843f3e8ca108b4083c704d40bc413f87c2186c1ee813f049a1bbc16c85250e7e1ada09fc35506ae173206ac3e101aa04fc0fa832907be016c2c5825d14b20c3c1868e42827f03541f083df043e00742c6805b027e487c14883f5201a3324125413f803a087c1ee85cf02220f8430d801b0c2e0f7c15781e30ec203dc9668733027e161206ac0d504b609b61f0861b07ba006c088921f01ee08fc11bcc27046d09761f083df1cd5035606a825b843e095a06ac29107ba0f7c1fa82751022095c00e8eab003a3d9408883e10c360f7400d8f5b000203541838759089208dc07c425787be016c1f0858b06c639ac53742079472277c10389fa84ab3b5c2bb8ed484a7044400d87e9243d09361a483470b9908fe00d839f074203da01fc03f008a) (q (ReplayFast.packedGroup 6 0x3b5206ac05706e1034e0158d90819f015c78040cd8026060a03ac03b123500862288f9d119a139c2ac80748023004401040cb8022049a034c01100d101b6008806c8193004416d40c780220b9a062c0110b35030e0088460816300441ca409d80222482046c01104550216008824480ff0044120407d80224e82015c011005501de0088ca680eb0044266406b8266047a032c0132375018e1f1807480bb00ec0ed403f80263b5a00fc0d30009005e0188ea080230174058809d010a018c76d801f09ea004400b8ee1225e062476b806b1dbd005e058805d013a018c00f8011010a13d40238edb1cda107416e8dcd0c463b5c13e8edc802302c404e8063003e021427a804700ba3b6c008803f1dad0046058805d003e0f8c0318181002e3b84736809d010a004497c80e6802f02c402e809d003e0f8c0318181010a04a400b863f03520234736403f85ba39b200fc05d0162027425b8ed5003e00fc76b8ee900ca3a7c04e8011011e110a032c08500ba02740588ed5007e013c6918039003e12dc7748ed7025244640d5403f80ba02c401f8edf00ca3a7c035c62301363b72032c0b100ba3b540428011025202d46918229028635da01fc05d013a02c400f8ee100c63b6c04284f70311007e058805d013a3b540428129003e0824595871b1dbe00fc76e86231d3e02d404c807d0a8606ba00fc01f00ca0764042805d016202748f78ede80cb017404e80b11dae15b47364063813a01740588085003e04a4736806b1daa011c27a807700e6018c76b81f7258a15b4438887301f6019203bc0b100ba02740358ed51cda021410280770586018c6bb807f00ba02c400881291f0648648ca82631a4501de042809d016201740358ed51cda004497c92c480d7017404e80b11cda02140f0823b1dae348c972803922b60234212405d810a0c3402e88011f42030a02ec085061a011411c829b010a0c34022807704720a4443a805d0026027400f806b0c4603140eb8f051cf63c1c63784f704023c22062c085061a01dc009805d008a08e4148806b02522404062406b813a02140af80051d563ac487781e100d6139c7568fef1d69031600e88750fba027404280c503c211947918c6f0ade489c273939f1bc5031600e8013013a12dc042804f1cce016c7af92e509ce0a8c78790ef0aca377a061c12905d901de042830d025201da02ec085061a04a40618f5b1f92017403bc82b05d901761218291010a027427a830d008a0044094801710921f348929287025e05cc1fd8449039a03740c8805d01fe01dc67940c3810a027427a830d008a04a4401880110921f3443a8fa1224a4a1c9c7812f21ea12fc17483750a72123c2e185910d6631dc81b40b181620272060c0470ae21144465879302da07ca04ec139013902fe2108146813b02740608e7f010a0c34094859f011602de10a9040813b027476c4085826e0212046c011040502160428013002202da042c0851c7602fc04281290186023471c805704f2013c018856d02ee34042d18e288187382405f8085025238e495d8057009e00c40bb8d011c5200ec00e818f1c8902fe04280bf011e38ea05fc0bf1c36108470640bf815a021400f81291c76386c71480b90092390c3c484790d26074423840b9809206f205bc84f1c5102160428e0c816312dc04e4085817e38e49d980b11c52004c0668e450252386c05f8e390c46390402b8e3d06d2367c04280b91c861a4c20b80b6816302fc0088e3900ae02c205fd2c9096e004405f80b11c5102fe00980cd08f2391404d856f0906390a058c84f006102761628030803706b400ac0151d3e104c25b81d907ba3b5400d8edb03f2124200dc759247a202c14884490139005631b8699011a15b409982211daa02c40ec80150376006c7c192f9232a1f747c5819301da098c0d9922902b6150c0db843120ca033a058c0b11db615b47af9211200a21c4224843110260d7a058c08d0641026621a80131daa477c1778edf00ae3b6409a8033192e3b5c0478e6d1f0649742b6922f0fba3e2c41381b5265a47bc20c84d109a6204c7eb8f7481130efc1e782b103d901d60898047226501ce74f81a11aed01c67c588750ca5019e0588f8d2581018603081cd0a222d04183816680c33294030835880b3098c8ca402b80b207ea010c02b00b20082032c2df0d323b8202cd37907c207d430b805900ce01c406980750cf219c416a82b125b20e9428880670c3601d403983e103ea01c4069861700b219e433882d525b21bcc00f82b1074a03641cc806507ba0f7c714922500b62cfc0e78ee9136d01d602c861700ce31e402c80730eca1d9c03880d307c207d400d802b05620b4416780c3023601d406380cb0aaa12a4873407180e6019c02c806507c207d400d8dcd02223e6407c809901120164033801b022203e430b802b0ce202fc0bd8070817f185c02c80670ce20444039861b00564234376409987be0f8430b875906c64214064408980b2019c7cc82af0036044407c807307c207d430d83dd027e0c8c11b407380ce016432a806507c207d41ee8099009a01cc06981111f320224714852906520be45568a55123e124c08487bb11ca02fc56f866919062b5205fc38f06223fe2044c26f00e702fc044806700b2185c0cc80c30cea1a2c03983a907461442039c19907c20f74015807300ee) (ReplayFast.packedGroup 6 0x14c01680028043012c010402d81be01e2010c067004200b40028013086a37340098087008602846bb80b3102e20ac13982eb04ee0bbc11380230111008605088b300c6004c01f80330042014406080a7044600f401c406380ce3a7c00082831166012400280a107c23ab475a8eb3011e0c3c7e59335208220ac0638f8b005605d41308d6e805b000c01681ff01da03f40314067805a019c05088b307c205e4311828300de07dc04b869702023c9404780b880df0f841098de480cf081405686231dba1a5c1f081f70059018e2ac80ed0706025c031802d07c2032402b85070dd2067462f8b2f060e07341ac80d51cc5018e01a846280670f84019402d80960084000802d00c6348c01e802701b9018e1f080210006018c01680c70002007402480a10c46068403380ab07663612033c0a10092019c69a8d3905362f641da40678092052c050824911fe3a12031c02d0042000402580030142018c00e806719e6028c4348bd907ce02ac6f340678042000403180a102f1018e01680210002012c6e680431b9a028476d911905a500b6025802d00c6373402180210002000c05080a30b7e35dc12f8ed70c4611f476e4063805a000c01080010096028400e80a300c6031405e406380923d74183830f1bce030c790402d80420004016801d009200ac00180a101e202e40d086231b0e02ac6c2402d804200040258edb005a00ac6bb827f011a3b5c02d8b0900ce3b740e58ee08043012c00980af0026012c1f080210067021c040808b1b9a02146b140218026012c05083e11a4600f40108033010a00e62a180888067004c7708d23007a3b6c00180a11b9a028c082816f08b208c43c087e1060e35dc76f81cd09ce32f40c6814d23bd00860098d23007a3b6c050869d004237340518459046235dc7fd8ed701961e6c7ba8e6c80431a74386801301420f8404280e10a860082001c03900de00cc05080ad0006059201cc06f006602b401c80a100c6011c03e83072125012e07280ac807301ec0378033015a0f8403b40338072015c6be8033086a012a019c03900ae35f402b804b07c202146ee80cf006639ec025806300ae0e147c18f050fba23cc91385711e15012e01c807300de015c1f0804b019235c201cc08100e601bc03180a100ae059419d8d170072009429e407d81d6441a039c06f00c6028403981a1007216cc02b8d2e80e7015c6be806f01de0f84064406f80c601cc03780cd00fa167c09e407d81ce01f2049c00503fe0002037c07300de018c04e86e301250276037807300c60274015873b01ee02940b440f7813a00ac009809d016e028494480d38492027a05bc0050e76000204ec0f10127024c09184aa812705840098005012e0002039c0630142035c023809300e6018c06b806f016e18e40698edb085202740878e76813b10a431c92a51b9a025476f809d0af615d42158609037d03b62bd811681a7104c0708dcd1cda4a9476d40b780de024c06b8063048e011c05082df05da20ac6bb80b3814202043cb802300b2150a049c0d700de018c059802b012610d400240939b9a02847368087254a3b6c0498edf05be02dc2b940b380de018c06b8435084a011c0698edd0166000406ec14b1cd9034e21280471d3e42a4736406f81a601bc06b40d380de018c186804501a6037407380a1266a033a073c30d00ae009c697802b01b3028402b80d881bb004c037818281a7018c022830d00de028402b80f523c201f600980570786060a037c06f00c601f406e801301a60004186804701420bb47ae809f104a20ac413829104863dc445a8f8b10260f5411e82831d8d034e18680470142188c41f801901ce37940698d4281bb004c06e800100c60c3402380a10ac2039e04780b7266901f603e806f05ca030669180afa74a2c4417782770bd639b203ec06301ba011c76b808f015d01be031804700de01f406e808f014a02be0b18eda814b004c25d800080fb018c037807d0026018c02383e1014a02bc76d8e6d08a2030444c8ee103b23b7a057c08f01420222052c08f009a018c02380a111e6022400980a70a85022601a80f280fb0b9403e808f00020c34050814f05da0a4441590411f16065a03ec027011e12aa037c03f1dae01bc0808eac80df018c06e856080c7029471d806300de028403e8e291b3e004c0028177076101f607380ad00c602846cf808702c9018e0738063015a00d403e40639c52004c23c80e700de018c0598e29002600040bb814b1c1901be05280af1c7e38ec076802f011a091c059824f00de23cc04440ed816611e2057c0e70caa02bc0768123000103b6009824f1c51038676b83831dc102be05080af01c203b40219237038103b6009824f1b99038632a80a100ae000407083b11b3d02be32a802d005602940468d5d1cfa02bc17780ed0362012476b8fa9015903b613b827f0002004c8418ed6815f06e42f580af000209dc02481511dad029605280131c52029404780a102c9029607380ad014238a404780491c36045410a8217025502860508131014a004c73640a581ca0286098813d0262016c0508001000a0e0c04b40a182620294050805a814b02b409880a5003a39b2052c131015a39b40988e850262016c005830f0f9e02946d880971d01039e02b8e3881c338e40568e2881bb1a5c0be40d99daa1b9c6ee40d780ae))) (q (ReplayFast.packedGroup 6 0x340008007001208bc116820b041e45d2003c00d000a002c04380070022003c00e830f1bcd003e0068011001e021c032401180020034001800f0016001c008830f003a09246998001001a00445ec829b0016001c187801d04920fd40ca80171f9620b403d80e280230014134400f80f6003c008821a801f00ac07840058002000c0078013000a017c0a58e7e800b0014007c00d0002004c02480170292003a002c0050002000c00a862300260e04016814b00b50056000800d0026005414c841701a2004c0018e7e802b000c0158de08027004c00a800f801a012400b8041001e013c983801e801f00340008049002e188c020803b008a006c9d9800f1a0a070c6a14015801a00040098019002a00ac0f1801f800a11dc04d8dde802b000431180150102007a00ac0010c46005400fcfff1afe18e401c4019803200340008025026a04546b48001026a068431186c70c720f7c01f40198026006400f800f1c8a089478a401f8002003409a80d3001e34ea00cc001001a004c09a801f013e092400c401f8002004c00c80270002003409a801302f20064124801d060e045401083f105de008c34986fd23d2007c376873510e21d34467871080470004002810108f2083423b4021801a00040028013026a05e400c8249104a20ac4118f6510ea1fe403a940f04d60864177801f02020df439d8476803f04d434986fd262e0f4c377401d9f66003200dc0010c46379404d8cf6803300043118d31013634da009c013082600140008135017e016a009c00d0026012400b8069001a00040078049002e188c01d8019234d004e00680130826006c024803b002e013c673401b8002006c04781350256085408a401b8026023c00d8001026a085c08a401b801e003400082f708260124022803b002e013c67281c319d5004e000800d001e023c20981350106004c00a8049008a005c0278d010033070c69b4015800200a424340138c460002007c00d003a0002006c00d00320002006c005000600c2002c2050003000407280010006004c00284351dae023c8ef82ef192e3b6409a82eb006620ac41387dd1f1621d40068e6d001e0a9400a80991db900360018ed7011e3b84774800c801f023c2b68f9b1f7e06d40d9937124524b1429885a11fad001600980af0006004c6918543000a3b5c6bb80811db200d409a80f3007a005c736856d00e23e0a006c0031db2204c42b88cf04e609d412c841b0e2a1c4c13b84310cba1cd49bb8eda800b000c0098d770102325c6498ed90c7204d400280170036150c691803d243203cc00680a9231e23e4415800f03520a0413d82ed0f7a0e2c19883148037000c0098ed9026a35dc040802f00b1001600180131db204d431c801303c23b6c05a900b0a86006a000c00300623a7c0018eaf000a000475686392016000c0008ead02c204d400280170b9e012404980210ab235bc8f680811c36118c40c8023097100060218413003e322c68a804f002e0124000804702e900062098175000a010c68a802b0826013c00b8001011e15b424191ed1d66386c03081711d6a1d6402584e718022cbc18381cd06b1012e0bf921080870004209801f000a013401d81750ada010c64580470046009403f8091002e120c75984b3060e30042738fbf10de3dc402a82c8808f023c09a87910b3e13ec24484ed17de03443ed848d0b3214c42e2829703e201aa021c003082605d42b6858b06c629bc01d804d0002023c09a80051d6a031c07440018002005c209804f02ea000400b83dd000a031c758854f1a2900fe6c3803983a63612016c0030b710096009883c8037348c2c98dcc8033000c76c80191cda000c00d81d50ade0f7405f83f701161f7443a81b518de05ac714806d102a3dd42de80db1aee0324016401b9dc2006c76b863f07f2006200dc2050826016c00d8019802e006476b8025007e00b404a813507be00e401e8047033500fe09a8043007302fc7364037842a085c8a94019803200960018ed88033081420984b1002e0814209805b03260fda00bc003002e00c476a80171d56000c0128d7d003200e401f80bb04e23caa00cc1d7004a35f40288135010616f400c881703420c1c6978875021a0b2c7d14025802e3aac0018037004a023c7818135009600ac0ab810b0229009601280378006005c0188ed4804b00fc7804017802e014c6be4017802e3c040288037049e0092028c0031e05009669780251cf604d400b805301ea094429e919500a2003c84983070965014e00991311da900de0098ed4802f104c01c8013040a005c01b4051846a017201bc03500a200dc73d808b216500de6928e6f0006373404380371dc600d47c19411004a10d46bc4017812a005c1ef8076802f000c00b403f8072004c755803f00a3000c0ae403f9a5e00ec0d08027007e04546be873b06e23c1404d829b17b23c2201fc0030026001401f8d3f03c633d201fc00300260014124818500a237aa01cc039007e3b5201cc0031e0600e4028c1350097004c00281791bb900fe00181f480733c0404a83df016100ce8a88274805b03bc6e64021886a02da001c021005a000c00980d68007000c010802d0142015c6be8eab1daa079c0198f0880070084016800300ae0f847558ed500663c24187833501b100ce01080571166000c2b38519050608441b8402d81ca) (q (ReplayFast.packedGroup 2 0x104004830f1bce003402480170af200340028009061e00ec69c4009800a0034000800b0092005c0d6803b001220947b282330536003c00881951a61004600683ab001f0034000800f001600244128f6504660a6c2de8049002e010401d804f00d208ec0ca8d5480130024176400f801220547d082ec8017) (ReplayFast.packedGroup 1 0x340008003000e002400281210379001600280030e6e001c0008009006e0452004c00d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38742 : (runProg 6 (evenMask 217) (s38742,get4 s38742 0) p38742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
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
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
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
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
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
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h25 h29 h34 h50 h67 h74 h77 h85 h89 h98 h115 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s38742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4362,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z5712 u29 29),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2477 112),Z7167,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u21 (R u1 Z200 1) 21),Z3716,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1103 21),Z4564,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2025,(R Z6320 u77 77),Z2025,Z2025⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R (R Z7449 u34 34) u77 77) u98 98),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z353,Z3988,Z353,Z353⟩,⟨(R u74 Z1352 74),Z4737,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2214,(R (R Z6769 u34 34) u98 98),Z2214,Z2214⟩,⟨(R u116 Z3086 116),(R (R Z7733 u34 34) u98 98),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z550,Z4170,Z550,Z550⟩,⟨(R u96 Z1558 96),(R Z5146 u29 29),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,(R (R Z6994 u34 34) u98 98),Z2338,Z2338⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3543,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z931 u114 114),Z4404,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1905,Z6022,Z1905,Z1905⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7313,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩⟩,⟨⟨Z261,Z3823,Z261,Z261⟩,⟨Z1167,Z4614,Z1167,Z1167⟩,⟨(R u112 Z2058 112),Z6433,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,Z7492,Z2946,Z2946⟩⟩,⟨⟨Z401,Z4030,Z401,Z401⟩,⟨Z1406,Z4770,Z1406,Z1406⟩,⟨Z2235,Z6805,Z2235,Z2235⟩,⟨Z3143,(R (R Z7764 u34 34) u98 98),Z3143,Z3143⟩⟩,⟨⟨Z600,(R Z4212 u29 29),Z600,Z600⟩,⟨(R u96 Z1604 96),Z5252,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2363 48),Z7059,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z988 u67 67) u115 115),Z4466,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u118 Z1960 118),(R (R Z6129 u34 34) u98 98),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2770 118),(R (R Z7359 u34 34) u98 98),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,⟨(R u32 Z1210 32),Z4654,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,(R (R Z6560 u34 34) u98 98),Z2110,Z2110⟩,⟨(R Z2994 u114 114),Z7539,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4080 u29 29),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1431 32),Z4915,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),Z6856,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u118 Z3189 118),Z7800,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z695,Z4248,Z695,Z695⟩,⟨(R u96 Z1645 96),Z5525,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),Z7082,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3395⟩⟩,⟨⟨⟨Z165,Z3674,Z165,Z165⟩,⟨(R u116 Z1030 116),Z4510,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2006,Z6257,Z2006,Z2006⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z7401 u34 34) u77 77) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z323,Z3878,Z323,Z323⟩,⟨(R u96 Z1247 96),Z4694,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2178 74),Z6640,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3035,(R (R Z7596 u34 34) u98 98),Z3035,Z3035⟩⟩,⟨⟨Z518,Z4136,Z518,Z518⟩,⟨(R (R Z1516 u77 77) u85 85),Z5061,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2303,(R Z6932 u77 77),Z2303,Z2303⟩,Z3252⟩,⟨⟨Z769,Z4298,Z769,Z769⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5582,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2436 112),(R (R Z7130 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3510,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z895,Z4376,Z895,Z895⟩,⟨Z1853,(R Z5733 u29 29),Z1853,Z1853⟩,⟨(R u112 Z2481 112),(R Z7293 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3724,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u118 Z1139 118),Z4574,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2029,(R (R Z6362 u34 34) u98 98),Z2029,Z2029⟩,⟨(R u116 Z2872 116),(R Z7453 u77 77),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z375,Z3998,Z375,Z375⟩,⟨(R u25 Z1362 25),Z4751,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2223,Z6777,Z2223,Z2223⟩,⟨(R u116 Z3098 116),(R (R Z7739 u34 34) u98 98),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z560 u67 67),Z4182,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1572,Z5163,Z1572,Z1572⟩,⟨(R Z2345 u77 77),(R (R Z7000 u34 34) u98 98),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,Z4418,Z936,Z936⟩,⟨Z1919,(R Z6044 u77 77),Z1919,Z1919⟩,⟨(R u116 Z2673 116),(R (R Z7322 u34 34) u98 98),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z265,Z3827,Z265,Z265⟩,⟨Z1191,Z4624,Z1191,Z1191⟩,⟨(R u112 Z2067 112),Z6448,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u50 Z2960 50),Z7500,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z406,Z4042,Z406,Z406⟩,⟨(R Z1410 u89 89),Z4777,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2239,Z6815,Z2239,Z2239⟩,⟨Z3151,(R (R Z7768 u34 34) u98 98),Z3151,Z3151⟩⟩,⟨⟨Z616,Z4222,Z616,Z616⟩,⟨(R u96 Z1608 96),(R Z5265 u29 29),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2377 112),Z7066,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,Z4478,Z992,Z992⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R u118 Z2780 118),Z7363,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z295,Z3863,Z295,Z295⟩,⟨(R u32 Z1218 32),Z4666,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2133,(R (R Z6564 u34 34) u98 98),Z2133,Z2133⟩,⟨Z3005,Z7545,Z3005,Z3005⟩⟩,⟨⟨(R u74 Z498 74),Z4098,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1445 96),(R Z4926 u29 29),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),Z6878,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u118 Z3201 118),Z7827,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u74 Z716 74),Z4262,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1649 96),Z5530,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),Z7093,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3425⟩⟩,⟨⟨⟨Z184,Z3683,Z184,Z184⟩,⟨Z1036,(R Z4526 u29 29),Z1036,Z1036⟩,⟨Z2013,Z6284,Z2013,Z2013⟩,⟨Z2822,(R Z7407 u77 77),Z2822,Z2822⟩⟩,⟨⟨Z330,Z3882,Z330,Z330⟩,⟨(R (R u25 (R Z1278 u17 17) 25) u57 57),Z4702,(R (R u25 (R Z1278 u17 17) 25) u57 57),(R (R u25 (R Z1278 u17 17) 25) u57 57)⟩,⟨Z2191,Z6722,Z2191,Z2191⟩,⟨Z3044,Z7605,Z3044,Z3044⟩⟩,⟨⟨Z529,(R Z4146 u29 29),Z529,Z529⟩,⟨(R u32 Z1530 32),Z5067,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2311,(R Z6938 u77 77),Z2311,Z2311⟩,Z3256⟩,⟨⟨(R Z773 u77 77),Z4318,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1783,(R Z5658 u29 29),Z1783,Z1783⟩,⟨(R u48 Z2460 48),(R (R Z7136 u34 34) u98 98),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u50 Z899 50),Z4386,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R Z1866 u98 98),(R Z5746 u29 29),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2485 112),(R Z7299 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z4586,Z1148,Z1148⟩,⟨(R u48 Z2038 48),Z6373,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2882 118),(R Z7466 u77 77),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z380,Z4010,Z380,Z380⟩,⟨(R u25 Z1376 25),Z4758,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2227,(R (R (R Z6783 u34 34) u77 77) u98 98),Z2227,Z2227⟩,⟨(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R Z7745 u34 34) u98 98),(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R (R Z3127 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z565,Z4192,Z565,Z565⟩,⟨(R u32 Z1580 32),Z5209,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),Z7013,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3323⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3572,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z957 u17 17),Z4438,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1924,Z6065,Z1924,Z1924⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7328,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z270,Z3831,Z270,Z270⟩,⟨(R Z1195 u85 85),Z4632,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2074 112),(R (R Z6538 u34 34) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2965,(R (R Z7527 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u25 (R u1 Z423 1) 25),Z4052,(R u25 (R u1 Z423 1) 25),(R u25 (R u1 Z423 1) 25)⟩,⟨(R u32 Z1414 32),(R Z4854 u29 29),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2243 48),(R (R Z6840 u34 34) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3156,Z7775,Z3156,Z3156⟩⟩,⟨⟨Z640,Z4230,Z640,Z640⟩,⟨(R u32 Z1630 32),(R Z5368 u29 29),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7072 u34 34) u77 77) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3378⟩⟩,⟨⟨⟨Z154,Z3658,Z154,Z154⟩,⟨(R u116 Z1019 116),Z4486,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1989,Z6156,Z1989,Z1989⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7376,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z299,Z3870,Z299,Z299⟩,⟨(R u96 Z1232 96),Z4676,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2139,Z6569,Z2139,Z2139⟩,⟨(R (R Z3020 u51 51) u57 57),Z7562,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z505 74),Z4106,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1452 96),Z4971,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),Z6892,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3233,Z7851,Z3233,Z3233⟩⟩,⟨⟨Z737,Z4276,Z737,Z737⟩,⟨(R u96 Z1653 96),Z5563,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),Z7099,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3434⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3701,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z4538 u29 29),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2017,(R Z6293 u77 77),Z2017,Z2017⟩,⟨(R Z2834 u115 115),(R Z7415 u77 77),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z340,Z3886,Z340,Z340⟩,⟨(R u25 Z1309 25),Z4716,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2201,Z6735,Z2201,Z2201⟩,⟨(R Z3050 u115 115),Z7614,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z535,Z4154,Z535,Z535⟩,⟨(R u32 Z1534 32),(R Z5077 u29 29),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2315,Z6950,Z2315,Z2315⟩,Z3261⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4334,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,Z5689,Z1796,Z1796⟩,⟨(R u48 Z2467 48),Z7145,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3525,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z904 u17 17),Z4394,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5800,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2517 113),Z7307,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨(R u21 Z1160 21),Z4602,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2045 48),(R (R Z6412 u34 34) u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2930 113),(R Z7473 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z389,Z4022,Z389,Z389⟩,⟨Z1396,Z4763,Z1396,Z1396⟩,⟨Z2231,Z6798,Z2231,Z2231⟩,⟨Z3134,(R (R Z7751 u34 34) u98 98),Z3134,Z3134⟩⟩,⟨⟨(R u74 Z593 74),Z4202,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1600 96),Z5223,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2359 48),(R Z7053 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z4452,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u118 Z1953 118),(R Z6109 u77 77),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7353 u34 34) u98 98),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z283,Z3855,Z283,Z283⟩,⟨(R Z1200 u85 85),Z4644,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2084,(R (R Z6554 u34 34) u98 98),Z2084,Z2084⟩,⟨Z2985,Z7532,Z2985,Z2985⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4066,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1424 32),(R Z4910 u29 29),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2253 48),(R (R Z6846 u34 34) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3180 u54 54),Z7781,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z679,Z4238,Z679,Z679⟩,⟨(R u32 Z1639 32),(R Z5463 u29 29),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2399,(R Z7078 u77 77),Z2399,Z2399⟩,Z3388⟩⟩,⟨⟨⟨Z159,Z3666,Z159,Z159⟩,⟨(R u116 Z1024 116),Z4496,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1996,(R (R Z6253 u34 34) u98 98),Z1996,Z1996⟩,⟨Z2796,Z7392,Z2796,Z2796⟩⟩,⟨⟨Z310,Z3874,Z310,Z310⟩,⟨(R u96 Z1241 96),Z4686,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2165,Z6596,Z2165,Z2165⟩,⟨Z3026,(R (R Z7590 u34 34) u98 98),Z3026,Z3026⟩⟩,⟨⟨(R u74 Z509 74),Z4124,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1463,Z5030,Z1463,Z1463⟩,⟨Z2295,Z6899,Z2295,Z2295⟩,Z3248⟩,⟨⟨Z748,Z4284,Z748,Z748⟩,⟨(R u96 Z1657 96),Z5576,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),Z7105,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3445⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3707,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u21 Z1096 21),(R Z4550 u29 29),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2021,(R (R (R Z6312 u34 34) u77 77) u98 98),Z2021,Z2021⟩,⟨(R Z2839 u115 115),(R Z7422 u77 77),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z348 u67 67),Z3980,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1333 u10 10),Z4730,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2206,Z6745,Z2206,Z2206⟩,⟨(R Z3077 u52 52),Z7628,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,⟨(R u96 Z1548 96),(R Z5139 u29 29),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,Z6962,Z2329,Z2329⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4350,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5704,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),Z7154,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4366,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u116 Z1850 116),(R Z5720 u29 29),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2478 112),Z7168,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u1 Z201 1),Z3718,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1121 u54 54),Z4566,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2026,(R Z6321 u77 77),Z2026,Z2026⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R (R Z7450 u34 34) u77 77) u98 98),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z354,Z3990,Z354,Z354⟩,⟨(R u74 Z1353 74),(R Z4740 u29 29),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2217,Z6770,Z2217,Z2217⟩,⟨(R u116 Z3087 116),(R (R Z7734 u34 34) u98 98),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z554,Z4174,Z554,Z554⟩,⟨(R u96 Z1559 96),(R Z5147 u29 29),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2342,(R (R Z6997 u34 34) u98 98),Z2342,Z2342⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z35,Z3553,Z35,Z35⟩,⟨(R Z932 u114 114),Z4406,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1907,Z6026,Z1907,Z1907⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7316,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z262,Z3824,Z262,Z262⟩,⟨Z1173,Z4616,Z1173,Z1173⟩,⟨(R u112 Z2061 112),Z6436,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u50 Z2957 50),Z7493,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z403,Z4032,Z403,Z403⟩,⟨(R Z1407 u89 89),Z4771,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2236,(R (R Z6808 u34 34) u98 98),Z2236,Z2236⟩,⟨Z3145,(R (R Z7765 u34 34) u98 98),Z3145,Z3145⟩⟩,⟨⟨Z601,Z4214,Z601,Z601⟩,⟨(R u96 Z1605 96),(R Z5259 u29 29),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2364 48),Z7060,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,(R Z4470 u29 29),Z989,Z989⟩,⟨(R u118 Z1966 118),(R (R Z6130 u34 34) u98 98),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2774 118),(R (R Z7360 u34 34) u98 98),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z292,Z3860,Z292,Z292⟩,⟨(R u32 Z1212 32),Z4656,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2116,(R (R Z6561 u34 34) u98 98),Z2116,Z2116⟩,⟨(R Z2996 u114 114),Z7542,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u74 Z491 74),Z4082,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1432 32),Z4916,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z6860,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3190,Z7801,Z3190,Z3190⟩⟩,⟨⟨(R Z697 u10 10),Z4250,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1646 96),Z5526,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),(R (R Z7085 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3397⟩⟩,⟨⟨⟨Z178,Z3675,Z178,Z178⟩,⟨(R u116 Z1031 116),(R Z4514 u29 29),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2007,Z6259,Z2007,Z2007⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7402 u77 77),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z326,Z3879,Z326,Z326⟩,⟨(R u25 Z1257 25),Z4696,(R u25 Z1257 25),(R u25 Z1257 25)⟩,⟨(R u74 Z2181 74),Z6713,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3037,Z7598,Z3037,Z3037⟩⟩,⟨⟨Z519,Z4138,Z519,Z519⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z5062 u29 29),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2304,(R Z6933 u77 77),Z2304,Z2304⟩,Z3253⟩,⟨⟨Z770,Z4306,Z770,Z770⟩,⟨Z1765,Z5585,Z1765,Z1765⟩,⟨(R u112 Z2437 112),(R (R Z7133 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3512,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u50 Z896 50),(R Z4378 u29 29),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u116 Z1854 116),(R Z5743 u29 29),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2482 112),(R Z7294 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),Z3735,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u118 Z1140 118),Z4578,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2030,(R (R Z6363 u34 34) u98 98),Z2030,Z2030⟩,⟨(R u116 Z2873 116),(R Z7454 u77 77),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z377,Z4000,Z377,Z377⟩,⟨(R u25 Z1371 25),Z4754,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2224,Z6778,Z2224,Z2224⟩,⟨Z3101,(R (R Z7740 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨(R Z562 u67 67),Z4184,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1577 32),Z5176,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2346 u77 77),Z7001,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,Z4422,Z941,Z941⟩,⟨Z1920,(R (R Z6061 u34 34) u98 98),Z1920,Z1920⟩,⟨(R u116 Z2674 116),Z7323,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z266,Z3828,Z266,Z266⟩,⟨Z1192,Z4626,Z1192,Z1192⟩,⟨(R u112 Z2070 112),(R (R Z6534 u34 34) u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,(R (R Z7522 u34 34) u98 98),Z2962,Z2962⟩⟩,⟨⟨(R u1 Z417 1),Z4044,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1411,Z4782,Z1411,Z1411⟩,⟨Z2240,Z6816,Z2240,Z2240⟩,⟨Z3152,Z7769,Z3152,Z3152⟩⟩,⟨⟨Z622,Z4224,Z622,Z622⟩,⟨Z1624,(R Z5266 u29 29),Z1624,Z1624⟩,⟨(R u112 Z2378 112),Z7067,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3373⟩⟩,⟨⟨⟨Z113,Z3651,Z113,Z113⟩,⟨(R Z1014 u52 52),Z4480,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1981,Z6137,Z1981,Z1981⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7368,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z296,Z3866,Z296,Z296⟩,⟨(R u32 Z1219 32),Z4668,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2134,(R (R Z6566 u34 34) u98 98),Z2134,Z2134⟩,⟨Z3006,Z7548,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z500 74),Z4100,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1446 96),Z4929,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),Z6887,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,Z7828,Z3207,Z3207⟩⟩,⟨⟨(R Z721 u77 77),Z4266,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1650 96),(R Z5536 u29 29),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),Z7094,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3427⟩⟩,⟨⟨⟨Z185,Z3684,Z185,Z185⟩,⟨(R u21 Z1045 21),(R Z4530 u29 29),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z2014,Z6285,Z2014,Z2014⟩,⟨Z2823,(R Z7410 u77 77),Z2823,Z2823⟩⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,⟨(R (R (R u25 (R Z1279 u17 17) 25) u29 29) u57 57),Z4706,(R (R (R u25 (R Z1279 u17 17) 25) u29 29) u57 57),(R (R (R u25 (R Z1279 u17 17) 25) u29 29) u57 57)⟩,⟨Z2192,Z6728,Z2192,Z2192⟩,⟨(R Z3046 u115 115),Z7608,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z530,(R Z4148 u29 29),Z530,Z530⟩,⟨(R u32 Z1531 32),Z5069,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2312,(R Z6939 u77 77),Z2312,Z2312⟩,Z3258⟩,⟨⟨(R Z774 u77 77),Z4322,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z5662 u29 29),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z7138,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u50 Z901 50),Z4388,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1871,(R Z5749 u29 29),Z1871,Z1871⟩,⟨(R u112 Z2487 112),(R Z7300 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u21 Z1149 21),Z4588,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2039 48),(R (R Z6409 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2921 113),(R Z7467 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z383,Z4014,Z383,Z383⟩,⟨Z1380,Z4760,Z1380,Z1380⟩,⟨Z2228,Z6793,Z2228,Z2228⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R Z7746 u34 34) u98 98),(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z4194,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1581 32),(R Z5211 u29 29),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2350 48),Z7014,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4442,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1945 u34 34) u54 54),Z6067,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7329,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z275,Z3832,Z275,Z275⟩,⟨(R Z1196 u85 85),Z4634,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 Z2076 112),(R (R Z6540 u34 34) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u50 Z2966 50),(R (R Z7529 u34 34) u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R u1 Z424 1),Z4054,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1418 32),(R Z4858 u29 29),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2247 48),(R (R Z6841 u34 34) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3157,Z7778,Z3157,Z3157⟩⟩,⟨⟨(R Z643 u29 29),Z4232,(R Z643 u29 29),(R Z643 u29 29)⟩,⟨(R u32 Z1636 32),Z5411,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),(R Z7073 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3384⟩⟩,⟨⟨⟨Z156,Z3660,Z156,Z156⟩,⟨Z1021,Z4490,Z1021,Z1021⟩,⟨Z1990,Z6237,Z1990,Z1990⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7379,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z300,Z3871,Z300,Z300⟩,⟨(R u96 Z1235 96),Z4678,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2142,Z6572,Z2142,Z2142⟩,⟨(R (R Z3021 u51 51) u57 57),Z7563,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4110,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u96 Z1456 96),Z4996,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),Z6893,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3234⟩,⟨⟨Z740,Z4278,Z740,Z740⟩,⟨(R u96 Z1654 96),Z5564,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),Z7100,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3436⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3703,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),(R Z4542 u29 29),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53)⟩,⟨Z2018,(R (R (R Z6309 u34 34) u77 77) u98 98),Z2018,Z2018⟩,⟨(R Z2835 u115 115),(R Z7416 u77 77),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z341,Z3974,Z341,Z341⟩,⟨(R u25 Z1312 25),Z4718,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2203,(R (R Z6738 u34 34) u98 98),Z2203,Z2203⟩,⟨(R Z3051 u115 115),Z7616,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z536,Z4156,Z536,Z536⟩,⟨(R u32 Z1535 32),(R Z5091 u29 29),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2319,Z6951,Z2319,Z2319⟩,Z3262⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4340,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1812 u115 115),Z5692,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2469 48),Z7148,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3528,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z920,Z4398,Z920,Z920⟩,⟨(R (R Z1897 u33 33) u53 53),Z5865,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2518 113),(R (R Z7310 u34 34) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z249,Z3764,Z249,Z249⟩,⟨(R u21 Z1161 21),Z4604,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2047 48),Z6413,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),(R Z7484 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z391,Z4024,Z391,Z391⟩,⟨Z1403,Z4767,Z1403,Z1403⟩,⟨Z2232,Z6799,Z2232,Z2232⟩,⟨Z3135,(R (R Z7752 u34 34) u98 98),Z3135,Z3135⟩⟩,⟨⟨(R u74 Z594 74),Z4204,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1601 96),(R Z5236 u29 29),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2360 48),Z7054,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z967,Z4454,Z967,Z967⟩,⟨Z1954,(R Z6111 u77 77),Z1954,Z1954⟩,⟨(R u113 Z2718 113),(R (R Z7354 u34 34) u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z286,Z3856,Z286,Z286⟩,⟨Z1201,Z4646,Z1201,Z1201⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z6555 u34 34) u98 98),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2988,Z7535,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z447 65),Z4070,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1425 32),Z4911,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),(R (R Z6847 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3181,Z7792,Z3181,Z3181⟩⟩,⟨⟨Z680,Z4242,Z680,Z680⟩,⟨(R u32 Z1642 32),Z5520,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2401,(R Z7079 u77 77),Z2401,Z2401⟩,Z3392⟩⟩,⟨⟨⟨Z160,Z3668,Z160,Z160⟩,⟨(R u116 Z1025 116),Z4498,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2001,(R (R Z6254 u34 34) u98 98),Z2001,Z2001⟩,⟨Z2797,Z7393,Z2797,Z2797⟩⟩,⟨⟨Z317,Z3875,Z317,Z317⟩,⟨(R u96 Z1242 96),Z4688,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2166 74),Z6604,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3029,(R (R Z7593 u34 34) u98 98),Z3029,Z3029⟩⟩,⟨⟨(R u74 Z510 74),Z4126,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5057,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2300,(R (R Z6922 u34 34) u98 98),Z2300,Z2300⟩,Z3249⟩,⟨⟨Z749,Z4286,Z749,Z749⟩,⟨(R u96 Z1658 96),Z5578,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z7106,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3446⟩⟩,⟨⟨⟨Z194,Z3708,Z194,Z194⟩,⟨(R u21 Z1098 21),Z4554,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2022,(R Z6313 u77 77),Z2022,Z2022⟩,⟨Z2840,(R (R (R Z7444 u34 34) u77 77) u98 98),Z2840,Z2840⟩⟩,⟨⟨(R Z349 u67 67),Z3982,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u74 Z1347 74),Z4732,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2208,(R Z6764 u77 77),Z2208,Z2208⟩,⟨(R Z3078 u52 52),Z7629,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z544,Z4164,Z544,Z544⟩,⟨(R u96 Z1549 96),(R Z5143 u29 29),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,Z6969,Z2332,Z2332⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4352,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨(R u112 Z2474 112),Z7155,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,Z4370,Z883,Z883⟩,⟨Z1851,(R Z5724 u29 29),Z1851,Z1851⟩,⟨(R u112 Z2479 112),Z7169,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3719,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u118 Z1134 118),Z4568,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2027,(R Z6324 u77 77),Z2027,Z2027⟩,⟨(R u118 Z2869 118),(R (R (R Z7451 u34 34) u77 77) u98 98),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z365,Z3992,Z365,Z365⟩,⟨(R Z1355 u89 89),Z4743,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2218,Z6771,Z2218,Z2218⟩,⟨(R u116 Z3092 116),(R (R Z7737 u34 34) u98 98),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z557,Z4176,Z557,Z557⟩,⟨(R u96 Z1560 96),Z5151,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2343 u77 77),(R (R Z6998 u34 34) u98 98),(R Z2343 u77 77),(R Z2343 u77 77)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3555,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z933 u114 114),Z4410,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1912,Z6029,Z1912,Z1912⟩,⟨(R u116 Z2671 116),Z7318,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z263,Z3825,Z263,Z263⟩,⟨Z1180,Z4618,Z1180,Z1180⟩,⟨(R u112 Z2064 112),Z6440,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,Z7497,Z2958,Z2958⟩⟩,⟨⟨Z404,Z4034,Z404,Z404⟩,⟨(R Z1408 u89 89),Z4772,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2237,Z6809,Z2237,Z2237⟩,⟨Z3147,(R (R Z7766 u34 34) u98 98),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z605 74),Z4216,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1606 96),(R Z5263 u29 29),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2375 112),Z7061,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z990,Z4474,Z990,Z990⟩,⟨(R u118 Z1970 118),(R (R Z6132 u34 34) u98 98),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2775 118),(R (R Z7361 u34 34) u98 98),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z293,Z3861,Z293,Z293⟩,⟨(R u32 Z1215 32),Z4658,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2121,(R (R Z6562 u34 34) u98 98),Z2121,Z2121⟩,⟨(R Z2997 u114 114),Z7543,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u74 Z495 74),Z4090,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1440 96),Z4922,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z6861,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3191,Z7813,Z3191,Z3191⟩⟩,⟨⟨(R u74 Z714 74),Z4254,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1647 96),Z5528,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2406 48),Z7087,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3399⟩⟩,⟨⟨⟨Z179,Z3677,Z179,Z179⟩,⟨(R u116 Z1034 116),(R Z4518 u29 29),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2009,Z6265,Z2009,Z2009⟩,⟨Z2815,(R Z7403 u77 77),Z2815,Z2815⟩⟩,⟨⟨Z328,Z3880,Z328,Z328⟩,⟨(R (R u25 (R Z1275 u17 17) 25) u29 29),Z4698,(R (R u25 (R Z1275 u17 17) 25) u29 29),(R (R u25 (R Z1275 u17 17) 25) u29 29)⟩,⟨(R Z2183 u98 98),Z6715,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3038,Z7601,Z3038,Z3038⟩⟩,⟨⟨Z522,Z4142,Z522,Z522⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5063,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2305,(R (R (R Z6936 u34 34) u77 77) u98 98),Z2305,Z2305⟩,Z3254⟩,⟨⟨(R Z771 u77 77),Z4310,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1770,Z5597,Z1770,Z1770⟩,⟨(R u48 Z2456 48),(R (R Z7134 u34 34) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3514,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z897,Z4382,Z897,Z897⟩,⟨(R u116 Z1863 116),(R Z5744 u29 29),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2483 112),(R (R (R Z7297 u34 34) u77 77) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3756,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u118 Z1141 118),Z4582,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2032 48),(R (R Z6364 u34 34) u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z7459 u77 77),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z378,Z4002,Z378,Z378⟩,⟨(R u25 Z1374 25),Z4756,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2225,(R Z6779 u77 77),Z2225,Z2225⟩,⟨Z3105,(R (R Z7741 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z563 u67 67),Z4186,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1578 32),Z5178,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2347 u77 77),Z7005,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3321⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3561,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z942,(R Z4426 u29 29),Z942,Z942⟩,⟨Z1922,(R (R Z6062 u34 34) u98 98),Z1922,Z1922⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7324,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z267,Z3829,Z267,Z267⟩,⟨Z1193,Z4628,Z1193,Z1193⟩,⟨(R u112 Z2071 112),(R (R Z6535 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u50 Z2963 50),(R (R Z7523 u34 34) u98 98),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R u25 (R u1 Z420 1) 25),Z4046,(R u25 (R u1 Z420 1) 25),(R u25 (R u1 Z420 1) 25)⟩,⟨(R Z1412 u89 89),(R Z4802 u29 29),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2241,Z6817,Z2241,Z2241⟩,⟨Z3153,Z7773,Z3153,Z3153⟩⟩,⟨⟨Z633,Z4226,Z633,Z633⟩,⟨(R u32 Z1627 32),(R Z5267 u29 29),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2385 112),(R Z7068 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3375⟩⟩,⟨⟨⟨Z141,Z3654,Z141,Z141⟩,⟨(R Z1015 u52 52),Z4482,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1984,Z6140,Z1984,Z1984⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7370,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z297,Z3868,Z297,Z297⟩,⟨(R u32 Z1221 32),Z4670,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2135,(R (R Z6567 u34 34) u98 98),Z2135,Z2135⟩,⟨Z3009,Z7550,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z501 74),Z4102,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1450 96),Z4931,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),Z6888,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3211,Z7830,Z3211,Z3211⟩⟩,⟨⟨Z724,(R Z4270 u29 29),Z724,Z724⟩,⟨(R u96 Z1651 96),(R Z5537 u29 29),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),(R (R Z7097 u34 34) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3428⟩⟩,⟨⟨⟨Z186,Z3688,Z186,Z186⟩,⟨(R (R u21 (R Z1063 u17 17) 21) u29 29),(R Z4534 u29 29),(R (R u21 (R Z1063 u17 17) 21) u29 29),(R (R u21 (R Z1063 u17 17) 21) u29 29)⟩,⟨Z2015,Z6288,Z2015,Z2015⟩,⟨Z2827,(R (R (R Z7413 u34 34) u77 77) u98 98),Z2827,Z2827⟩⟩,⟨⟨Z335,Z3884,Z335,Z335⟩,⟨(R (R (R u25 (R Z1280 u17 17) 25) u29 29) u57 57),Z4710,(R (R (R u25 (R Z1280 u17 17) 25) u29 29) u57 57),(R (R (R u25 (R Z1280 u17 17) 25) u29 29) u57 57)⟩,⟨Z2197,Z6732,Z2197,Z2197⟩,⟨(R Z3047 u115 115),Z7609,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z531,Z4150,Z531,Z531⟩,⟨(R u32 Z1532 32),Z5070,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2313,(R Z6944 u77 77),Z2313,Z2313⟩,Z3259⟩,⟨⟨Z775,(R Z4326 u29 29),Z775,Z775⟩,⟨(R (R Z1789 u33 33) u51 51),Z5671,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2464 48),Z7141,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u50 Z902 50),Z4390,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1873,(R Z5752 u29 29),Z1873,Z1873⟩,⟨(R u113 Z2515 113),(R Z7305 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1151 21),Z4590,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u48 Z2041 48),(R (R Z6410 u34 34) u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2924 113),(R Z7470 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z385,Z4018,Z385,Z385⟩,⟨Z1385,Z4761,Z1385,Z1385⟩,⟨Z2229,(R (R Z6796 u34 34) u98 98),Z2229,Z2229⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R Z7747 u34 34) u98 98),(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z590,Z4196,Z590,Z590⟩,⟨(R u32 Z1582 32),Z5213,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2351 48),Z7018,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3325⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3614,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z959 u17 17) u51 51),Z4446,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1948 u54 54),Z6098,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7330,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z276,Z3852,Z276,Z276⟩,⟨(R Z1197 u85 85),Z4638,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2079,(R (R Z6542 u34 34) u98 98),Z2079,Z2079⟩,⟨Z2973,(R (R Z7530 u34 34) u98 98),Z2973,Z2973⟩⟩,⟨⟨(R u25 (R u1 Z426 1) 25),Z4056,(R u25 (R u1 Z426 1) 25),(R u25 (R u1 Z426 1) 25)⟩,⟨(R u32 Z1419 32),Z4889,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2248 48),(R (R Z6844 u34 34) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,Z7779,Z3158,Z3158⟩⟩,⟨⟨(R Z644 u29 29),Z4234,(R Z644 u29 29),(R Z644 u29 29)⟩,⟨(R u32 Z1637 32),(R Z5455 u29 29),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2389 112),(R Z7074 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3385⟩⟩,⟨⟨⟨Z157,Z3663,Z157,Z157⟩,⟨(R u116 Z1022 116),Z4492,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1993,Z6243,Z1993,Z1993⟩,⟨Z2787,Z7381,Z2787,Z2787⟩⟩,⟨⟨Z308,Z3872,Z308,Z308⟩,⟨(R u96 Z1236 96),Z4680,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2159 u10 10),Z6573,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7588 u34 34) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4114,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u96 Z1457 96),Z5001,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),Z6897,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3235⟩,⟨⟨Z742,Z4280,Z742,Z742⟩,⟨(R u96 Z1655 96),Z5571,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),Z7103,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3437⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3704,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),(R Z4546 u29 29),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53)⟩,⟨Z2019,(R (R (R Z6310 u34 34) u77 77) u98 98),Z2019,Z2019⟩,⟨(R Z2836 u115 115),(R Z7419 u77 77),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z346,Z3976,Z346,Z346⟩,⟨(R u25 Z1314 25),Z4722,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨Z2204,Z6739,Z2204,Z2204⟩,⟨Z3052,Z7617,Z3052,Z3052⟩⟩,⟨⟨Z537,Z4158,Z537,Z537⟩,⟨(R u96 Z1546 96),(R Z5116 u29 29),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2326,Z6955,Z2326,Z2326⟩,Z3264⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4346,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5695,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2471 48),Z7150,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z4400,Z926,Z926⟩,⟨Z1899,(R (R Z5990 u34 34) u98 98),Z1899,Z1899⟩,⟨(R u113 Z2519 113),Z7311,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z258,Z3820,Z258,Z258⟩,⟨(R u21 Z1162 21),Z4606,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u48 Z2048 48),Z6417,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),(R Z7488 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z392,Z4026,Z392,Z392⟩,⟨Z1404,Z4768,Z1404,Z1404⟩,⟨Z2233,Z6802,Z2233,Z2233⟩,⟨Z3137,(R (R Z7753 u34 34) u98 98),Z3137,Z3137⟩⟩,⟨⟨(R u74 Z595 74),Z4206,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1602 96),(R Z5247 u29 29),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2361 48),Z7055,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z985 u67 67) u115 115),Z4458,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u118 Z1958 118),(R Z6112 u77 77),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2719 113),(R (R Z7355 u34 34) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z287,Z3857,Z287,Z287⟩,⟨(R u32 Z1206 32),Z4650,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R Z6556 u34 34) u98 98),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2991,Z7537,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z486 74),Z4074,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1426 32),Z4912,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),Z6848,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3182 u54 54),Z7796,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z681,Z4244,Z681,Z681⟩,⟨(R u96 Z1643 96),(R Z5521 u29 29),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),(R Z7080 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3393⟩⟩,⟨⟨⟨Z161,Z3670,Z161,Z161⟩,⟨(R u116 Z1028 116),Z4502,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2002,(R (R Z6255 u34 34) u98 98),Z2002,Z2002⟩,⟨Z2807,Z7395,Z2807,Z2807⟩⟩,⟨⟨Z320,Z3876,Z320,Z320⟩,⟨(R u96 Z1244 96),Z4690,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2169 74),Z6613,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3031,(R (R Z7594 u34 34) u98 98),Z3031,Z3031⟩⟩,⟨⟨(R u74 Z511 74),Z4130,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5058,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2301,Z6924,Z2301,Z2301⟩,Z3250⟩,⟨⟨Z767,Z4290,Z767,Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5579,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2434 112),(R (R Z7128 u34 34) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3710,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u21 Z1100 21),Z4558,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2023,(R Z6317 u77 77),Z2023,Z2023⟩,⟨(R (R Z2861 u52 52) u54 54),(R (R (R Z7445 u34 34) u77 77) u98 98),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨(R Z351 u67 67),Z3984,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u74 Z1349 74),Z4733,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2209,Z6765,Z2209,Z2209⟩,⟨(R u116 Z3080 116),Z7630,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z545,Z4166,Z545,Z545⟩,⟨(R u96 Z1556 96),(R Z5144 u29 29),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,(R (R Z6992 u34 34) u98 98),Z2333,Z2333⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4354,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1827,Z5706,Z1827,Z1827⟩,⟨(R u112 Z2475 112),Z7156,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3508,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z894,Z4374,Z894,Z894⟩,⟨(R u116 Z1852 116),(R Z5731 u29 29),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2480 112),Z7172,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),Z3721,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u118 Z1137 118),Z4570,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2028,(R (R Z6361 u34 34) u98 98),Z2028,Z2028⟩,⟨(R u118 Z2870 118),(R (R (R Z7452 u34 34) u77 77) u98 98),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z374,Z3994,Z374,Z374⟩,⟨Z1360,Z4745,Z1360,Z1360⟩,⟨Z2219,Z6775,Z2219,Z2219⟩,⟨(R u116 Z3093 116),(R (R Z7738 u34 34) u98 98),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z559 u67 67),Z4178,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1561 96),Z5158,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2344 u77 77),(R (R Z6999 u34 34) u98 98),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z934 u114 114),Z4414,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1918,(R Z6042 u77 77),Z1918,Z1918⟩,⟨(R u116 Z2672 116),Z7319,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z264,Z3826,Z264,Z264⟩,⟨Z1184,Z4622,Z1184,Z1184⟩,⟨(R u112 Z2065 112),Z6444,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,Z7499,Z2959,Z2959⟩⟩,⟨⟨Z405,Z4038,Z405,Z405⟩,⟨(R Z1409 u89 89),(R Z4773 u29 29),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2238,Z6810,Z2238,Z2238⟩,⟨Z3150,(R (R Z7767 u34 34) u98 98),Z3150,Z3150⟩⟩,⟨⟨(R u74 Z606 74),Z4218,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1607 96),(R Z5264 u29 29),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2376 112),Z7064,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3343⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z991,Z4476,Z991,Z991⟩,⟨(R Z1972 u98 98),Z6133,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u118 Z2776 118),Z7362,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z294,Z3862,Z294,Z294⟩,⟨(R u32 Z1216 32),Z4662,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2131,(R (R Z6563 u34 34) u98 98),Z2131,Z2131⟩,⟨Z2999,Z7544,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z497 74),Z4094,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1444 96),Z4923,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),Z6865,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u118 Z3193 118),Z7817,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u74 Z715 74),Z4258,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1648 96),Z5529,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),Z7091,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3424⟩⟩,⟨⟨⟨Z180,Z3680,Z180,Z180⟩,⟨(R u116 Z1035 116),(R Z4522 u29 29),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2010,Z6268,Z2010,Z2010⟩,⟨Z2821,(R Z7404 u77 77),Z2821,Z2821⟩⟩,⟨⟨Z329,Z3881,Z329,Z329⟩,⟨(R (R (R u25 (R Z1276 u17 17) 25) u29 29) u57 57),Z4700,(R (R (R u25 (R Z1276 u17 17) 25) u29 29) u57 57),(R (R (R u25 (R Z1276 u17 17) 25) u29 29) u57 57)⟩,⟨Z2189,(R (R Z6721 u34 34) u98 98),Z2189,Z2189⟩,⟨Z3041,Z7603,Z3041,Z3041⟩⟩,⟨⟨Z525,Z4144,Z525,Z525⟩,⟨Z1519,Z5065,Z1519,Z1519⟩,⟨Z2310,(R Z6937 u77 77),Z2310,Z2310⟩,Z3255⟩,⟨⟨(R Z772 u77 77),Z4314,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1772,(R Z5603 u29 29),Z1772,Z1772⟩,⟨(R u48 Z2458 48),(R (R Z7135 u34 34) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3515,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u50 Z898 50),Z4384,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u116 Z1864 116),(R Z5745 u29 29),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2484 112),(R Z7298 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z3758,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R Z1142 u85 85),Z4584,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2035 48),Z6369,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z7460 u77 77),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z379,(R Z4006 u29 29),Z379,Z379⟩,⟨(R u25 Z1375 25),(R Z4757 u29 29),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2226,(R Z6780 u77 77),Z2226,Z2226⟩,⟨Z3108,(R (R Z7744 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨(R Z564 u67 67),Z4190,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1579 32),Z5193,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2348,Z7009,Z2348,Z2348⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z944,Z4430,Z944,Z944⟩,⟨Z1923,(R (R Z6064 u34 34) u98 98),Z1923,Z1923⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7325,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z268,Z3830,Z268,Z268⟩,⟨Z1194,Z4630,Z1194,Z1194⟩,⟨(R u112 Z2073 112),(R (R Z6536 u34 34) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u50 Z2964 50),(R (R Z7524 u34 34) u98 98),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u1 Z421 1),Z4050,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1413,Z4848,Z1413,Z1413⟩,⟨Z2242,(R (R Z6839 u34 34) u98 98),Z2242,Z2242⟩,⟨Z3155,Z7774,Z3155,Z3155⟩⟩,⟨⟨(R Z639 u29 29),Z4228,(R Z639 u29 29),(R Z639 u29 29)⟩,⟨(R u32 Z1629 32),Z5362,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),(R Z7069 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3376⟩⟩,⟨⟨⟨Z149,Z3656,Z149,Z149⟩,⟨Z1018,Z4484,Z1018,Z1018⟩,⟨Z1987,Z6153,Z1987,Z1987⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7375,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z298,Z3869,Z298,Z298⟩,⟨(R u96 Z1229 96),Z4674,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R (R Z6568 u34 34) u98 98),Z2136,Z2136⟩,⟨Z3018,Z7551,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z504 74),Z4104,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1451 96),Z4960,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),(R (R Z6891 u34 34) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3222,Z7832,Z3222,Z3222⟩⟩,⟨⟨Z735,Z4274,Z735,Z735⟩,⟨(R u96 Z1652 96),(R Z5541 u29 29),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),Z7098,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3433⟩⟩,⟨⟨⟨Z187,Z3699,Z187,Z187⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R Z4536 u29 29),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,⟨Z2016,Z6292,Z2016,Z2016⟩,⟨Z2833,(R Z7414 u77 77),Z2833,Z2833⟩⟩,⟨⟨Z336,Z3885,Z336,Z336⟩,⟨Z1307,Z4714,Z1307,Z1307⟩,⟨Z2199,Z6734,Z2199,Z2199⟩,⟨(R Z3049 u115 115),Z7611,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z533,Z4152,Z533,Z533⟩,⟨(R u32 Z1533 32),Z5072,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2314,(R (R Z6949 u34 34) u98 98),Z2314,Z2314⟩,Z3260⟩,⟨⟨Z777,Z4332,Z777,Z777⟩,⟨(R (R Z1791 u33 33) u51 51),Z5687,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z7143,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3524,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u50 Z903 50),Z4392,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5777,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2516 113),(R Z7306 u77 77),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3762,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u21 Z1159 21),Z4600,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2044 48),(R (R Z6411 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2927 113),(R Z7472 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z386,Z4020,Z386,Z386⟩,⟨Z1395,Z4762,Z1395,Z1395⟩,⟨Z2230,Z6797,Z2230,Z2230⟩,⟨Z3132,(R (R Z7750 u34 34) u98 98),Z3132,Z3132⟩⟩,⟨⟨(R Z591 u10 10),Z4198,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1599 96),Z5214,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2352 48),Z7021,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4450,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6105,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7331,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z277,Z3854,Z277,Z277⟩,⟨(R Z1198 u85 85),Z4642,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2083,(R (R Z6544 u34 34) u98 98),Z2083,Z2083⟩,⟨Z2984,Z7531,Z2984,Z2984⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4058,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1420 32),Z4904,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),(R (R Z6845 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3179 u54 54),Z7780,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z671,Z4236,Z671,Z671⟩,⟨(R u32 Z1638 32),(R Z5459 u29 29),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),(R Z7075 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3386⟩⟩,⟨⟨⟨Z158,Z3665,Z158,Z158⟩,⟨Z1023,Z4494,Z1023,Z1023⟩,⟨Z1995,Z6244,Z1995,Z1995⟩,⟨Z2795,Z7382,Z2795,Z2795⟩⟩,⟨⟨Z309,Z3873,Z309,Z309⟩,⟨(R u96 Z1238 96),Z4682,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2162 u10 10) u34 34),Z6588,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7589 u34 34) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z508 74),Z4122,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u96 Z1458 96),(R Z5007 u29 29),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z6898,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3236⟩,⟨⟨Z746,Z4282,Z746,Z746⟩,⟨(R u96 Z1656 96),Z5574,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),Z7104,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3439⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3706,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1095,(R Z4548 u29 29),Z1095,Z1095⟩,⟨Z2020,(R (R (R Z6311 u34 34) u77 77) u98 98),Z2020,Z2020⟩,⟨(R Z2838 u115 115),(R Z7421 u77 77),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z347 u67 67),Z3978,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u25 Z1316 25),Z4726,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2205,Z6740,Z2205,Z2205⟩,⟨Z3075,Z7627,Z3075,Z3075⟩⟩,⟨⟨Z538,Z4160,Z538,Z538⟩,⟨(R u96 Z1547 96),Z5137,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2327,(R (R Z6961 u34 34) u98 98),Z2327,Z2327⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4348,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5697,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2472 112),Z7151,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z930,Z4402,Z930,Z930⟩,⟨Z1901,Z6014,Z1901,Z1901⟩,⟨(R u113 Z2520 113),Z7312,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z260,Z3821,Z260,Z260⟩,⟨(R u21 Z1164 21),Z4610,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2050 48),Z6424,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2942 u89 89),(R (R Z7491 u34 34) u98 98),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z398,Z4028,Z398,Z398⟩,⟨Z1405,Z4769,Z1405,Z1405⟩,⟨Z2234,Z6804,Z2234,Z2234⟩,⟨Z3141,(R (R Z7763 u34 34) u98 98),Z3141,Z3141⟩⟩,⟨⟨Z599,(R Z4210 u29 29),Z599,Z599⟩,⟨(R u96 Z1603 96),Z5249,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2362 48),(R (R Z7058 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z986 u67 67) u115 115),Z4462,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1959,Z6113,Z1959,Z1959⟩,⟨(R u113 Z2724 113),(R (R Z7358 u34 34) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z288,Z3858,Z288,Z288⟩,⟨(R u32 Z1209 32),Z4652,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z6558 u34 34) u98 98),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z2993 u114 114),Z7538,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4078 u29 29),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1430 32),Z4913,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),Z6849,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3184 u54 54),Z7799,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z694 u10 10),Z4246,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1644 96),Z5524,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2403 48),(R Z7081 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3394⟩⟩,⟨⟨⟨Z164,Z3672,Z164,Z164⟩,⟨Z1029,Z4506,Z1029,Z1029⟩,⟨Z2004,(R (R Z6256 u34 34) u98 98),Z2004,Z2004⟩,⟨(R (R Z2809 u51 51) u53 53),Z7397,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z321,Z3877,Z321,Z321⟩,⟨(R u96 Z1245 96),Z4692,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2172 74),Z6616,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3032,(R (R Z7595 u34 34) u98 98),Z3032,Z3032⟩⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,⟨(R (R Z1515 u77 77) u89 89),Z5059,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2302,Z6930,Z2302,Z2302⟩,Z3251⟩,⟨⟨Z768,Z4296,Z768,Z768⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5581,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2435 112),(R (R Z7129 u34 34) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3712,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u21 Z1101 21),Z4562,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2024,(R Z6318 u77 77),Z2024,Z2024⟩,⟨(R Z2865 u52 52),(R (R (R Z7446 u34 34) u77 77) u98 98),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z352 u67 67),Z3986,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u74 Z1350 74),Z4734,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2212,Z6766,Z2212,Z2212⟩,⟨Z3081,Z7631,Z3081,Z3081⟩⟩,⟨⟨Z548,Z4168,Z548,Z548⟩,⟨(R u96 Z1557 96),(R Z5145 u29 29),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2335,(R (R Z6993 u34 34) u98 98),Z2335,Z2335⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4358,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1843 u52 52),Z5707,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2476 112),Z7157,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38742 ok38742)
