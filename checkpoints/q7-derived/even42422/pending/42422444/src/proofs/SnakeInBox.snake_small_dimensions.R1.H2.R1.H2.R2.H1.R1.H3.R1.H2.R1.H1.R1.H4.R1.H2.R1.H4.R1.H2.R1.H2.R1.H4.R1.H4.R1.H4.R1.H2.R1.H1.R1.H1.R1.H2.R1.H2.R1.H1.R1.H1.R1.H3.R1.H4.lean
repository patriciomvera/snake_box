import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s13435 : Store4 := (node (node (node (node (node (lf 110512261177481) (lf 118211393167559) (lf 139654890217658) (lf 130851011412042)) (node (lf 3624255527) (lf 6040502355) (lf 3482023) (lf 14093533258)) (node (lf 16174686377) (lf 16980353243) (lf 9150666036628746534988) (lf 1108013059601661966)) (node (lf 12416622761) (lf 69276749652014) (lf 1062940780182470694) (lf 8707908135768241799218))) (node (node (lf 14295474329) (lf 1044953874766045320) (lf 115457138711704186097745982) (lf 16778215438)) (node (lf 128105521160359) (lf 1761367) (lf 7379481334988652527632) (lf 135255500439656)) (node (lf 1387172460931514421) (lf 1827025) (lf 127554154463336) (lf 1071939182068842518)) (node (lf 4094124077) (lf 9445818464107210014928) (lf 1044950569250865185) (lf 1099009158747635786))) (node (node (lf 14563877015) (lf 1695823) (lf 3449251) (lf 15570600040)) (node (lf 103365905588388) (lf 135804653068487) (lf 9371864816135868874792) (lf 108862657576974)) (node (lf 30239992635415) (lf 2007205) (lf 17248911468) (lf 1125997774384349234)) (node (lf 12819325111) (lf 69827109511255) (lf 1157560360539963508) (lf 12819325111))) (node (node (lf 270365) (lf 130856783577295) (lf 3375425) (lf 108863597101106)) (node (lf 1071961176731410598) (lf 16711884953) (lf 9150503893848021368884) (lf 1071965570347876366)) (node (lf 7010591510958326464662) (lf 1941613) (lf 1157562553255018518) (lf 8707755006783841157158)) (node (lf 2105533) (lf 66528440295513) (lf 91268592222222) (lf 2105533)))) (node (node (node (lf 109962438246537) (lf 14362984647) (lf 2072701) (lf 10066509838)) (node (lf 12215238823) (lf 14631485651) (lf 3506553) (lf 16375513162)) (node (lf 31889461510195) (lf 8523604055) (lf 9372062994310682837068) (lf 1108019656671526926)) (node (lf 1531963) (lf 140203773255855) (lf 1157562554328760358) (lf 1107994367903744070))) (node (node (lf 14228357272) (lf 6040436811) (lf 9445881521099733975230) (lf 108861718052886)) (node (lf 8560118005452542083208) (lf 65427317907539) (lf 9371765728147973521432) (lf 135255768875116)) (node (lf 134702859460787) (lf 2105565) (lf 1343649) (lf 891803996690890790)) (node (lf 8389107741) (lf 68727597867061) (lf 1098993765584617505) (lf 9076861049233799479378))) (node (node (lf 1794205) (lf 52232104534087) (lf 3408153) (lf 16510124150)) (node (lf 1433647) (lf 9076798001593970114710) (lf 9371864818334892130348) (lf 801731996492808206)) (node (lf 65424633159703) (lf 66528037642281) (lf 91262015512590) (lf 1126008769500627014)) (node (lf 17114325175) (lf 65978684325942) (lf 1343624) (lf 17114325175))) (node (node (lf 1319065) (lf 7583965201) (lf 3522881) (lf 129754318340146)) (node (lf 3288703017) (lf 67626072694859) (lf 9371864823832450269238) (lf 127550328750094)) (node (lf 9076653869361651826838) (lf 68726792233005) (lf 108862658322502) (lf 1098969576328740902)) (node (lf 1450145) (lf 9445854497302812360920) (lf 137448081276942) (lf 1450145)))) (node (node (node (lf 43432789811215) (lf 7047094345) (lf 139105067180253) (lf 13288128526)) (node (lf 1333122668064800809) (lf 64327672045651) (lf 3359103) (lf 129756465823826)) (node (lf 102816619602099) (lf 14967038159) (lf 9372026973210245202010) (lf 1107975678353915926)) (node (lf 11585104751533025091634) (lf 139654017433774) (lf 1157562555134066738) (lf 9076743949046417866822))) (node (node (lf 47282624069655) (lf 7315497035) (lf 1056893) (lf 134150485868566)) (node (lf 376876) (lf 65426780905495) (lf 6715398556030482104350) (lf 137455329034356)) (node (lf 16443187381) (lf 2105553) (lf 11946696754) (lf 1062940782531280934)) (node (lf 16980091067) (lf 65978550091828) (lf 1157560359734657128) (lf 16980091067))) (node (node (lf 119859250970780) (lf 52232104534031) (lf 3490079) (lf 11140677670)) (node (lf 3154436111) (lf 14564384981) (lf 9150404811357684154414) (lf 1107976775717404686)) (node (lf 135802102669479) (lf 65978214719528) (lf 115454224113678) (lf 137449960325194)) (node (lf 1564861) (lf 139654621749462) (lf 1114186) (lf 1564861))) (node (node (lf 12148088997) (lf 14027448465) (lf 3539291) (lf 13288161350)) (node (lf 11879702701) (lf 16846135515) (lf 9372080996614564446262) (lf 135247849668622)) (node (lf 3825639465) (lf 68177036410924) (lf 141303083204716) (lf 9002956955159259398182)) (node (lf 696393) (lf 2056315) (lf 97867541839922) (lf 696393)))) (node (node (node (lf 42884040622095) (lf 128106595147913) (lf 9445872510601273245884) (lf 15838576654)) (node (lf 128104447402149) (lf 14832804051) (lf 3539327) (lf 137453047332946)) (node (lf 12483739827) (lf 778273) (lf 141302814277665) (lf 891795194558070806)) (node (lf 138001528610995) (lf 62129722695729) (lf 141303216980042) (lf 1108000964973576266))) (node (node (lf 117659959230615) (lf 15839396045) (lf 2105597) (lf 11946721330)) (node (lf 7315267629) (lf 122609976631495) (lf 9371765736944066543656) (lf 1107967979624251406)) (node (lf 1499191) (lf 2007273) (lf 15570108449) (lf 97867541332018)) (node (lf 4228341807) (lf 16980549813) (lf 1099009158747635745) (lf 4228341807))) (node (node (lf 10551960982613844549654) (lf 131405666967751) (lf 3424565) (lf 130853024677926)) (node (lf 91277957943850287122137102) (lf 16711885013) (lf 9298086850338686091310) (lf 1044932977064558606)) (node (lf 135801968418983) (lf 16175145129) (lf 141304022384654) (lf 1126029660221554796)) (node (lf 2105535) (lf 2039929) (lf 16375677044) (lf 2105535))) (node (node (lf 30239724216359) (lf 1728595) (lf 3514795) (lf 130855172161606)) (node (lf 11879686313) (lf 8389369947) (lf 9298239987019668127816) (lf 1108000964973576206)) (node (lf 12416639157) (lf 69826572574799) (lf 891803994342080550) (lf 1044932977064755250)) (node (lf 47834058006599) (lf 69277487677498) (lf 97865662283826) (lf 47834058006599))))) (node (node (node (node (lf 110512261243017) (lf 117661570236615) (lf 1144052860663316666) (lf 135249057988682)) (node (lf 100617059377319) (lf 120410953392339) (lf 3506545) (lf 15570108490)) (node (lf 16174686353) (lf 16980353237) (lf 9298239989218691383372) (lf 1071986461069115406)) (node (lf 16711622837) (lf 61580100878382) (lf 1157555957258895398) (lf 9003056040948131495986))) (node (node (lf 14295670937) (lf 50033081294923) (lf 140204578889967) (lf 11007082518)) (node (lf 128104447402121) (lf 65426915254355) (lf 7600878292670588829712) (lf 137454523727976)) (node (lf 12416622771) (lf 2105567) (lf 141303619846260) (lf 1098960780235718678)) (node (lf 8389107771) (lf 9445818464107210014896) (lf 1044950573076250706) (lf 1108016358136594506))) (node (node (lf 12416393353) (lf 44535523139655) (lf 3482023) (lf 15839035500)) (node (lf 1062952877965025444) (lf 135804116066455) (lf 9298239969427482083368) (lf 11006459918)) (node (lf 65424633258023) (lf 134156258181284) (lf 16375513121) (lf 1044943976207810630)) (node (lf 12819325103) (lf 69277286588502) (lf 1157562559563251828) (lf 12819325103))) (node (node (lf 270353) (lf 130856783569094) (lf 3408193) (lf 11945984050)) (node (lf 130853696299174) (lf 1794139) (lf 9371864822732938641460) (lf 1098987168514752526)) (node (lf 9076653869361651925158) (lf 68727060930637) (lf 97867541135393) (lf 9002902911963730853926)) (node (lf 1515697) (lf 66528440295481) (lf 97865662087182) (lf 1515697)))) (node (node (node (lf 109962438312073) (lf 1646665) (lf 68727732084845) (lf 1343502)) (node (lf 1384489) (lf 1744981) (lf 3375485) (lf 16509747274)) (node (lf 3624304691) (lf 8523604047) (lf 9372081008709192351820) (lf 891802896239738902)) (node (lf 4094124083) (lf 139654084813006) (lf 945853783786012705) (lf 8560235114981610897478))) (node (node (lf 14228553880) (lf 5436448843) (lf 9445881518900173848766) (lf 10066935830)) (node (lf 8560118009301034107016) (lf 65426781003847) (lf 9372026936926361485336) (lf 137454792163436)) (node (lf 12148170917) (lf 1810593) (lf 1343617) (lf 91270471565350)) (node (lf 12685107381) (lf 68727329169461) (lf 1157554862176436328) (lf 8781713156148537688168))) (node (node (lf 1532063) (lf 61028197556295) (lf 3424537) (lf 16778559610)) (node (lf 3288719399) (lf 8120901717) (lf 9372026947921477763116) (lf 891803990382395406)) (node (lf 101717107957927) (lf 62129453998121) (lf 91268122460174) (lf 115459727441994)) (node (lf 12819226783) (lf 69277219209270) (lf 11141185574) (lf 12819226783))) (node (node (lf 1319057) (lf 14027448525) (lf 3547567) (lf 130853829984306)) (node (lf 3288702993) (lf 12765696389844770185298) (lf 9371900852629469298742) (lf 129749620441102)) (node (lf 9076653868811560468630) (lf 68177238007884) (lf 108862658060358) (lf 1107976775717699622)) (node (lf 2105521) (lf 9445854497302812229816) (lf 82472499494934) (lf 2105521)))) (node (node (node (lf 43433863553039) (lf 114912455614601) (lf 139105067180221) (lf 606222)) (node (lf 97318121824421) (lf 7852433491) (lf 3383707) (lf 130855977467986)) (node (lf 102266796671155) (lf 17114587351) (lf 9298276037806919712880) (lf 1125990076863430678)) (node (lf 12685107379) (lf 1974385) (lf 1157552660871446598) (lf 8781695123058330501190))) (node (node (lf 118209782210711) (lf 59929625469003) (lf 1056889) (lf 135249997512726)) (node (lf 475180) (lf 119311441748167) (lf 7379481342685233922078) (lf 137455463252086)) (node (lf 12685058213) (lf 1712289) (lf 13288128545) (lf 1071947981786038310)) (node (lf 12685058221) (lf 68177573347380) (lf 1157562558757945448) (lf 12685058221))) (node (node (lf 1279072875734892573) (lf 61028197556239) (lf 3424553) (lf 115459861659686)) (node (lf 7449468967) (lf 14564384969) (lf 7600896323561772761134) (lf 1125991174495322126)) (node (lf 135802102669463) (lf 61579698176040) (lf 127554154201102) (lf 1044950573277577298)) (node (lf 1564857) (lf 139654621749430) (lf 14093975634) (lf 1564857))) (node (node (lf 12148121765) (lf 14027432137) (lf 3408225) (lf 115462009143366)) (node (lf 11879702697) (lf 14967070931) (lf 9372026955618059157562) (lf 1044950569250865166)) (node (lf 8120639541) (lf 16980517101) (lf 141303217422446) (lf 9003056034351061729318)) (node (lf 696397) (lf 69827377979451) (lf 801732002264268838) (lf 696397)))) (node (node (node (lf 42884040736783) (lf 1044953874766045382) (lf 2089087) (lf 15972810766)) (node (lf 97318121824393) (lf 16443416787) (lf 6715326490739862650896) (lf 129757942218856)) (node (lf 1482805) (lf 106390194915959185433296928) (lf 141303619682337) (lf 8781541974282720559126)) (node (lf 16845889723) (lf 111225898279995991998988336) (lf 141303619682378) (lf 1071984262045827146))) (node (node (lf 1253401) (lf 129757137731789) (lf 2105593) (lf 13288898630)) (node (lf 7315365933) (lf 135804116164807) (lf 8855355982071061905448) (lf 1125982378402168846)) (node (lf 65424767508531) (lf 1908901) (lf 15570575464) (lf 945853789289201714)) (node (lf 8523341883) (lf 16443416757) (lf 1157559260625666158) (lf 8523341883))) (node (node (lf 14966579351) (lf 131406606491847) (lf 3359035) (lf 134151559610406)) (node (lf 131403519221927) (lf 14564368537) (lf 9371873826633658515502) (lf 1062947375842476046)) (node (lf 135801968418967) (lf 16712016073) (lf 1157516373765963798) (lf 7305712385186817523750)) (node (lf 1548473) (lf 66528440393833) (lf 16509894774) (lf 1548473))) (node (node (lf 29689901285415) (lf 50033618231379) (lf 3539297) (lf 134153707094086)) (node (lf 11879686289) (lf 8389369941) (lf 8855365009061525962828) (lf 1062977062656868366)) (node (lf 12416639145) (lf 69826572574767) (lf 141298384846886) (lf 1062947375842672690)) (node (lf 5235081287) (lf 139105067032763) (lf 1107983373995786290) (lf 5235081287))))) (node (node (node (node (lf 92369178460297) (lf 13826064583) (lf 138555311210682) (lf 1044950571398529106)) (node (lf 11678318759) (lf 14363033811) (lf 3424633) (lf 15838576714)) (node (lf 1466419) (lf 14832803997) (lf 9372026965513663807564) (lf 1108015258624950286)) (node (lf 16711622825) (lf 69276682272814) (lf 1157559255793827878) (lf 945864778902487110))) (node (node (lf 14295670941) (lf 5235114059) (lf 140204578824415) (lf 91269531746326)) (node (lf 8560118009301034123428) (lf 48934106587159) (lf 9371765723749927010320) (lf 130857722298476)) (node (lf 103915996995749) (lf 1826977) (lf 10805755926) (lf 1107967979624677398)) (node (lf 4094074925) (lf 9445818463007429755056) (lf 1157552661676752978) (lf 1126034055449444426))) (node (node (lf 7969822190145161576584) (lf 61028331806795) (lf 3514795) (lf 15973253230)) (node (lf 129754989985965) (lf 9076798002144061571222) (lf 7527172396562072010796) (lf 129753378816014)) (node (lf 65424633258007) (lf 1908841) (lf 17248977012) (lf 1071965573972082758)) (node (lf 12819292335) (lf 69277286588470) (lf 1114126) (lf 12819292335))) (node (node (lf 1319071) (lf 7583965263) (lf 3440961) (lf 115460666966066)) (node (lf 130854635831471) (lf 51133398278219) (lf 9372026952319524274228) (lf 1107994367903711246)) (node (lf 9076653869361651925142) (lf 68727060930605) (lf 97867541782578) (lf 1044926379994988582)) (node (lf 1515681) (lf 113643749955258445950812216) (lf 115457848393742) (lf 1515681)))) (node (node (node (lf 900812294652559497) (lf 5973286983) (lf 114852675792889672658288700) (lf 11140382734)) (node (lf 57727649128487) (lf 5973385299) (lf 3391869) (lf 16778215498)) (node (lf 3892740147) (lf 14967070935) (lf 9298239993616737894484) (lf 945846091768283158)) (node (lf 4228341811) (lf 139654084812974) (lf 1044932977064558625) (lf 8707809067571555745862))) (node (node (lf 14228553884) (lf 59928820162635) (lf 2105473) (lf 115458787917846)) (node (lf 3959808045) (lf 47834326425623) (lf 9371765730346996776988) (lf 134156391448686)) (node (lf 134702322573477) (lf 2105561) (lf 2105508) (lf 945847192219435046)) (node (lf 12685107373) (lf 68177774944340) (lf 1157555961688080488) (lf 9076861061328427384936))) (node (node (lf 1794207) (lf 43435743043599) (lf 3391773) (lf 97867675353126)) (node (lf 7449485359) (lf 8120901705) (lf 9372080991117006307372) (lf 91264431472654)) (node (lf 135802102669491) (lf 66527500509225) (lf 141298384551950) (lf 134151425392714)) (node (lf 17114325167) (lf 136905775308983) (lf 11946491954) (lf 17114325167))) (node (node (lf 99517413531813) (lf 14027448521) (lf 3490127) (lf 134152364916786)) (node (lf 7583703081) (lf 138003542139091) (lf 9372026953419035902006) (lf 130849266286606)) (node (lf 3825655849) (lf 68177238007852) (lf 127554355527713) (lf 1125991174495617062)) (node (lf 9445588753034933305504) (lf 9445854497302006923448) (lf 1107967980832997398) (lf 9445588753034933305504)))) (node (node (node (lf 43433863667727) (lf 128107668906183) (lf 9445872513900345000124) (lf 14093533198)) (node (lf 101716168335525) (lf 14564368595) (lf 3408255) (lf 134154512400466)) (node (lf 12215287987) (lf 14967038111) (lf 9372063014101892137072) (lf 747680006481952790)) (node (lf 138001394393267) (lf 62129856946281) (lf 141301337702474) (lf 9003056051943247773766))) (node (node (lf 100066162573463) (lf 129757137731789) (lf 1056881) (lf 137449020801046)) (node (lf 475182) (lf 119311441748119) (lf 7600878300367170224158) (lf 747680004065902606)) (node (lf 16443220149) (lf 9445732885817342951584) (lf 606241) (lf 1125991177314582566)) (node (lf 16980091061) (lf 16712114357) (lf 1157555961956515948) (lf 16980091061))) (node (node (lf 1548445) (lf 61028197523471) (lf 3522857) (lf 127554489745446)) (node (lf 7449468943) (lf 16711885015) (lf 7600959373956556062766) (lf 891810587452260366)) (node (lf 105015642841255) (lf 65977744687144) (lf 141303216979982) (lf 1062964971787092050)) (node (lf 1564849) (lf 136356019486902) (lf 15570370664) (lf 1564849))) (node (node (lf 98967590600869) (lf 16174948553) (lf 3473761) (lf 127556637229126)) (node (lf 11879702673) (lf 16846119123) (lf 8855355999663247949896) (lf 1071972167417741326)) (node (lf 8120639529) (lf 1135039063399170220) (lf 1157522971909570598) (lf 9003074048749571244070)) (node (lf 5637767240) (lf 68727731871803) (lf 1062940780652232742) (lf 5637767240)))) (node (node (node (lf 114910844559497) (lf 972891882211819656) (lf 69827243729007) (lf 16375513102)) (node (lf 128104984289447) (lf 16443482325) (lf 7379409277394614468624) (lf 130857453863016)) (node (lf 64325255864371) (lf 1827037) (lf 1319048) (lf 9076689879462610255894)) (node (lf 16845856947) (lf 111225898279995991730552880) (lf 141303753916490) (lf 1108013059601662026))) (node (node (lf 1261056277933719577) (lf 15839494349) (lf 2105585) (lf 1343562)) (node (lf 130304007577765) (lf 118211661586583) (lf 9150503887250951602216) (lf 91270471270414)) (node (lf 65424767508519) (lf 2007277) (lf 15570313320) (lf 1062947379601047602)) (node (lf 4228309023) (lf 1135043461982617780) (lf 1157560360137310318) (lf 4228309023))) (node (node (lf 999903581619609750) (lf 122059751022790) (lf 3391803) (lf 135251071254566)) (node (lf 131404458746023) (lf 16711885001) (lf 9371765743541136310324) (lf 1044943972181000206)) (node (lf 105015642742935) (lf 15638012073) (lf 1157522970835828758) (lf 801731998103519270)) (node (lf 1548465) (lf 66528440393817) (lf 16778330234) (lf 1548465))) (node (node (lf 3087335463) (lf 5772050515) (lf 3441009) (lf 135253218738246)) (node (lf 16174686381) (lf 8389369885) (lf 8855392030659290234956) (lf 1071984262045827086)) (node (lf 12416639129) (lf 62129856700463) (lf 1157540564095877158) (lf 1071954575231631410)) (node (lf 5771952199) (lf 140204578660539) (lf 945864782526431302) (lf 5771952199))))) (node (node (node (node (lf 109961364504713) (lf 14362935495) (lf 139654822838458) (lf 1098993766927073362)) (node (lf 12215189671) (lf 14631469267) (lf 3449251) (lf 15972810826)) (node (lf 32439284441139) (lf 6376087631) (lf 9298276018015710412876) (lf 1099009158747635726)) (node (lf 16711622809) (lf 132507191861423) (lf 1157560355305472038) (lf 1044943972181033030))) (node (node (lf 12080873624) (lf 6040420427) (lf 140204578824383) (lf 97866601611286)) (node (lf 8560081976655523119240) (lf 65426915254343) (lf 7600959357463881646096) (lf 134156257230956)) (node (lf 12685058227) (lf 1810641) (lf 1343521) (lf 1125982378402594838)) (node (lf 8389107757) (lf 68727597867093) (lf 1157555960211685458) (lf 1126035154961088586))) (node (node (lf 1532061) (lf 44535523139599) (lf 3547567) (lf 16375906420)) (node (lf 1062952877965025444) (lf 9076770979996205891734) (lf 9150503889449974857772) (lf 130852890460174)) (node (lf 65425170161703) (lf 66528037642313) (lf 11006124046) (lf 1107994370991112262)) (node (lf 12819292319) (lf 567519531733008438) (lf 10067443734) (lf 12819292319))) (node (node (lf 1319069) (lf 7583965261) (lf 3473729) (lf 127555295051826)) (node (lf 130854635823270) (lf 52232909905995) (lf 9371846809433940754486) (lf 1126008766681628686)) (node (lf 9076626847213796245654) (lf 62129722466349) (lf 108862657576993) (lf 1071947978161864742)) (node (lf 2105529) (lf 113643749955257345633878072) (lf 135249057988622) (lf 2105529)))) (node (node (node (lf 25840603766799) (lf 7047028807) (lf 139105067245805) (lf 11945787406)) (node (lf 1333096279248805926) (lf 64327403610195) (lf 3416479) (lf 127557442535506)) (node (lf 3892756531) (lf 14967070927) (lf 9372026969911710318676) (lf 1071946881334886422)) (node (lf 8254873651) (lf 131957436039342) (lf 1157560356110778418) (lf 9002956972751445442630))) (node (node (lf 1237015) (lf 6241755211) (lf 1056895) (lf 129752439291926)) (node (lf 3892690988) (lf 65426781003799) (lf 9372026939125384740892) (lf 135256305746036)) (node (lf 16443154611) (lf 1777825) (lf 11141390374) (lf 1044926384021766182)) (node (lf 12685107357) (lf 68177774944308) (lf 1157559260223012968) (lf 12685107357))) (node (node (lf 1794235) (lf 61029271330891) (lf 3440925) (lf 108862791794726)) (node (lf 4228243495) (lf 8120901657) (lf 7600878309163263246382) (lf 1098969576328445966)) (node (lf 101717107859607) (lf 65978214719560) (lf 141299189956622) (lf 135250937036874)) (node (lf 96718788214909369626001440) (lf 140204310192311) (lf 13288669254) (lf 96718788214909369626001440))) (node (node (lf 11611218085) (lf 16174948559) (lf 3359067) (lf 135251876560946)) (node (lf 7583703057) (lf 14832853203) (lf 9372062982216054931510) (lf 134148203823118)) (node (lf 8120639543) (lf 61579966644268) (lf 127554355732584) (lf 8560235097389424853030)) (node (lf 630857) (lf 9445854496202495295672) (lf 91270472073254) (lf 630857)))) (node (node (node (lf 25290780835855) (lf 119310502125705) (lf 9445872513899808129212) (lf 15570108430)) (node (lf 92919941079177) (lf 134705007206611) (lf 3441023) (lf 135254024044626)) (node (lf 12483723443) (lf 17114587343) (lf 9372081028500401651824) (lf 801723202010497046)) (node (lf 16845873339) (lf 62129722695761) (lf 141302814277706) (lf 9003083073541012045894))) (node (node (lf 117658348617879) (lf 14765654221) (lf 2105599) (lf 11141414950)) (node (lf 1417261) (lf 135804250415303) (lf 7600959365160463040542) (lf 801723200399654926)) (node (lf 9002857885867424759972) (lf 1941737) (lf 2105418) (lf 891810593760657458)) (node (lf 4228341815) (lf 136905641074869) (lf 1157559260491448428) (lf 4228341815))) (node (node (lf 1810589) (lf 100949364644900102929432590) (lf 3457327) (lf 129753513033766)) (node (lf 61026049777679) (lf 14564368585) (lf 8855355985369596788782) (lf 97861501337614)) (node (lf 100617327796375) (lf 16175145161) (lf 141303753916430) (lf 1108015261712040044)) (node (lf 1564833) (lf 139654554370230) (lf 15838806124) (lf 1564833))) (node (node (lf 1368103) (lf 14027399313) (lf 3490145) (lf 129755660517446)) (node (lf 16174686383) (lf 1810525) (lf 9298077857433082495048) (lf 1098993765584617486)) (node (lf 8120639513) (lf 1957999) (lf 891803990382395425) (lf 891810587720859698)) (node (lf 1630279) (lf 68177976049722) (lf 1107976776926019622) (lf 1630279)))) (node (node (node (lf 114361021759633) (lf 8560262142083443769480) (lf 69826975227967) (lf 16509747214)) (node (lf 101716168335497) (lf 1098999269854716114) (lf 6715398548333900709904) (lf 134155988795496)) (node (lf 64325524299827) (lf 1827033) (lf 108862456791110) (lf 1044917583901966358)) (node (lf 1126004373065261234) (lf 132507192107241) (lf 141304022384714) (lf 1126027458379579466))) (node (node (lf 10268893321) (lf 129757137731789) (lf 3416479) (lf 14094205010)) (node (lf 130304812884133) (lf 135804116164759) (lf 9298077839840896450600) (lf 97867541135374)) (node (lf 65425170161715) (lf 1941669) (lf 17248878696) (lf 1098976176620077106)) (node (lf 8523341879) (lf 2023543) (lf 1157562559160598638) (lf 8523341879))) (node (node (lf 270367) (lf 130855844044998) (lf 3506491) (lf 137450094542886)) (node (lf 104465417232550) (lf 14564270233) (lf 8855355988668131672116) (lf 1062958370958917646)) (node (lf 135802505322663) (lf 1117024664621220008) (lf 1157560354231730198) (lf 7748524314949199642662)) (node (lf 1548449) (lf 66528440393785) (lf 82472499068942) (lf 1548449))) (node (node (lf 3624206375) (lf 6040485971) (lf 3457393) (lf 137452242026566)) (node (lf 11879653521) (lf 14832853205) (lf 8855401037858544992332) (lf 1099005860212703246)) (node (lf 16711622839) (lf 69826438094895) (lf 1062940778772611105) (lf 1107983372787466290)) (node (lf 5772001351) (lf 139654890217690) (lf 1071965572093034566) (lf 5772001351))))))
set_option maxRecDepth 524288 in
private def p13435 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x160415082ab05460aa43b083410412081c3ba824104160f6c1aa834f0452089413380ed05ca0e6a06cc65501b218da121c29304f9073e1cc80b906dd036606c8658825b062423440d986c603642468487091e089412686c9025a1f5c0d2c3db031704e41e4412d8d921b3c086c12d08f903661b1827d05020b9c172848d046208940c5810f021a02cc05a813f0276069405c80d9049a091c2bc85770486113c147831a81b3152c2a480d908ae073a121c3410ec5062e11281890316063412144938812100a121c28105ca0b9c17184a5049a090c2a585490925129614082e505ce0b8c2bc85770d96091c249c405080e11a4204841b02760dac1e1839907c21182247c281044607fc327448d868208c41128241040a082c24683db0cb512361e1834f08360e4c1c5448788fe1d6a1b1c2ab0c9e0a841a08209040e09041058229044a09ec32d83db075a0d8c1a7448584121206120822488ff04ac23ec19d022d11ee1d5810c88f306743eb813908d111d620d83c288d704bc08b417182e20e4417182410451110e12681fe87370e6c221846a88d30f2c234828088e70b8c131443183021f3a1f3c43307cd1086217842087cb10cc1f2440d886210321cdc435073511b623c846c88a311e422844578902115a22ec48f08b911be249846e863711ec18d446b88ea0c6a233c4730635073e23381ce80b3017c02c40fb80d603ea030c06b00c106b60d684d4803f01ac00f405d80ca01721d1c43d07450e8621e83a0883310e420c43ef88760fba215c43708550fb621d83ec87d710ec1f543e988760fa2214c4370851105e21c8416882b10e420a4203871e080c1c9820b069d11a620d82e3080d11961c98241071d11860e7831b0faa11a222cc393071d0246048873908b2050c040445981a21b0a229c3cb0502106c17181708123024439e84530ac6159405880b5017202ec0408147027a11560e7819108b61182229c0d10d7d0db623081ce812302441b6444f839e11ac234436d8286020406886c4812302440a187b706da1106056808086db1edc0c481430162034436380b101921ed4171817108360f1403f834906da098e204840482e3100c204836d01970e4c1c6409182861edc0c5818d02160204065807f0ada15bc0b881cf08ca121c229809084bf0aac0ff40e784c60c8412f40e381c60754073439d887210dc26984db09b2133c1f9839d0b1110fe1ed83c887ef034422a40ef81de15621fac40b07ed0e762c881410ac10b3e167855b087e05142ba41a9887a10ec21c81a881df07640f381630aaa15342ab854f083a03ba17ec139021d0b3e21f81430292157211dc141021d08de20e83848353144c261834d09f105de21c84370802013c1ff4173801e129a07dc0fb003d0486021802a818710d41ce406184ee007a029c2bd006d00f6194803d01860cc4223823a807b10dc21e803d095e014c21c8517008e012427983f50a21014e21b843d007a12bc21c8517087614541d383a908f900f621c8437087a145c0d482fd087614540b9850f00a612ac167803c80a710e421b843d0a2e06a417e80610876145401184e500a6113c2208459024105ce21b843b087a145421c8517074e0cc419482370186151201ec06102ee00f2090c3a902e6048223ec50f004a139222ac0d50b0511362c98597049616b2223c44706620ca411b444b82720f2a063c43b086e112a061c06d06820cf406180c70ae1112e16183d0889300fc01c40c7887a10e421b80c70a2e0d9c26640c7887a10dc063443f8b1e157c2c340c786c60da4265406d83d601b421b84470872142c21e850503c2031c21f406d888e07ac0f080c500da10dc21e8505088e10e428584c906ca0d042db406d886e10ec284843d0a0a11241a484c1088e10e428583a909c601b421fc43f0991112619d844881df050c077444983c2111c0f58437087a141421c850b0b560d9406284c8888f0cfc21c843d088e0dd2221c44308fd111e0f581e10181030e0f581e1018510fe1b28540847f111c22a40ef886e08fc2748437087a13b421c84f106c603bc2a0423f81de0cc4194823e81df10dc21d84ef087213c40778337067a0f4c28c85b10b5e0f7c1d383a907ba13ac26e8025004612b425482fd035200f601e8449087e11340294269891e1232077c437087a13b421d84ef068e139c1a484b9068a0d842168331065a07ac0f381d9067e088405280010006022425284a900c603bc1348177059e00f4225844108fa12141cd43f587ea100c2e147d7833a046225ac141010112c615e8208802712d400984b081bf0714079808301bd135607880c4874b10f413a83a4896f10f41d2446388c6073a259c3950705003e0078013002212ca007c4b7001e1352248c491039d1f56223847a890b0ddc072447788821212222c44508ee0c6a248c461092612423e9c33f018906660cc815502311f46296852903d91f3e0d980f903d91f3619f8234884f109c1c647cb88460392022c027008a00b216dc0b70161011616d80448f9304ac013404580d201123e3c42307ad116e249845a8f8b10d41ce81cf08fe120423347c3886210d41b647c181a202d23dfc24d04511ef621e843707151eee149827e8f73035c04047b78286043a2afc1410abd1ed611882268f6710ec21b82bb07a11ec615e82888f5f0cc419682010435) (q (ReplayFast.packedGroup 6 0x34402c823108960904102820b03ea0a4c1a0861c891b0cec02c44858cb60a4c0fa827d08f3082c150820688ef0a840ff4367844a0d9c1c1445784120a841e54397849608a4171828905420e5a1afc40707fe06c420c408381060d7a1a7c1b508310b360bf83ea837b08241038241041608941b3834e82d70f6c065c0850112022c09c80ca819f020403f80cf07960f24166842102ea06f20b3c16b03a6059a154c08b00f90a9e144828705420a2c1e482a903e9083610682a703f9016622b805888cf0a84232445788ae03b4305445788ae18ea02cc0590c7d119617a828888af08c4225822705c6090402c8205041607d414582870c7d0a660fa828b050d0a3614c828681db09343df81ff05420246171828880bf0bd4143405980be129c118822704fa0a4c14682e50896092c120809101da016431d40ed88960914127824b07e203b42b3856b0e86119c1ca826908a903b62258241040a082c076864080bf02441b0805f094e09f414983390c8d0d4e150848481db0e5422880ed06a5114e1ed84ae87c70e541a9409d81b60274042409184620f8c1f880910c8a034c2298227044a02c405a82e3017202ec0c48441086a0de41e58143028e04f40c8845b0a4e0db2229c2a1090a114a1f1c0910e6608c41f1445586de0dac05d840c88a70894125822504a61b02228c3950702089c05a836b08360b8c0c4849288830dac1c084038812106c20143e781aa02c21f1c22504a61af21cbc24b03fd0dc6112837d06dd005e06880170f810c661cb808084a3050c1f1409181220dc418c825107c30524040425187ce0c6423280bb01720ddc1f880b5002e094436083e108ae0202128c48d00b3081410c85c8802f006c04082510286051c09e819108be1174228849500b2108400b83c300c610cc23143e78632119405d82ab054202d41f3848f0d810f9e0c482ab05420fc404081390286006c120820902321cda18cc465094e032405d80b907ce0fc41f0845706310f9e06880c90d8212341028357071d0f860ff8241049a0f840648081016a050c0a3813d0aca158c22a43e38882043a1f0c39108360f2c0a186be86330c640ff41bd87ce11dc24b401b8036020411481bd02860524173819100b2114422f43df81a202021cbc147027a11821b8c39706e21ca41eec27d03e207f2111c22305010dc60488371091a08121e3c2e305010ec622e8462872f024415587290542081c1b8c2190bdd02461bb836101b20ddc1b083f1012211e415082ab0c760d841048241068608a4171847d033a0ee420242a9869a01fa0e7c189027204620c5c0d1016104ee1f88341037e0f6c0e7813b031506fe3cb81a3841e07f209dc0bb07920f0c09c842f037e10840448087092a1264064808b08ba02d41a8819106ca04ec083844f075e16e20c5c0b106de068c064834703160222133c2ab055e1c6c118822704f607d410585ff012e091e01f800a837312941188227044a0b9c1728241040a082c1a081a3095e0f6c35641a3839e1f0c05880b306de0dc406481b9072e068c042808b06aa0f6c1f083e30b721182116c13f00be0aa425c80c90162091c13383db068208c433d822d0c39099e1e484c10272022c04342478972032405a80b1077e12bc21983db07c20f8c1a08189017602e426182790462089c11282e705ca090426482670cda150c30e818d048d0aa625282ab068208c4113822504f6090415480b70cf60f6c1d884ab0b9d0a4604b8074851f0f6c1d8422d849a089209fc13f0d3906560ca8116827f017c09f8171068204fc13e844b05261e5412686fe8337065c0cd4171855619d209fc171094a0d041e380b9017608b409f813b0d3e09f4140828f05220b9c11882250a7a14e430b8247848e11821e3c4a508a5066e0cd81ec84670b84015422d817602e41a084c3091a08141d2838b0a7a14e434f841b021e185c0c683c707ba0f7c116824704a211841728233044d08b61128229046608b4173846082e314fc29d81710ccd1326104820505a60e9416284250715130e06d8093010912ae04b8211823601d20b8c7d708fa052c0aa812500e207b406d808480bf191432084a702e212ac25c80c9016a04b409c81b7010e022c26083e307c2021c04580bb01720a0421982e705ca017c1a9820f0422159c230405f8866017a260c3c306a2106c1c98367090312041c544b98112021409c83cb08360e441c684a984de12a2255c4a708a50c6612083cb08360e420b8c641094e05c425580c9063202d2257c3c90272021c045835506a2082c1b384ad8902081218cc0bb01720fc4256831902721f5c31c431987960f2421781bb07c6064422d845d06da125418c8420895b062405d80b9031a0a0417382e505020b8c23481390276021c04584070192106c1c483c3040a10cc1f0820b06a6017e1cb846100be018c00b85468957022404281390796106c1c8838d04b212a608084b682e302cc0588189019205c2253c2ab094a18ea232c0b1019208c4112846506dd1296150848f84121236120844b846208920b8c1710112106c22540cb878a0d4420d80ca88a702cc05881890192114c22cc1390111115e09c87d687370b8c20243998416090410242a981620dbc06484588547055c044426782ae0462076c08b0192021206cc65501b21cc4076827d05260d043ba40ed8afe) (ReplayFast.packedGroup 6 0x16cc20e85b0827f127c2518015093504360c7810e819b05fc1f640bb81ea007a05cc0a1010d02c607180e501e6021a047c39506dd01ee02c833b0162005c03d813d07e208c405c844b049e08c41138077019a0df41bf836b05f20bac238846f047e122c22a868f07b60f141a8816d011d02c600b807b027a08c405880b988a21bca058c0d30ca502b6064845880f701ec0568017027a02e405880bb06ce092c11884510db902ee05c8017019208c4112824b06fe116400b813d00b20f2c1e2817107b6043205cc01707e202c405c80bb027e02d41b38189048208241508223044e11441718441086a0de41e583c3027206dc0b787d7032216341d8413f802e04f402c80c902d60212056c07b027e005c02c8341016202b41b3824b046211440b882430f2904fe03d801706ee0efc05880ad016a0d9c0c4824104120a84140846905c604e420380890626073421540ad819202b409f40b1802e02c4118837080f701ec00b813d03fe034c05883670496184400b80d301620d9c12080b5031204f410482a1041a0f1c203420d8542106c1c083cb072a12620ffc01700b207fc225824b090d05ae045816a8367092c112407b802e01640d9820d01a61214058807b023602dc124c08b00e9083600b844b0496193a0d9c017041a022c0d9801700b20d04225824104120814150820b04fa0f8c1498772841b005c02c81ff01a61214058811b016e01d20ffc05902770d0409d41c582f20592086c6d5021a1b8a0dcc1c502c906ce069807a82d7185c307839506a204341ed861c828f10341348462827b094c06a809186ce02c200bc0590676005a02ac2fd010d005e048844b0462089c1208055027a005a09fc2fd011104f617182990416083c1028678825b0a841458284819704ac08b40918d3a015602c833b0122005c02a80b5031208c411382e3080e101420d840906d60a2414382a105160f0c1a381f480ab015404880b1016a02e405d81890462112c11382e3080a10241b58265010204e408c8147028604f42c687c480ab024400b80590462112c05a822705c609041188189080a10241b58393071e0154126861680ab06241a083610cea195406e82f5080e10141448287084a0af4181805d083201540284091802e024406580d1019208c4225822704820b8c1c7839306d61024202819d054e050c30740cb80b20324065860d0b8a036604b80848197032402c83410196112c126867b02d6193a065c3610462112c113824105c61ef41c8838f0412081421282b3074a09d40f480ca8123024406886168123005c06483610caa12e415082310122089a065c28d0669030e0d980f103d9005e06180170d25030e24680d901960aa402c801701b2032c05a8189016202ec05c80b706c201d40968341023608c4225822705c60c1c2028409036a10641b582f7086a099406183630b521e3c1068318818710d42d080c30f16120c1068444825b01641a080bb017202dc1b08075037a106c118844b044e090417183070412081420282a1041610240da841907860f2c0fa836b05ee10cc0b78139028e050c08c82cb04ca162c23040d980b20cec00b80cb00b204b404580b1027e025c06c844b0bfa09342f240d98682181406c8606827f1dbc2258241027e1d7c107835507b60d043b8413f868208243b882a105c904b600b80cb00b202c405a80b703120d8403a8341023604b42618085010e037409c8179027e06f420d81b9078a0f6c37b878f037f093422541bd880e1004180834e8373106c1c48456827f168c2d2823103da089c0da839a825b1dbc3b883db04620ebc239822681b3114c1ed82a10379006e06e8426802f032c02c801b0676036405881ff016a19e405d80b907e212941188227044a0b8c173825707c2005a06cc05906760d8406c813f037202d433c805904ce0d040968139010e022c10781bf019f0f6c1aa401b80b20cec00d80cf019607fe15583f100fa02c405a849703fe020405c80bb04a206241248139028e04f40c8845b08ba125421083c308660d341b681190b1901ee0a1807a8037033c06580590656006c05880b5016e0624118822705c60aa403a811b080a102433d82930765006e06580cf07e202c405a80b90176006c05d8231044a089c12082e305ce0824150825783120fc42038405083610241e5836b028e050c132819104ae11b422f44858286042a00dc0b500360204120814904120a8400b436387b60eba195c34100b10b961ed84c0819f1234067422d80d20cac033832f053e00a2101c125032904ee1188484819f0d8411680d88197016419d8203019e1a4c02c80c90d1e032c32980d10c29032e065834107b61a52067c0cf06c20d8c09d80d901a21b840fe820f0df904ee02c8361027e08c411382e705ca04ea1b1c0cf00b20aac0b8826706c603443704493807e001a067c361045a036406884930c2207f40ff8249041e0fc424c8243019d124e0688492893304e40a187d70db1125e15581fc89270aac308449181a21bd2101c48d0405123e13782048407123c101869288eb12442104203819201641a0849301a21bcc37b844b07b609041018391054211d2249c05906820d84118844b04820814104838f0722082c1508393083607d41e184b906d60e9c3b8448f86c2124c24781b980b20d840dc813e89270d84116848f81b2))) (q (ReplayFast.packedGroup 6 0x6b21c4c157010d044e0938112858b048c08a423d847a0b141698204870700fc01b437f838e058a1bec13908910dee1ef860a83cf078c0f34379881e0ffa1b8c24f0432028c1b8437382860f7a1b8c085017702ec004436f82f6058a1a6c29306990006128800086db0b0c1ea414f829e0c520d4c1a901ee0c4c162436984a608a2160c2c104b608221b3c42306160ffc12d82590822004a1b2c3b908010d76118835086ab09e403d435384a60e0a1a8c35304f90ade15b8217040d0d3e08d810a869b0abc13e413f82821ee2081c3a3027e040c0808008869705fc1f74349831e02d21a3c695068218fa19ac24108ed07b6211840681ff0a4c0f6401f81fe007a198c00500c2002a196c341067a190a07ec0fd096d0926124807e80ab025c02a432b81a212d2194c2e304c7098c1d94323855a0f7207bc42301ee099218fc2ad03f9060e0c183ee863b028c04343198382070c044431788460ffa18ac09f010d0c2e1c5837307fd0c1e20a83748603092c37542fb80d2019c01342158566085410342f982ae045217bc15902290bae109820485c30a5417042e5855609f2170c2b305090ad615a829505090b7e17f801285bb086410342d185760a12167c2850542068a147c2ad0345091609c82a10f8d0596174827e81d707040b2406380c603aa0f3c09703cd02a60bd8244814f02a40f180a681870c34061418785b20a3a039c18700e5038616a80e0803f09c400f42cb856207f20d0c6dd0dfa092c37440eb834203ac22742c98586081a163c39f07190aa620e83ca854f019403380508533064c08b4273844209d4139837483c30a040f0428f83060edc1f74281840e09b4104426b85260a3a133c11702f20462132c4230715014e032806900a507ae107851e801b027c0f5800c817709c405d4251830205e404341658022064c0b2424f8432081207dc005001609dc07d424583c6076c0bc87d300e908fe12a81fe847b0b2418f82c684730b5c1688206817f0c741938260817b02fc05e8010846b072418983cf0855088e1d2848f096d083616a83e882bb057404441ed855a09f20f3c1e703d705f404341e7800a018412841e18442081a0ecc301082d06de18b81c9085106a61c580f7872203dc25b41a785ba0fba01cc2c30071067e1358260833708f4193823882ef0f4c1eb82d507dd05d6174822882e305fc19e83ee8067071c019831500b905b6100825c82d701ac03480970009051e03380690f9104fe13a83a081df108c1e840e9871a0e44254808481c30f3416640c785aa0fb2061c2d105060b12057c31303920f3c21440a185a60b7c01c408f85860822039c2e107dd01be0508151010d000600080c280db00040cd403d800210c2009c001066900460f68001800214da001c0c9016900060018437087a12040004003846201ca000c00106620c8c1304001865a0cc4036803d06ba14b410d8221012e07ac0ec80e1000201c419181e703c201bc0bb8003096201740b48115059e03bc0cf813f07ee004c008839c800701b401e832d06ba0cc429682210652000c0388341053e00aa037c06d007a0cb41ae83310a5a088404b821b0412031c0f381d9087610dc1e981610f66088c0b8406d8a6e01b419d852c80db01b41a0852c80db00f42238331065208343e6807100de16b42d585af046203a4036816b011e02ba037c03d041a01c419883290f9a01bc223814702da16d4118816b02ea0d1c1334175887610e42838365098d05b62238541028e00f4106807106620ca43e68395046205ae21e843b0872140c28083a909bd051e1988329041a1f3401e84470b6e16ec2918395012e093a057c14702d500f6106803d00e7111c2a0403d86760d04039803d0b2e0e5405785970b3610f421d843906620cb4194851303520f6c10d859d0f66165414f82930a1902be19883290f9a0d042cd833b0b2e0e540b68439086e0da4205859f0802062405780c901a609920b6c43d087608d428084bb074e0d340fa403d86620ca43e6833b068201cc21e843b087210dc01e85af046201b4074808f0b6210742d983ff028e140c2808299078206dc27f414786f608fa074c33b089a0892047c43708760f44150833b06821ecc2d2816d04f900f61188395007a0cc419487cd06760d0421e843b086e10b411a8501097605d41a684f50502146c15384fd05960bec04785c107ca0f4424487af09f60c2c1228444811f05d420e841f011e069c0748146854f0a2c0fa4281887a10ec28083a703e901ce223843b087210dc19883290b3216d414085ad00e616f41e8857306821f342dd8231046a102c2df83ff080206dc0c4829906ca02ca14cc43d087614041d384fc846b10f421d84390a0612fc1a4850680e70a042d684470b6a166421e843b08720cc41948235046215cc1a085bb07b6141c25e850106ca0d2c26381f500e60eac270426784ce1312140c33b0ae509a612681fa84cf10f421c84f506ca13da111c439086e088a132c0850af5095e0a283c884a3025c005424f83d60764070843d0b0a16ec11880d309ad08fe21c84370802062405a4223833a1002106c1eb03ce07840ec87d083ff083c0fd41b7865a0ca4141829e82e30a8409c8171036e06442bd41b7836e06442c441b782de15f40c8c0d3010105c62cc85bf0b4e05be174828082db169414985ae82d7) (q (ReplayFast.packedGroup 6 0x82414082070482096c10b817502e2004c32580ef08220bc432483ff0836070a0b0c0a3067a0cfc06f833705a60c540b08649010e022c19e833f0c8e182c31e80e90c76033c10581ef095905860bb8089019203cc05a81cd031e1f2c32540f58272050c0a086490072188a051c2d3008e195c32180df00e7036404b80c9010e04e4085811b05b60a42030c0d9012e0012024c32d0236012419f863b0b92188c01f81e5004f00ac013823904ad012608d86430cae18bc2eb8097035a0a42023c32d0d4e0d142eb80470cee083c030869100921aa40d180cf0562022c10f862e8093011c33b81a300c21a4402383450bae01dc150821d065a0d0c14482e3050a0a5403983d507a2012420d80cb03120ff41fc86aa80e701cc1f7818504350126051817902fa012401340a382c20fbc0514061808e19dc107832d0bae1a9c14981fd063e0a84155862f0d520e0c342834502ca07a435586a50466108c02581bc808f03d435485d700ee098c10580610d22076415082af0c5e0cb435386a9068a0d0c01f804708920e0c06781c70116058e0b181e30661018607a86a9065a07dc35380610052052413fc2a1087d098e07a86a903ee0cb43538207054207643488061029210fa0ecc32d04861a9a07ac0f5065a1a9c116869104fe0b8c34281650d56098c30c866901a202d41ef8189020e019a07ac32d0d4e0a2c14982d10d2100e601c807306d9031e143833d0672045c0ec80c680c318bc0f28676800b002c00280f500c1073e3e081cf07bd06de05781b6820300441cd80db010a040416a41b7836e0822093c1270531097e126825e856b063c3e0421f856a087a023c03f0256045c023802685a705fc34d833f0c8105fe19d83370c85031e1428115077a05fc1e680c683eb08c40fa418182f6060408a40998132021211ec29b0685070e1ed83c48307108c3e3818307a506a6043808901160324259839907c5019e194827e801f081410482d3038608f400780670351070e1908313061a0c2c0d4416d81ae0d4a098c31102d904860988120825b083c036812d03f9060e1da8182812705ec049406b838601aa0e2c1c1038907660d881d8814f02ac053817b01110bde180870285df09bc1c842df8e3a1c9412686b882a3057c0a8801085af03541a442a7872a0daa12ec0d504b90a7e17487be8507065c2004277885e11d20ecc3fb03b109d60ab81aa81c303bc19e80e10f8d094606b84b2835704540d5811881c30cdc070839d02e106ae0d5831901e609420cac12703290946128801084cb1024211831708020b8c0c4847b04fd098e23e819d0236098a01ac03f0069030612d80c084af0c1414f42338f8e03bc119834a83c304bc0d7c11703121f0206fc1af01be174c14985c9067617542e285d101d2173c1a88231067e175a022c2650089037e2e4833b0baa06bc13a85cf01be079417085db008a171c0f083db0b9a0a8412b42758b920cfc2eb833b0baa068c150828905c61ed42e841af8bb20d042e44045812a04ac0e48117022a01140e081af067e024c03a84d50109037e15d820701be0782132c12b05ed072609582f881d3083c13440dd81ba03a40e4808884bb0954259409382d2024c008414d84a612ca04ac14b012904260a682f702b20e8408c8109011108b615d802880830824140830f05fe08e40094037840e0e0c01b80410441087e01f821b8016001413b821a843b0a240f5c04d070507a612581fa83cb0af401441df85de0a320ebc1d70e4a0af43c441d785760afc38c41cb8536017a014c029051104460888364820304040bd801082d7108c1c6414783a20774072413789aa03c40e880e4821306ac0e1801081d705140a085f681bf0b5c14240c184b2004a05ec0570059028e0e483d0804b0bd43eb802508f9027e1ca83808133026c04f801080db083c0fa400f84da09d41324001801e0002035c00f017901a600781ca80cf003c1b34065801e03aa029c00f00d900f6007803c8027003c0094011801e0042014c00f04120c3c140828505c20b7a00ac2e9044d003e00a85290a3a14c4007816b0a5e05041a782fa802b051c294400f8a4a003c2988067054e0194034803502220bea007c00f002a014c035802902d615a2035c00f002a014c28f4029802a04140f2806503ae01a40148036801f003c033c01500ca019c03481ea801f01940348035027203041538189001e01ac0f281df03d2075c3e8406b80ea046c084400f80ca0054035806900a604140f2803503ae00dc15f81630146001c15083250666097406f800f00ca00540348035020a07940eb8037057e058c0ef8099067204da051c32f00d60ccc03480a3043900a601a82bf02c500560338069045a00a41dd82fa801f0cbc199821f002a003c0d18552818303040ef81e90fa507ae01b82830051028e00280a3043503060f481df018104de09b82fa801f01ac032800e82e7034403e401583d61482007c00f02e6128400a849c82e701ac0328172812b0254043423385b208ca0e5c0f30112072c00843a182b203ca063c3ed018e0e7616c8284870b09541c240f3810e03cc044439b81b60214080838e85ab0e3412d842883070b540c141b5836a10520e2c11103890dbe0e08168858b071c1b7402582220a241438025006601420a6c14d0589057606e815c835b00fc07d40bd817a) (ReplayFast.packedGroup 6 0x600485c9045a182c019800100160b7410c824f003e0ae4120826104e2001c010828705c608a2005c1df0b92002c144828505e6013c14a8013022e099c10980230039002e2e4822d03be0a8415982b9057a004c006822d0426002c091801d00760084143804f023204e40184001801217240198371004e00041a14033804a0022010c043004604541b78116801b18940228710801308b4075808301ca00240f2811d001a189c337864d0292183c3dc866a801b03ac00481e5023a003430480fb0c19003604180eb0012079408e846503960a84006862506e618ca006c33b001a03ec32e400d828a0f7c32d843f0ca9002631c80eb0106028c05f802903ca0acc15c80130426081413880070012003404d803300be0bd4029802100a100ce02e803303a201a205fc0eb0106039405f860b0c4618dc09f864481d7171404182f50f62171c06f81110b9a03ac1ef4083845a079404140bf857a061c22482c502c5020e04181250d6e1aec35c811f0262047405f86b48263020c2ef8125823e020c092811d026203ec30741318da61b440be86c8824b020c06f85e10bc6050408685e8823f182c041c11f0c4e020c092811f023a1894094c2b50c69049608f811106e617b208fc125023e020c08e864d034219ba092c111023e06842fd40fb828200a403f810b0542022c08d803100ea00ec07d411f8656020c08f8111023a197a08fc083022205f432e811d812e079c06c81b9010d044606f85ca81af035c1f04083822218e41b98082822318e431b8101815a192a066c14504fd02fe0c787b681530cec08840898256032c0f28088814f04ac0658089822a070404440a1857a028401b80a906fd011638780450e25020e1958710808b094c06b8236800300a40d582b903ca08b4022811f040a09840cf80bf04de0002022c0290356055415c82b3008a020c102404584c2067c05f826f014d0106020804481830cf411681ab00520acc066814b02aa06dc08081dd0252088c08b81b1077a0a5c0604101845a040204cc01101b60262032c14b02aa130c0328011024a045a088c2bb050a0444070834104790226054816880c7022404281390116018a07cc145083a070a072c0a302f10306060838a806f0a0401b404782e2011a05cc26d026100f60d58215045a00a419c80b90079029e053814701ca03c418340a7810a029c0ee80f9060d020e1a18221064e047404280a701f20774041411d84420c9c0a380e501e2020e20a8272807b00f4100811d070e020a08ec08506b20e3201ec20506ae0e2a000c1550686047408b81b506ea000401e8084823f00a415c82b30426077c009411d8296064c032841506ea03e4078808481730fac16680b8811b050c085810f087e070c03f811f023a06ec184808d04ed007e12782190926007c12340678526019a0d0c14907bd044615d8110831b108c177816a82f30b840bc4187857a0e0a0bcc0290572056a024c049022d03be0bc80ee830b09540fd418184aa09420bfc0d300f905ee0bd81a8815b063c056417d828a0432056c10d015a02d2097c2fd0639009e097802682f704e40854165884601fc03e813901921f1c19a83908123034c1258090822304441424153802a07cc0b2404785860b2401c80ef02a6011a0bcc3d9075905c616182c906b603ba050c4b1057a09641038449014208820b1c383007e11240e381628017045408b81c102d205ec0be800a82b7004c06082ea8223108c07782d9016103d60d080f50f3609343c940f584aa094c3c340cf8286050439240c7856a1c9a058c3d106960f5a055c0ab03a602c2061c0d501a61b32052c3950ce9028e176828c80d706240654063819e11e421f4049823204440de404786b6069a002c03f0009009e14d80c68033006416980270cd2190c02386570082009c16980470cae190c00c80450cd1010604a80d90256032c0358290804f006419f8639008218fc0318049004e18ec15682ab0c4619240ad84490b91009e19f817f065a006431c82d3014a188c051864901ea010431f85c9004e09aa052c33f003218e4020863f00920abc32481090c6e073c30540638542012607a833f0082090c31f404180320cfc31c80f505a6012431b82750c46029432480c300c60a841588289008218ea061c0a50c92006431c80f505a60a141508062814b0064084863880930cfc16980a50c460794024863a814b01dc00c833f0c720b4c0bf802f02e219240bc85c9030a18ec17080290186060401483270426029410241858562068a0c0c2b9051a004a0bcc14901ea0b4c13f828482e30cfc0b8822d0c760b3c1694171867e08b431d80190c7205fc0b88115030e0f5415081a305a505c619f860b02720f7a0b0c24d0c7903d619686a7067e191a013c11b007e009a052c20105720acc0f2801304e200240038181014a008c0ea81690229028e0ad803880c706940d5401d800e002c00e80a48033006405182d3067e18dc19e8337009218ec07a837a809318f4074860a8033028c19f82d302c204e4305833d0c8e149c29580770c7a03a431d81790c7e0a4c1a88171045e08ac32280d5016a094c1b483e70216090c0c6801905ce04740248063054a0c6a0bcc029045a0a8421f864882e3028c19f82d3067a191c0b0860b01be18f4074863b02e20a84121417182720cf419f8647066e)))) (q (q (ReplayFast.packedGroup 6 0x9c000801f06e61cda00fc001001a00943a4400d800200e2001c0010c76001c01d8003001a034405a818905ea07b2006c0ed0e55000e0038003001a18dc068803d0e710036003800c800700a4126801f00060344021834908961d62021c24d0069007e126801f005300ec000827900521ca406880390e92038415f800f004a12d439b403981a20d2401c403d86921d4201dc00100521ca43a383730073073c39b403588961cf2014c0ed0c7900360068337003a093400fc1cf0005003631e824d039e007a003c007001a006e000863a801b003401380118036037a003c0070c7d003e38680010e15001e00681090c9209e4003800d0022003c31e82af02de192a007c0df0c4605740ab814f001e0262008c007001a004406f40078c16009c31d85c90c7e19140068371000e192431182af006a18f4014864a806b1f5c0ce813908d6190421f8646803706ac0aa814b024e0262008c1990356052c01d400f8326044a003c00d000e0a8c0ab8315028e01a401a400d8c72182c008800f01be00e40c7812f0036003201cc64b0023003c013801100a20cdc06f809d009218f432180590c9100c62118043050d006e0748640802318fc0078051004e037c04e801b0846004401c840705c618f401e8226803718f4007825f0c910046211839f058e00c400d801080a31904007816103fd012617a803903d9011e0768662808b0a3c07f878280870c5c181835e801f003c39b800b0be1004606d8010801f003c31d403d8462190a007c00f0b9100ee0ca80988073065c0298151062900c62098282802301bc008402d869a19ea003c157000e0a8a013c6450c7a06cc0f781850c15008615f8288803f07fc397400b8026002c3314013803e004c0058341003200bc336401f801618e2009c00b00021992005c01f0016003c009861301a20d24346818b00fa02d41a080b70116062434480750236019a00fc00b003d004e00586510016003c010833b00c200fc08e8683067e036410b82130676006402a818f0d1a004c3438137095605ea010c0270ca1007e0008680801f18f4005c01f0676002c010800f02a618841b983df0d660d0409c8141007218d2007c00b0042007c016833b0066089c11282e30482003c04780310c3d003e000860902820644007861a806708c400c403186aa0062016c33b06e60f7c3e0834102720504083818900ce1abc01c8630804703441a4864a803f0084305837307be192409c81410c460b0c224400b80020084011800b0d320ad430a400b80020cec347861506e61a5c15b833f0d22002c34983410582056c02380330312007a014c2e906d100860168029004200c2019c2f103d9008615b801906c208c41a8828b0042036404b81e7010e04e40af80330582056c04c8133017900ce09b834f052100861b08371056e0d0c010860b027a1912010c2c102b6015c0104029805a00a4018c01904620d4414986370682196a017c29306b900a601480010032192403d8100805b00b400080230ca6009c10980d901920cfc19d82b700021a3c00c8615029a0154349818f00261a62013c027040900b600080230ca600a608e803f00c1009e06c80970175008e000863e80430cf414e80dd005a048409a8098803f08ec31640138682108c07b80b90161002e1ca816c801308c432b400388961cc2000c00b0676000400180330012002c11686f1011200240018021003d000e001833b0015000e11680230026000c03b800b00021e9c068834901121dfa011c001002607dc01181d708c9008e001800b004604ac0d74023805e004c001800b0002008c054877f01a2033c04040238002000c009800b067e0f7c09c81410efe1df43bc80d10ef60aec1eb841b013d004e001807700160efc04480010006008c01383bf00ee004c01487168027000400180130046009c1df8077018e00a6050800a8027009c00080230025009e1df800300ee002c04480010006009c1b98044804f0dcc06b877c80470684001c001000600ec018800b045a009c0f28022804f002c1168001000607dc01381d70051009e01780268063000c018800b000208b43d1804301aa00f2021c001045a1e9c16b877e8063000c0008031007708b43b5403183ca00c4084803a8063000400581e500520aec013c11d0c05000e00583bf0062000c0f280a7001607941df802380ca06aa001c001004e000c3ae876d000207940be8714800700040218023000601160f28716800700040f287270e3e1c8c0c7800280470efc005802f0045009e00580010682079401387650eba1da438a80cd08c9009e0f2802680630efc0058031008a022400fc001001600a40d582a102720d0400f82a907921e6c1ed87a0808b079401880010086009c3b387150eca1d743b480f90ed9010e1a0800a806300041df800b03ca00c401d8767018600f603580b48077002c1018095005206ac0cc833f002208d4049808501e201d40e2804880630004013871503960efc00087670eca059c3ae8769028a0f6c23280e3018608342684027877e002c011c11d01bd00860008109005206ac37882a1027202bc01e80c10dd210fc377401f8f3e10fc3d2401d839e1caa001c00300c5004e0f280e50bd5003605687508017000431e400781e602ac0434001801200041168041011100062e4800100520acc15c81df02b5) (q (ReplayFast.packedGroup 5 0xcec00e8035001e005e019812d0ccd003e01a833b003a00cc01e812d067e0cec1bb8341001e006400b86a0807b04b41cb869c806b198c19d803506761a0c1bb8341067e0fc400785350d120234345403988ce068a01ac68700321a0c0c08612803f08c4096401d88fe007c00e8664803f11fc00f801d006900de00585f8806b002c2e6401f88fe0cfc01a801d0676198401b824d0db6007c36c403783fe112c3c04035803a0d0419d80298eee1b5c3bc81a3008a0f7c150871706fa17e2011c12b0196062408a8139016602dc124401d8052007401181050026176c1b985c4805300740118105002600a42e3814107be1712014c33b011e0b24161826d006e013402d804b03da0982011c01d020a002c2e8401f841e008c0d1401d867e0d0400f833b003a00a43c8878d00f61e12014c67d02860dcc3db81890cea1b8c14983db0f76070c1d682e30805008e0fa827b0f69007e19d801d003e0ddc1f88029006a0dcc01140358df21e640df87a880530c8c014803503fe083c0d182df054200f4134870500721c2201ec6f10c060df41ef40358e021eb40df879c8053125c0f882e4803f0cec00e801f005207fc10781a305ee00d41508081027205040a185e708920b7a01dc6750cee00f433c401d803a00ea01ec23101a6114201dc6730c220f7c3e08189020e019c33d403581a600d4376870700730a4c0fa402980521ba200fc17307be03443e0818b011604e40a08189016e01d40de841b070a007c0d180e905421c842248600803f03d43cd844b0f55007619d801d001f108c0b2808b003e020409c818302ee01d40f1800e803f022c064807902d6063408580fd0421007600f801d0072020405a8189020e019c34f86ad047e187201cc07907be064430d401d82fe007201ac0d3092100a637d80910df9008e37986f70aa2023200fc6930d1e1a440c08614803b05cc30d400f83b60312006c0070d79000e305801d000618ec0e7800b0b91000e001800d0e96093422581ff0eaa0cdc3a9400d800e18dc006863d003e0cf4007401f801a18f400f824d004e008c3df842305c60de40f6819d0069008e006863d003e009c3df82e303da06242218245021d007e011829f03c21d02006c0030c7e003400ec0070c6d003e126844b001d0036006824d044a07bc134400f84be1d5a006c00d001e1d34149801d05ca1d3a00ec74d0526009c13e8265054203ba007c0070c6e008c0018007001e00743a0873905d21eec39f400f801e1cb200ec01d049a05d40e78734801f073c39d400d839e1ce2001c00104f2001c00180270e8a1ca40068749003e1d1c012873705ea008409f800e803f) (ReplayFast.packedGroup 4 0x3436a402f8cee029433c402b833613ec1188676804b003c3284023820a002c2f78105001604ec01185f4802f005c00a8023867e18da010c65101da183200ec09707110036010801d0c2e0054306800d000e068c1508289009e032a006c0150c1a003430e80070046000437386dd035604e40ac86e5087e0a840128289067e0b8c1fa86de80530d0400340258312045c08c811b02720d8c1f981c28047000430880390042001c19d861680430054306400d802a0d04006401d8676001a00bc33f000d0056001800f8046003c00a80010cc2003c19d8015002e198a007c00f002a000400e867f056a184200ec00f004200740a0810d07be1882010c33b004a0054000803f0042087c045807100fe00ac0a1828b00321a2c350823100d9008601082bf03d5009601485e3002a0cfc00080250cc100a62e2800f056a1772012c025049a17e2012c5f90896175a00ec1290c1100561a0800f067600740198019002a0d1c347869908160a9c112869304820dac1c9838f019218541a481cf0cc9005600a86b10d460a4c0fa820f005e19fa00ec33b001e1a043468613039e0ad401b8028801f0074012800f003a0004330801d001e0cfc19d8341006a00f4019800107e214cc01d867b044e0ddc171808d006219f201ec0010ce900d60008670801f))) (q (ReplayFast.packedGroup 3 0x400781530ca5004631d80110002003c32781090cfa19cc0e48029005a18a2008c661001e193c00385ce801b004c01185f28003000c00780010ca21834076803080030004010800d0c1e003401080468003008400680010cc10036008801b004e0cec00080150042003400b8679005e03541a98670802b005400c800101ea112c3414015802a0064010866b04ba183a00ac019003e005432881090d16083c165862b0ba2007431e4021804200cc003c073000d006e00085cf000219e4338801b0676039c3088253002e00bc081802a8067037c010c021006200cc010c015004100ce007801a80630004327400d8002) (q (ReplayFast.packedGroup 2 0x189c00582ad048619b2002c00d000a037a006c0d901bd001604b80048017004400580de800f001c06f400181be000400386648013000c01280170006003c00486570006004c00c82250036003c1a0865b0526090c0fa800d0029006e007847f0cbd0066000800f0ca5004e0018013004900560fc80108027) (ReplayFast.packedGroup 0 0x480030082001c00080050682)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13435 : (runProg 5 (evenMask 217) (s13435,get4 s13435 0) p13435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h70 h74 h77 h85 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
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
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u6 := (R u34 (R u2 (R u1 Z42 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have good : Claims4 f s13435 := ⟨⟨⟨⟨⟨Z186,Z1796,(R (R Z3153 u117 117) u121 121),(R (R Z6859 u4 4) u101 101)⟩,⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3830,(R (R (R Z7009 u6 6) u70 70) u101 101)⟩,⟨(R u96 Z1245 96),(R u112 Z2377 112),Z5811,(R Z7161 u71 71)⟩,⟨(R u96 Z1450 96),(R (R (R Z2809 u51 51) u53 53) u183 183),Z6431,Z7718⟩⟩,⟨⟨(R u74 Z498 74),(R Z1870 u98 98),Z3235,(R (R (R Z6900 u6 6) u70 70) u71 71)⟩,⟨Z1024,Z2189,Z4816,(R (R Z7025 u6 6) u70 70)⟩,⟨(R (R Z1333 u10 10) u18 18),(R u112 Z2474 112),(R Z6006 u4 4),(R Z7373 u101 101)⟩,⟨(R u32 Z1521 32),Z2887,Z6629,(R Z7812 u101 101)⟩⟩,⟨⟨(R u74 Z595 74),Z1977,Z3333,(R (R (R Z6953 u6 6) u18 18) u70 70)⟩,⟨(R (R Z1142 u70 70) u85 85),Z2232,Z5389,(R (R Z7086 u18 18) u71 71)⟩,⟨Z1374,(R u114 (R u113 Z2557 113) 114),(R (R Z6084 u6 6) u70 70),(R Z7521 u18 18)⟩,⟨(R u96 Z1599 96),Z3005,Z6704,(R u96 Z1599 96)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z2027 u71 71) u101 101),Z3614,(R (R Z6983 u6 6) u70 70)⟩,⟨(R Z1196 u85 85),(R u112 Z2287 112),Z5622,(R Z7141 u71 71)⟩,⟨Z1407,Z2734,Z6292,Z7600⟩,⟨(R u96 Z1651 96),Z3060,(R (R Z6735 u4 4) u71 71),(R u96 Z1651 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R Z1817 u67 67) u97 97) u115 115),Z3158,(R (R (R Z6885 u6 6) u70 70) u71 71)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z2135 u73 73) u97 97) u121 121),Z3863,(R (R (R Z7013 u6 6) u70 70) u101 101)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R u48 Z2407 48),Z5815,(R Z7170 u71 71)⟩,⟨Z1466,Z2833,Z6448,(R Z7774 u101 101)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z3260,(R (R Z6923 u6 6) u70 70)⟩,⟨Z1039,Z2201,Z5001,(R (R Z7029 u6 6) u70 70)⟩,⟨Z1340,(R u112 Z2479 112),(R (R (R Z6046 u6 6) u18 18) u70 70),(R Z7492 u18 18)⟩,⟨(R u32 Z1535 32),Z2959,Z6641,Z7825⟩⟩,⟨⟨(R u77 (R u69 Z653 69) 77),Z1988,Z3433,(R (R (R Z6957 u6 6) u18 18) u70 70)⟩,⟨Z1148,Z2241,Z5480,(R Z7096 u71 71)⟩,⟨Z1380,Z2646,(R Z6117 u71 71),(R Z7538 u18 18)⟩,⟨(R u96 Z1605 96),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R (R Z6717 u4 4) u6 6) u18 18) u70 70),(R u96 Z1605 96)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R u48 Z2050 48),Z3619,(R (R Z6987 u6 6) u70 70)⟩,⟨(R u32 Z1212 32),Z2312,Z5679,(R (R Z7146 u71 71) u101 101)⟩,⟨Z1411,Z2754,(R Z6366 u18 18),(R Z7609 u101 101)⟩,⟨(R u96 Z1655 96),Z3099,(R (R Z6747 u4 4) u71 71),(R u96 Z1655 96)⟩⟩⟩,⟨⟨⟨Z309,(R u34 Z1830 34),Z3192,(R (R (R Z6892 u6 6) u70 70) u71 71)⟩,⟨(R (R Z1015 u4 4) u18 18),Z2142,Z3880,(R (R Z7017 u6 6) u70 70)⟩,⟨Z1281,(R u112 Z2432 112),Z5865,(R Z7318 u18 18)⟩,⟨(R Z1489 u13 13),(R (R Z2839 u115 115) u117 117),Z6532,Z7780⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R u34 Z1930 34),(R u48 (R u32 Z3280 32) 48),(R (R Z6929 u6 6) u70 70)⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z2209,Z5223,(R (R Z7035 u6 6) u70 70)⟩,⟨(R u74 Z1349 74),(R u112 Z2484 112),(R (R Z6058 u6 6) u70 70),(R Z7496 u18 18)⟩,⟨(R u96 Z1549 96),(R (R (R Z2970 u50 50) u57 57) u186 186),Z6668,(R u96 Z1549 96)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z1992,Z3465,(R (R (R Z6963 u6 6) u70 70) u101 101)⟩,⟨(R u21 Z1160 21),(R u112 Z2269 112),Z5529,(R Z7105 u71 71)⟩,⟨Z1395,(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6141 u71 71),(R (R Z7545 u18 18) u101 101)⟩,⟨(R u96 Z1643 96),(R (R Z3046 u115 115) u121 121),(R (R (R (R Z6723 u4 4) u6 6) u70 70) u101 101),(R u96 Z1643 96)⟩⟩,⟨⟨(R u114 Z924 114),(R u112 Z2065 112),Z3741,(R (R (R Z7001 u6 6) u70 70) u101 101)⟩,⟨(R u96 Z1229 96),(R u77 Z2331 77),Z5707,(R (R Z7150 u71 71) u101 101)⟩,⟨(R u32 Z1424 32),(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z6384 u18 18),Z7615⟩,⟨(R u34 (R u2 Z1727 2) 34),Z3105,(R (R Z6795 u4 4) u18 18),(R u34 (R u2 Z1727 2) 34)⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z1854,Z3210,(R (R (R Z6896 u6 6) u70 70) u71 71)⟩,⟨Z1019,(R u74 Z2169 74),Z3886,(R (R Z7021 u6 6) u70 70)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R u48 Z2460 48),Z5930,(R Z7362 u101 101)⟩,⟨Z1505,Z2853,(R Z6616 u101 101),(R Z7801 u101 101)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R (R Z1973 u70 70) u98 98) u101 101),(R u112 (R u96 Z3306 96) 112),(R (R (R Z6948 u6 6) u18 18) u70 70)⟩,⟨(R u21 Z1099 21),Z2226,Z5362,(R Z7066 u71 71)⟩,⟨Z1360,(R u114 (R u113 Z2550 113) 114),(R (R Z6077 u6 6) u70 70),(R (R Z7514 u18 18) u101 101)⟩,⟨(R u32 Z1574 32),(R u114 Z2990 114),Z6689,(R u32 Z1574 32)⟩⟩,⟨⟨(R Z747 u13 13),Z2009,Z3566,(R (R Z6967 u6 6) u70 70)⟩,⟨Z1173,(R u112 Z2280 112),Z5564,(R Z7122 u71 71)⟩,⟨Z1401,(R u114 Z2667 114),(R Z6168 u71 71),(R Z7560 u18 18)⟩,⟨(R u96 Z1647 96),Z3052,(R (R (R Z6728 u4 4) u6 6) u70 70),(R u96 Z1647 96)⟩⟩,⟨⟨Z941,Z2083,Z3763,(R (R Z7005 u6 6) u70 70)⟩,⟨(R u96 Z1238 96),(R u48 Z2351 48),Z5784,(R Z7156 u71 71)⟩,⟨(R u96 Z1440 96),Z2795,Z6415,(R Z7706 u101 101)⟩,⟨Z1770,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z6831 u4 4) u101 101),Z1770⟩⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z1812 u97 97) u115 115),(R Z3155 u117 117),(R (R Z6861 u4 4) u101 101)⟩,⟨Z967,Z2110,Z3831,(R (R (R Z7010 u6 6) u70 70) u101 101)⟩,⟨(R u96 Z1247 96),(R u112 Z2386 112),Z5812,(R Z7163 u71 71)⟩,⟨(R u96 Z1452 96),(R (R (R Z2810 u51 51) u53 53) u183 183),Z6436,Z7720⟩⟩,⟨⟨(R u74 Z501 74),Z1873,Z3248,(R (R (R Z6918 u6 6) u18 18) u70 70)⟩,⟨Z1025,Z2192,Z4841,(R (R Z7026 u6 6) u70 70)⟩,⟨(R u74 Z1336 74),(R u112 Z2475 112),(R Z6020 u4 4),(R Z7374 u101 101)⟩,⟨(R u32 Z1523 32),Z2888,Z6630,(R Z7813 u101 101)⟩⟩,⟨⟨(R u74 Z605 74),Z1978,Z3335,(R (R (R Z6954 u6 6) u18 18) u70 70)⟩,⟨(R Z1143 u85 85),Z2235,Z5413,(R (R (R Z7087 u18 18) u71 71) u101 101)⟩,⟨Z1375,(R u114 (R Z2574 u98 98) 114),(R (R Z6089 u6 6) u70 70),(R Z7533 u18 18)⟩,⟨(R u96 Z1600 96),(R (R (R Z3020 u51 51) u57 57) u187 187),Z6708,(R u96 Z1600 96)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z2029 u71 71) u101 101),Z3615,(R (R (R Z6984 u6 6) u70 70) u101 101)⟩,⟨(R (R Z1197 u71 71) u85 85),Z2295,Z5624,(R Z7142 u71 71)⟩,⟨Z1408,Z2748,(R Z6357 u18 18),Z7602⟩,⟨(R u96 Z1652 96),Z3061,(R (R Z6737 u4 4) u71 71),(R u96 Z1652 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1818,Z3163,(R (R (R (R Z6887 u6 6) u18 18) u70 70) u71 71)⟩,⟨Z989,Z2136,Z3873,(R (R (R Z7014 u6 6) u70 70) u101 101)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R u48 Z2409 48),Z5816,(R Z7311 u18 18)⟩,⟨(R u21 Z1471 21),(R (R Z2834 u115 115) u117 117),Z6505,Z7776⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u34 Z1925 34),Z3262,(R (R (R Z6924 u6 6) u70 70) u101 101)⟩,⟨Z1041,Z2203,Z5053,(R (R Z7030 u6 6) u70 70)⟩,⟨(R u74 Z1341 74),(R u112 Z2480 112),(R (R (R Z6047 u6 6) u18 18) u70 70),(R (R Z7493 u18 18) u101 101)⟩,⟨(R u96 Z1546 96),Z2965,Z6656,Z7833⟩⟩,⟨⟨(R u77 (R u69 Z658 69) 77),Z1989,Z3434,(R (R (R Z6958 u6 6) u18 18) u70 70)⟩,⟨(R u21 Z1149 21),(R u48 Z2254 48),Z5505,(R Z7098 u71 71)⟩,⟨Z1388,Z2647,(R Z6119 u71 71),(R (R Z7539 u18 18) u101 101)⟩,⟨(R u96 Z1606 96),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z6718 u4 4) u6 6) u70 70),(R u96 Z1606 96)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2058 112),Z3620,(R (R Z6988 u6 6) u70 70)⟩,⟨(R u32 Z1215 32),(R Z2318 u13 13),Z5692,(R (R Z7147 u71 71) u101 101)⟩,⟨Z1412,(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z6367 u18 18),(R Z7610 u101 101)⟩,⟨(R u96 Z1656 96),Z3101,(R (R Z6771 u4 4) u101 101),(R u96 Z1656 96)⟩⟩⟩,⟨⟨⟨Z310,Z1851,Z3193,(R (R (R (R Z6893 u6 6) u70 70) u71 71) u101 101)⟩,⟨Z1016,(R u34 Z2144 34),Z3881,(R (R Z7018 u6 6) u70 70)⟩,⟨(R (R Z1301 u73 73) u81 81),(R u112 Z2433 112),Z5869,(R Z7319 u18 18)⟩,⟨(R u77 Z1498 77),Z2840,Z6580,Z7783⟩⟩,⟨⟨Z557,Z1932,(R u48 (R u32 Z3283 32) 48),(R (R Z6930 u6 6) u70 70)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z2217,Z5225,(R (R Z7036 u6 6) u70 70)⟩,⟨(R u74 Z1350 74),(R u112 Z2485 112),(R (R Z6065 u6 6) u70 70),(R Z7497 u18 18)⟩,⟨(R u96 Z1556 96),(R (R (R Z2971 u50 50) u57 57) u186 186),Z6672,(R u96 Z1556 96)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z1993,Z3510,(R (R Z6964 u6 6) u70 70)⟩,⟨(R u21 Z1161 21),(R u112 Z2273 112),Z5534,(R Z7106 u71 71)⟩,⟨Z1396,(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6146 u71 71),(R Z7546 u18 18)⟩,⟨(R u96 Z1644 96),(R (R Z3047 u115 115) u121 121),(R (R (R Z6724 u4 4) u6 6) u70 70),(R u96 Z1644 96)⟩⟩,⟨⟨(R u114 Z927 114),(R u112 Z2067 112),Z3759,(R (R Z7002 u6 6) u70 70)⟩,⟨(R u96 Z1232 96),(R u77 Z2334 77),Z5749,(R Z7152 u71 71)⟩,⟨(R u32 Z1426 32),(R u114 Z2771 114),(R Z6388 u18 18),Z7620⟩,⟨(R u34 (R u2 Z1730 2) 34),Z3109,(R Z6807 u4 4),(R u34 (R u2 Z1730 2) 34)⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z1865 u98 98),Z3211,(R (R (R Z6897 u6 6) u70 70) u71 71)⟩,⟨Z1021,(R u74 Z2172 74),Z4772,(R (R Z7022 u6 6) u70 70)⟩,⟨Z1307,(R u48 Z2471 48),Z5942,Z7366⟩,⟨(R u77 Z1508 77),Z2864,(R Z6620 u101 101),(R Z7804 u101 101)⟩⟩,⟨⟨Z565,(R (R Z1974 u70 70) u101 101),(R u112 (R u96 Z3309 96) 112),(R (R (R Z6950 u6 6) u18 18) u70 70)⟩,⟨(R u21 Z1104 21),Z2229,Z5386,(R Z7067 u71 71)⟩,⟨Z1364,(R u114 (R u113 Z2552 113) 114),(R (R Z6078 u6 6) u70 70),(R Z7515 u18 18)⟩,⟨(R u32 Z1576 32),(R u114 Z2992 114),Z6692,(R u32 Z1576 32)⟩⟩,⟨⟨(R u77 Z763 77),Z2020,Z3589,(R (R Z6968 u6 6) u70 70)⟩,⟨Z1181,(R u112 Z2281 112),Z5565,(R Z7123 u71 71)⟩,⟨Z1402,(R u114 Z2668 114),Z6244,Z7579⟩,⟨(R u96 Z1648 96),Z3054,(R (R (R Z6729 u4 4) u6 6) u70 70),(R u96 Z1648 96)⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z2084,Z3764,(R (R Z7006 u6 6) u70 70)⟩,⟨(R u96 Z1241 96),(R u48 Z2360 48),Z5792,(R Z7158 u71 71)⟩,⟨(R u96 Z1444 96),Z2796,(R Z6420 u101 101),(R Z7707 u101 101)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z3141,(R Z6837 u4 4),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z3156 u117 117) u121 121),(R Z6863 u4 4)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z2133 u73 73) u97 97) u121 121),Z3860,(R (R (R Z7011 u6 6) u70 70) u101 101)⟩,⟨Z1254,(R u112 Z2387 112),Z5813,(R Z7165 u71 71)⟩,⟨(R u96 Z1457 96),(R (R (R Z2813 u51 51) u53 53) u183 183),Z6440,(R Z7769 u101 101)⟩⟩,⟨⟨(R u74 Z504 74),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z3251,(R (R Z6919 u6 6) u70 70)⟩,⟨Z1037,Z2193,Z4848,(R (R Z7027 u6 6) u70 70)⟩,⟨Z1338,(R u112 Z2476 112),(R (R Z6038 u6 6) u70 70),(R Z7375 u101 101)⟩,⟨(R u32 Z1530 32),Z2892,Z6632,(R Z7816 u101 101)⟩⟩,⟨⟨Z616,Z1980,Z3337,(R (R (R Z6955 u6 6) u18 18) u70 70)⟩,⟨(R (R Z1145 u70 70) u85 85),Z2238,Z5464,(R (R Z7090 u18 18) u71 71)⟩,⟨Z1376,Z2628,(R (R Z6092 u6 6) u70 70),(R Z7535 u18 18)⟩,⟨(R u96 Z1603 96),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R (R Z6713 u4 4) u6 6) u70 70) u71 71),(R u96 Z1603 96)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2038 48),Z3616,(R (R Z6985 u6 6) u70 70)⟩,⟨(R (R Z1198 u71 71) u85 85),Z2300,Z5649,(R Z7143 u71 71)⟩,⟨Z1409,Z2749,(R Z6359 u18 18),(R Z7606 u101 101)⟩,⟨(R u96 Z1653 96),Z3075,(R (R Z6741 u4 4) u71 71),(R u96 Z1653 96)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),(R u34 Z1820 34),Z3181,(R (R (R Z6888 u6 6) u70 70) u71 71)⟩,⟨Z996,(R u34 Z2138 34),Z3874,(R (R (R Z7015 u6 6) u70 70) u101 101)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R u112 Z2428 112),Z5848,(R Z7313 u18 18)⟩,⟨(R u21 Z1477 21),(R (R Z2835 u115 115) u117 117),Z6509,Z7777⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z1927,Z3264,(R (R Z6925 u6 6) u70 70)⟩,⟨(R u21 Z1044 21),Z2204,Z5137,(R (R Z7031 u6 6) u70 70)⟩,⟨Z1342,(R u112 Z2482 112),(R (R (R Z6048 u6 6) u18 18) u70 70),(R Z7494 u18 18)⟩,⟨(R u96 Z1547 96),(R (R (R Z2967 u50 50) u57 57) u186 186),Z6660,Z7835⟩⟩,⟨⟨(R u77 (R u69 Z659 69) 77),Z1990,Z3452,(R (R Z6960 u6 6) u70 70)⟩,⟨(R u21 Z1152 21),(R u48 Z2259 48),Z5508,(R (R Z7099 u71 71) u101 101)⟩,⟨Z1390,Z2648,(R Z6120 u71 71),(R (R Z7543 u18 18) u101 101)⟩,⟨(R u96 Z1607 96),Z3035,(R (R (R Z6720 u4 4) u6 6) u70 70),(R u96 Z1607 96)⟩⟩,⟨⟨Z920,(R u112 Z2061 112),Z3686,(R (R Z6989 u6 6) u70 70)⟩,⟨(R u32 Z1219 32),Z2327,Z5704,(R (R Z7148 u71 71) u101 101)⟩,⟨(R u32 Z1418 32),(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z6377 u18 18),(R Z7611 u101 101)⟩,⟨(R u96 Z1658 96),Z3103,(R Z6777 u4 4),(R u96 Z1658 96)⟩⟩⟩,⟨⟨⟨Z320,Z1852,Z3207,(R (R (R Z6894 u6 6) u70 70) u71 71)⟩,⟨Z1017,(R u74 Z2166 74),Z3882,(R (R Z7019 u6 6) u70 70)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R u112 Z2434 112),Z5870,(R Z7324 u101 101)⟩,⟨Z1499,Z2841,(R Z6604 u101 101),Z7784⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z1971 u98 98) u101 101),(R u48 (R u32 Z3284 32) 48),(R (R Z6931 u6 6) u70 70)⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z2219,Z5250,(R Z7055 u71 71)⟩,⟨(R u74 Z1352 74),(R u112 Z2487 112),(R (R (R Z6069 u6 6) u70 70) u101 101),(R Z7500 u18 18)⟩,⟨(R u96 Z1558 96),(R u114 Z2987 114),Z6676,(R u96 Z1558 96)⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z1996,Z3515,(R (R Z6965 u6 6) u70 70)⟩,⟨(R u21 Z1164 21),(R u112 Z2274 112),Z5543,(R Z7119 u71 71)⟩,⟨Z1397,(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6156 u71 71),(R Z7547 u18 18)⟩,⟨(R u96 Z1645 96),(R (R Z3049 u115 115) u121 121),(R (R (R Z6725 u4 4) u6 6) u70 70),(R u96 Z1645 96)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R u112 Z2073 112),Z3761,(R (R Z7003 u6 6) u70 70)⟩,⟨(R u96 Z1235 96),(R u77 Z2340 77),Z5757,(R Z7154 u71 71)⟩,⟨(R u32 Z1431 32),(R Z2784 u117 117),Z6408,Z7624⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),Z3115,(R Z6813 u4 4),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩⟩⟩,⟨⟨⟨Z398,(R Z1866 u98 98),Z3222,(R (R (R Z6898 u6 6) u70 70) u71 71)⟩,⟨Z1022,(R u74 Z2181 74),Z4774,(R (R Z7023 u6 6) u70 70)⟩,⟨Z1311,(R u112 Z2472 112),(R (R (R Z5954 u4 4) u6 6) u70 70),Z7368⟩,⟨(R u77 Z1511 77),Z2865,(R Z6624 u101 101),(R Z7806 u101 101)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),(R (R (R Z1975 u70 70) u98 98) u101 101),(R u112 (R u96 Z3310 96) 112),(R (R (R (R Z6951 u6 6) u18 18) u70 70) u101 101)⟩,⟨Z1134,Z2230,Z5387,(R (R Z7082 u18 18) u71 71)⟩,⟨Z1369,(R u114 (R u113 Z2553 113) 114),(R (R Z6079 u6 6) u70 70),(R Z7517 u18 18)⟩,⟨(R u32 Z1578 32),(R Z2995 u121 121),Z6696,(R u32 Z1578 32)⟩⟩,⟨⟨(R Z775 u71 71),(R (R Z2025 u71 71) u101 101),Z3591,(R (R Z6969 u6 6) u70 70)⟩,⟨Z1192,(R u112 Z2285 112),Z5597,(R Z7139 u71 71)⟩,⟨Z1403,(R u114 Z2670 114),Z6252,(R Z7580 u101 101)⟩,⟨(R u96 Z1649 96),Z3055,(R (R (R Z6730 u4 4) u6 6) u70 70),(R u96 Z1649 96)⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3828,(R (R Z7007 u6 6) u70 70)⟩,⟨(R u96 Z1242 96),(R u48 Z2364 48),Z5798,(R Z7159 u71 71)⟩,⟨(R u96 Z1445 96),Z2797,Z6424,(R Z7708 u101 101)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z3147,(R Z6849 u4 4),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z3157 u117 117) u121 121),(R Z6866 u4 4)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z2134 u73 73) u97 97) u121 121),Z3861,(R (R (R Z7012 u6 6) u70 70) u101 101)⟩,⟨Z1255,(R u48 Z2403 48),Z5814,(R Z7167 u71 71)⟩,⟨(R u96 Z1458 96),Z2823,Z6444,(R Z7770 u101 101)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z3252,(R (R Z6921 u6 6) u70 70)⟩,⟨Z1038,Z2197,Z4860,(R (R Z7028 u6 6) u70 70)⟩,⟨(R u74 Z1339 74),(R u112 Z2478 112),(R (R (R Z6045 u6 6) u18 18) u70 70),(R Z7376 u101 101)⟩,⟨(R u32 Z1534 32),Z2958,Z6640,(R Z7817 u101 101)⟩⟩,⟨⟨(R u77 (R u69 Z652 69) 77),Z1981,Z3339,(R (R (R Z6956 u6 6) u18 18) u70 70)⟩,⟨(R Z1147 u70 70),Z2239,Z5478,(R (R Z7091 u18 18) u71 71)⟩,⟨Z1378,Z2645,(R (R Z6113 u18 18) u71 71),(R Z7537 u18 18)⟩,⟨(R u96 Z1604 96),(R (R Z3022 u57 57) u187 187),(R (R (R Z6715 u4 4) u6 6) u70 70),(R u96 Z1604 96)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2044 48),Z3617,(R (R Z6986 u6 6) u70 70)⟩,⟨(R (R Z1200 u71 71) u85 85),Z2306,Z5671,(R Z7144 u71 71)⟩,⟨Z1410,Z2750,(R Z6365 u18 18),(R Z7608 u101 101)⟩,⟨(R u96 Z1654 96),Z3078,(R (R Z6746 u4 4) u71 71),(R u96 Z1654 96)⟩⟩⟩,⟨⟨⟨Z308,(R u34 Z1821 34),Z3189,(R (R (R Z6890 u6 6) u70 70) u71 71)⟩,⟨(R (R Z1010 u4 4) u18 18),Z2139,Z3875,(R (R Z7016 u6 6) u70 70)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R u112 Z2429 112),Z5849,(R Z7316 u18 18)⟩,⟨(R u21 Z1484 21),(R (R Z2836 u115 115) u117 117),Z6528,Z7779⟩⟩,⟨⟨Z512,(R u34 Z1929 34),(R u48 (R u32 Z3274 32) 48),(R (R Z6927 u6 6) u70 70)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z2205,Z5189,(R (R Z7034 u6 6) u70 70)⟩,⟨(R u74 Z1343 74),(R u112 Z2483 112),(R (R Z6050 u6 6) u70 70),(R Z7495 u18 18)⟩,⟨(R u96 Z1548 96),(R (R (R Z2968 u50 50) u57 57) u186 186),Z6664,(R u96 Z1548 96)⟩⟩,⟨⟨(R u77 (R u69 Z664 69) 77),Z1991,Z3454,(R (R Z6962 u6 6) u70 70)⟩,⟨(R u21 Z1159 21),(R u48 Z2261 48),Z5524,(R Z7104 u71 71)⟩,⟨Z1394,(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6128 u71 71),(R (R Z7544 u18 18) u101 101)⟩,⟨(R u32 Z1642 32),Z3044,(R (R (R Z6722 u4 4) u6 6) u70 70),(R u32 Z1642 32)⟩⟩,⟨⟨(R u114 Z922 114),(R u112 Z2064 112),Z3733,(R (R Z6990 u6 6) u70 70)⟩,⟨(R u32 Z1221 32),(R u77 Z2328 77),Z5706,(R (R Z7149 u71 71) u101 101)⟩,⟨(R u32 Z1420 32),(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z6379 u18 18),Z7612⟩,⟨(R u34 (R u2 Z1725 2) 34),Z3104,(R (R Z6793 u4 4) u18 18),(R u34 (R u2 Z1725 2) 34)⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z1853,Z3208,(R (R (R Z6895 u6 6) u70 70) u71 71)⟩,⟨Z1018,Z2168,Z3883,(R (R Z7020 u6 6) u70 70)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R u112 Z2435 112),Z5871,(R Z7345 u101 101)⟩,⟨(R u77 Z1502 77),Z2852,(R Z6608 u101 101),Z7791⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R Z1972 u70 70) u98 98) u101 101),(R u112 (R u96 Z3300 96) 112),(R (R (R Z6946 u6 6) u18 18) u70 70)⟩,⟨Z1095,Z2223,Z5269,(R Z7057 u71 71)⟩,⟨Z1355,(R u114 (R u113 Z2549 113) 114),(R (R (R Z6072 u6 6) u70 70) u101 101),(R Z7513 u18 18)⟩,⟨(R u32 Z1573 32),Z2988,Z6680,(R u32 Z1573 32)⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z2002,Z3540,(R (R Z6966 u6 6) u70 70)⟩,⟨Z1167,(R u112 Z2279 112),Z5555,(R (R Z7120 u71 71) u101 101)⟩,⟨Z1400,(R u114 Z2666 114),(R Z6164 u71 71),(R Z7559 u18 18)⟩,⟨(R u96 Z1646 96),(R (R Z3051 u115 115) u121 121),(R (R (R Z6726 u4 4) u6 6) u70 70),(R u96 Z1646 96)⟩⟩,⟨⟨Z936,(R u112 Z2074 112),Z3762,(R (R Z7004 u6 6) u70 70)⟩,⟨(R u96 Z1236 96),Z2348,Z5759,(R Z7155 u71 71)⟩,⟨(R u32 Z1432 32),Z2787,Z6413,(R Z7697 u101 101)⟩,⟨Z1765,(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6816 u4 4),Z1765⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z1869,Z3229,(R (R (R Z6899 u6 6) u70 70) u71 71)⟩,⟨Z1023,(R Z2183 u98 98),Z4814,(R (R Z7024 u6 6) u70 70)⟩,⟨Z1314,(R u112 Z2473 112),(R Z5994 u4 4),(R Z7371 u101 101)⟩,⟨(R Z1514 u85 85),Z2867,(R Z6628 u101 101),(R Z7807 u101 101)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z1976 u70 70) u98 98),Z3331,(R (R (R Z6952 u6 6) u18 18) u70 70)⟩,⟨Z1139,Z2231,Z5388,(R (R Z7084 u18 18) u71 71)⟩,⟨Z1373,(R u114 (R u113 Z2555 113) 114),(R (R Z6080 u6 6) u70 70),(R Z7519 u18 18)⟩,⟨(R u32 Z1579 32),Z2999,Z6700,(R u32 Z1579 32)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z2026 u71 71) u101 101),Z3595,(R (R Z6970 u6 6) u70 70)⟩,⟨(R (R Z1195 u71 71) u85 85),(R u112 Z2286 112),Z5621,(R Z7140 u71 71)⟩,⟨Z1404,(R Z2679 u115 115),Z6288,Z7598⟩,⟨(R u96 Z1650 96),Z3056,(R (R Z6732 u4 4) u71 71),(R u96 Z1650 96)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3829,(R (R Z7008 u6 6) u70 70)⟩,⟨(R u96 Z1244 96),(R u112 Z2375 112),Z5803,(R Z7160 u71 71)⟩,⟨(R u96 Z1446 96),Z2807,Z6429,(R Z7710 u101 101)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R Z3152 u117 117) u121 121),(R Z6852 u4 4),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13435 ok13435)
