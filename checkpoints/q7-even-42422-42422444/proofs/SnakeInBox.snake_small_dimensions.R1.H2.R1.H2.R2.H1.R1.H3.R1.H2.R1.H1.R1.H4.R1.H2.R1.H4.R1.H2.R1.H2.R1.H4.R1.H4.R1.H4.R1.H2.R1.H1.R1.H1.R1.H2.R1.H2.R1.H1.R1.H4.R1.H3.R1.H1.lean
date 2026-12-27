import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s39928 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3178789) (lf 9002812826777043746830) (lf 548869)) (node (lf 97318524477583) (lf 7895918111459421437968) (lf 1126030761880666222) (lf 97318524477583)) (node (lf 1495245659191222346) (lf 7895990182247599030312) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1908903) (lf 1062938032812687382) (lf 1908903) (lf 1908903))) (node (node (lf 44531361898505) (lf 3539277) (lf 882803393566228502) (lf 44531361898505)) (node (lf 31339772796967) (lf 7895963151853741735960) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448465) (lf 7896107279136445759534) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946281) (lf 13154656326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3959676957) (lf 3424633) (lf 1107993271479484452) (lf 3959676957)) (node (lf 138001528610995) (lf 6862972507520915324956) (lf 138001528610995) (lf 138001528610995)) (node (lf 103367511432038939215052822) (lf 9371873833230728282170) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812360888) (lf 1099009161767583854) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1384489) (lf 900814488306475052) (lf 9224480013630762303526) (lf 1384489)) (node (lf 2105535) (lf 7379472335485979164702) (lf 2105535) (lf 2105535)) (node (lf 8389369941) (lf 639585916092006408) (lf 8389369941) (lf 8389369941)) (node (lf 1056895) (lf 909801896486158344) (lf 1056895) (lf 1056895)))) (node (node (node (lf 9740205143287027277828) (lf 3244331) (lf 1071934784022298638) (lf 9740205143287027277828)) (node (lf 7583703085) (lf 9297978747454954586128) (lf 1062977062656868422) (lf 7583703085)) (node (lf 14832738501) (lf 9150422822457658785832) (lf 14832738501) (lf 14832738501)) (node (lf 16175145129) (lf 90168611094564) (lf 16175145129) (lf 16175145129))) (node (node (lf 1728659) (lf 3359063) (lf 1107993270539960342) (lf 1728659)) (node (lf 101717107957911) (lf 7379517368183718068248) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211795902611) (lf 9150548926545760272430) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867061) (lf 141303754555510) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 4228112399) (lf 3473789) (lf 9224281854147646013476) (lf 4228112399)) (node (lf 8389107741) (lf 9371765730346996776988) (lf 8389107741) (lf 8389107741)) (node (lf 5973401685) (lf 9372080998813587701818) (lf 5973401685) (lf 5973401685)) (node (lf 140204578660539) (lf 7453124191697502322696) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 101716168335525) (lf 927843783054745658) (lf 1125997771565350962) (lf 101716168335525)) (node (lf 116561924391109) (lf 7379517371482252951582) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523604059) (lf 725162012908371982) (lf 8523604059) (lf 8523604059)) (node (lf 3293443) (lf 8781596009781667708936) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13758505099) (lf 3359031) (lf 9224317870850037137422) (lf 13758505099)) (node (lf 168228903354419) (lf 9298122862643030704144) (lf 8781695125257353756746) (lf 168228903354419)) (node (lf 100949364644900102929465414) (lf 9371900844932887904296) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1639371844329504812) (lf 945847192018108454) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 116560313385106) (lf 3228003) (lf 8560235088593331830806) (lf 116560313385106)) (node (lf 3825655849) (lf 9371900836136794882072) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771155) (lf 7896044233139708969014) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 137447611514950) (lf 2023543) (lf 2023543))) (node (node (lf 270367) (lf 900799095143686160) (lf 7748434242956652068902) (lf 270367)) (node (lf 4228309023) (lf 9371864809538799108124) (lf 4228309023) (lf 4228309023)) (node (lf 14564368537) (lf 7896161339924160348238) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 9002686722688942260232) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 163831125229612) (lf 1080977167783411779) (lf 9224434984231558283314) (lf 163831125229612)) (node (lf 99135754527527676485877768) (lf 7527172388865490616350) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14966972575) (lf 1157536164438687758) (lf 14966972575) (lf 14966972575)) (node (lf 3293455) (lf 7748308128972945932302) (lf 3293455) (lf 3293455)))) (node (node (node (lf 43433863553039) (lf 3375433) (lf 738672806958759958) (lf 43433863553039)) (node (lf 11363716799950966136882) (lf 6862900447727854010392) (lf 8781713144053909782610) (lf 11363716799950966136882)) (node (lf 1071978771065200782) (lf 9372026947921477763116) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1648386740367253582) (lf 97867339972658) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 118209782161559) (lf 3342703) (lf 9076545771971115532324) (lf 118209782161559)) (node (lf 16711622825) (lf 7895918118056491204636) (lf 16711622825) (lf 16711622825)) (node (lf 65426915254355) (lf 8855401025763917086774) (lf 65426915254355) (lf 65426915254355)) (node (lf 17114783927) (lf 1157555960211685458) (lf 17114783927) (lf 17114783927))) (node (node (lf 1315079681447600132) (lf 918821190502998046) (lf 1062940778772873254) (lf 1315079681447600132)) (node (lf 516153) (lf 9372080982320913285148) (lf 516153) (lf 516153)) (node (lf 104576584825608357357961290) (lf 9298239994716249522262) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 115457138711704186634747966) (lf 9002758780282980319240) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15906218149) (lf 7600743184681767469072) (lf 1098989372907094090) (lf 15906218149)) (node (lf 50033081294923) (lf 8043735266125826129950) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827025) (lf 1157562552718147598) (lf 1827025) (lf 1827025)) (node (lf 3490073) (lf 9076536752677232869390) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 2483101701) (lf 3162407) (lf 909834886398427150) (lf 2483101701)) (node (lf 1071961176731410598) (lf 7600815242275805528080) (lf 945866977925742662) (lf 1071961176731410598)) (node (lf 130306155323595) (lf 9371729708147047514152) (lf 130306155323595) (lf 130306155323595)) (node (lf 135255904026790) (lf 1098966829831716886) (lf 135255904026790) (lf 135255904026790))) (node (node (lf 10035389090458612408334) (lf 3490127) (lf 8560090973405255712790) (lf 10035389090458612408334)) (node (lf 65424767508503) (lf 9371702677753190219800) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948553) (lf 9371864819434403758126) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991998988336) (lf 111063829061706) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 155035032076316) (lf 3539321) (lf 1044925280483328036) (lf 155035032076316)) (node (lf 137451705696443) (lf 8043564128240474112028) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804250415255) (lf 9150548933142830039098) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056315) (lf 1126030759531855982) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241189) (lf 1116987273641484332) (lf 1044942877635706930) (lf 57727112241189)) (node (lf 2105533) (lf 6862972508620426952734) (lf 2105533) (lf 2105533)) (node (lf 8389369885) (lf 801729253485199368) (lf 8389369885) (lf 8389369885)) (node (lf 2105599) (lf 1071931485487415304) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261177481) (lf 3391789) (lf 7748542316153569624078) (lf 110512261177481)) (node (lf 11879702701) (lf 7822320286348798918672) (lf 1071986461069115462) (lf 11879702701)) (node (lf 1695823) (lf 8855337967672552390696) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 1157536165915082788) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10537345171) (lf 3359067) (lf 1044917583901933590) (lf 10537345171)) (node (lf 135802505322675) (lf 7600896311467144855576) (lf 135802505322675) (lf 135802505322675)) (node (lf 981902380739747986) (lf 9150666020136072118318) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1675407239156768820) (lf 141300800766022) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 52228882882575) (lf 3383707) (lf 9002956954059747770404) (lf 52228882882575)) (node (lf 12685058221) (lf 7822257242551085383708) (lf 12685058221) (lf 12685058221)) (node (lf 5973385289) (lf 9298086864632337252424) (lf 5973385289) (lf 5973385289)) (node (lf 138555311210682) (lf 8781289765007005958152) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 128104984289447) (lf 1080966172667043898) (lf 8781560004074392862770) (lf 128104984289447)) (node (lf 47834058006599) (lf 8043600158137004769310) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054815) (lf 747686058359308302) (lf 6376054815) (lf 6376054815)) (node (lf 3416479) (lf 8781695088973470040072) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11611119761) (lf 3375425) (lf 9076842997451894620174) (lf 11611119761)) (node (lf 102816619585683) (lf 5829873772398985314328) (lf 9003074068540780544074) (lf 102816619585683)) (node (lf 100949364644900102929432590) (lf 9298140890235679752232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057627309) (lf 1071947981584711718) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 30238650343447) (lf 3178857) (lf 9076743922658138800150) (lf 30238650343447)) (node (lf 8120639541) (lf 9372026936926361485336) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 7896107283534492270646) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975031351) (lf 1157552661139882058) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319071) (lf 711652308504789016) (lf 107763280166950) (lf 1319071)) (node (lf 8523341855) (lf 8855364982673246896156) (lf 8523341855) (lf 8523341855)) (node (lf 1794139) (lf 9371909873022863589454) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 882795696045195272) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 19998916654) (lf 1080980466318344259) (lf 111063828348998) (lf 19998916654)) (node (lf 128107668906181) (lf 8043681222930297585694) (lf 128107668906181) (lf 128107668906181)) (node (lf 778321) (lf 1157540562485264398) (lf 778321) (lf 778321)) (node (lf 3440913) (lf 9002686725987477143566) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1216014783430770703) (lf 3490121) (lf 8781388851895389683734) (lf 1216014783430770703)) (node (lf 103915996995749) (lf 7822131139562495524888) (lf 9003083080138081812562) (lf 103915996995749)) (node (lf 5436465225) (lf 7822239238048180518958) (lf 5436465225) (lf 5436465225)) (node (lf 17114734831) (lf 1157540564901183538) (lf 17114734831) (lf 17114734831))) (node (node (lf 963870386017198226) (lf 3457393) (lf 7453286336677250744356) (lf 963870386017198226)) (node (lf 499771) (lf 9297870667660967264284) (lf 499771) (lf 499771)) (node (lf 52232641470535) (lf 9372026953419035902006) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 1157554862176436328) (lf 2039929) (lf 2039929))) (node (node (lf 12080971941) (lf 981871586225709086) (lf 1125991174495584294) (lf 12080971941)) (node (lf 499769) (lf 6715371534432717832222) (lf 499769) (lf 499769)) (node (lf 122610245066955) (lf 9372081016405773746266) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889967) (lf 7748434226463977652232) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 3288719399) (lf 7600761199080276983824) (lf 1062964973934575698) (lf 3288719399)) (node (lf 1486237360290619458) (lf 8855419026968287068190) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 1810641) (lf 801729254424723478) (lf 1810641) (lf 1810641)) (node (lf 3277083) (lf 7453232281387094294542) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 22541129293829) (lf 3309863) (lf 1071964472984059918) (lf 22541129293829)) (node (lf 1071961176664227982) (lf 7600842263873569800208) (lf 1107996566926999622) (lf 1071961176664227982)) (node (lf 13758980293) (lf 7896026211044618059816) (lf 13758980293) (lf 13758980293)) (node (lf 62129453998121) (lf 1125988427595989014) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11879456911) (lf 3277139) (lf 9076599807470062682134) (lf 11879456911)) (node (lf 65424633258007) (lf 7379481339386699038744) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728595) (lf 9150512897748741242926) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 115461875310674) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1286173) (lf 3244411) (lf 1107975676206039076) (lf 1286173)) (node (lf 4094124077) (lf 6862999529118679597084) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068439) (lf 9150566947541339553850) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827243499579) (lf 1126035157578367094) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 57728185999399) (lf 900815587818102830) (lf 1107993272419008562) (lf 57728185999399)) (node (lf 1450145) (lf 8043564129339985739806) (lf 1450145) (lf 1450145)) (node (lf 14832853149) (lf 945844441561317384) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 7748542312855034740744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 109962438246537) (lf 3506479) (lf 9002920913168100835342) (lf 109962438246537)) (node (lf 11879686313) (lf 9298059812248247402512) (lf 1126035154961088582) (lf 11879686313)) (node (lf 52232104534087) (lf 7822347321140702724136) (lf 52232104534087) (lf 52232104534087)) (node (lf 1117024664621220008) (lf 107763279904801) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 14295474323) (lf 3408225) (lf 1125982378402562070) (lf 14295474323)) (node (lf 7010591510958326464662) (lf 7822320290746845429784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 9372080992216517935150) (lf 1744981) (lf 1744981)) (node (lf 139104933028021) (lf 129753177489478) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 105014031999119) (lf 3506559) (lf 9224416962136467374116) (lf 105014031999119)) (node (lf 16980091053) (lf 9150422815860589019164) (lf 16980091053) (lf 16980091053)) (node (lf 5973286937) (lf 9372062992111659581512) (lf 5973286937) (lf 5973286937)) (node (lf 68727732084797) (lf 6051207670890045292552) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 101716168319113) (lf 927851479636181059) (lf 8560235103986494619698) (lf 101716168319113)) (node (lf 1468220762355195970) (lf 7600896314765679738910) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 14967070935) (lf 107761669251086) (lf 14967070935) (lf 14967070935)) (node (lf 3514795) (lf 9224434961141814099976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 94568470151306) (lf 3506497) (lf 9003083042754686468110) (lf 94568470151306)) (node (lf 102266662445202) (lf 8043483061248158040088) (lf 9076870052035007725642) (lf 102266662445202)) (node (lf 131406606491851) (lf 8855220876281263800364) (lf 131406606491851) (lf 131406606491851)) (node (lf 131957301805228) (lf 1157559255793827878) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 1252030385236410391) (lf 3178861) (lf 6567788577942053109796) (lf 1252030385236410391)) (node (lf 12416639157) (lf 6420178592157042720796) (lf 12416639157) (lf 12416639157)) (node (lf 14564368581) (lf 7896134305132256542774) (lf 14564368581) (lf 14564368581)) (node (lf 1684415537855774774) (lf 1157559258209747018) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1351717) (lf 711654507528044572) (lf 1062957275339915302) (lf 1351717)) (node (lf 17114325179) (lf 9371900838335818137628) (lf 17114325179) (lf 17114325179)) (node (lf 52232909905995) (lf 8855401042256591503444) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445872513899808129212) (lf 9076536749378697986056) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7315234853) (lf 1080983764853276739) (lf 130855037943878) (lf 7315234853)) (node (lf 128107668906121) (lf 8043699237328807100446) (lf 128107668906121) (lf 128107668906121)) (node (lf 1056861) (lf 1062938032275816462) (lf 1056861) (lf 1056861)) (node (lf 3211543) (lf 6567779558648170446862) (lf 3211543) (lf 3211543)))) (node (node (node (lf 113811198828687) (lf 3244363) (lf 882796796496363542) (lf 113811198828687)) (node (lf 16443154611) (lf 9150296712871999160344) (lf 9003074085033454960744) (lf 16443154611)) (node (lf 7583965261) (lf 7527109347266800336942) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 1071954575231434785) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10330573028833030774806) (lf 3178869) (lf 9076599815166644076580) (lf 10330573028833030774806)) (node (lf 516155) (lf 7600815248872875294748) (lf 516155) (lf 516155)) (node (lf 47834326425623) (lf 8043681238323460374586) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295481) (lf 1157560359734657128) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 161631296618535) (lf 1144001175226966046) (lf 9076707902657212792870) (lf 161631296618535)) (node (lf 1056825) (lf 7600815249972386922526) (lf 1056825) (lf 1056825)) (node (lf 999920078253867210) (lf 88520216551438) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204578824383) (lf 9224173752363426136072) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 4228243495) (lf 8855139796094808195088) (lf 1062977068562481256) (lf 4228243495)) (node (lf 981897982156300426) (lf 9298239963929923944478) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2105561) (lf 88520752939030) (lf 2105561) (lf 2105561)) (node (lf 3440925) (lf 9002758783581515202574) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 22541666230281) (lf 3506473) (lf 909805195021041678) (lf 22541666230281)) (node (lf 3288719377) (lf 9297942718657935556624) (lf 1071972167417741382) (lf 3288719377)) (node (lf 130306155323589) (lf 9371765736944066543656) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621357445551554600) (lf 107763146694692) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 114910844559497) (lf 3424597) (lf 945863683954327574) (lf 114910844559497)) (node (lf 93694038668630720082395158) (lf 8043564126041450856472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1522263958689046594) (lf 8855392014166615818286) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445818464106941382832) (lf 141303083466860) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1302559) (lf 3375485) (lf 8707773020082839044132) (lf 1302559)) (node (lf 4094074909) (lf 7822239228152575868956) (lf 4094074909) (lf 4094074909)) (node (lf 1108004270019068054) (lf 9298239979323086733370) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1702429936633724986) (lf 6124958618387998687240) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 89462576903014139050622984) (lf 1116988373153112110) (lf 1044932977064722482) (lf 89462576903014139050622984)) (node (lf 581699) (lf 7600869293167915466782) (lf 581699) (lf 581699)) (node (lf 16980353181) (lf 1098966828892192776) (lf 16980353181) (lf 16980353181)) (node (lf 3227907) (lf 9076707886164538376200) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1663115) (lf 3309875) (lf 8707809036785230168078) (lf 1663115)) (node (lf 16174686377) (lf 9298086833846011674640) (lf 9002956974950468698186) (lf 16174686377)) (node (lf 61028197556239) (lf 9371873823335123632168) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722466349) (lf 91268122722342) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295670937) (lf 3514795) (lf 8781559988681230073878) (lf 14295670937)) (node (lf 9076653869361651826838) (lf 8043708241229526974488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531274456747122770) (lf 9372026952319524274228) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 138555110105268) (lf 134151224066118) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 999903581619609750) (lf 774698305241579536) (lf 9224480012531250675748) (lf 999903581619609750)) (node (lf 4228341807) (lf 8043681221830785957916) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 9371927886321861476428) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366077) (lf 7748308125674411048968) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8560118009301034123428) (lf 1144024264971190339) (lf 9076743938051301589042) (lf 8560118009301034123428)) (node (lf 57730333745223) (lf 8855274911780210950174) (lf 57730333745223) (lf 57730333745223)) (node (lf 14967038159) (lf 141296774201358) (lf 14967038159) (lf 14967038159)) (node (lf 3211529) (lf 6567716508253387145230) (lf 3211529) (lf 3211529)))) (node (node (node (lf 112161730035856) (lf 3227975) (lf 9224480000436622770190) (lf 112161730035856)) (node (lf 64324987412517) (lf 6346391613663047041048) (lf 8781695129655400267858) (lf 64324987412517)) (node (lf 1071978771065200842) (lf 9371864818334892130348) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 69826572574799) (lf 1157562554328760358) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 87421443301523) (lf 3244399) (lf 7748380198661611896868) (lf 87421443301523)) (node (lf 12416622761) (lf 7379409283991684235292) (lf 12416622761) (lf 12416622761)) (node (lf 16443416773) (lf 8855392018564662329398) (lf 16443416773) (lf 16443416773)) (node (lf 16712130775) (lf 1157562556744679498) (lf 16712130775) (lf 16712130775))) (node (node (lf 29140078338053) (lf 783713201077731358) (lf 1126007670123216934) (lf 29140078338053)) (node (lf 12819226783) (lf 9298140883638609985564) (lf 12819226783) (lf 12819226783)) (node (lf 67626072694859) (lf 9372081013107238862932) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243728991) (lf 7453232278088559411208) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 130304007577765) (lf 1144052852273938499) (lf 945866985576218698) (lf 130304007577765)) (node (lf 1044953874296242312) (lf 8855364983772758523934) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 663585) (lf 1098966829294845966) (lf 663585) (lf 663585)) (node (lf 3375385) (lf 7748371179367729233934) (lf 3375385) (lf 3375385)))) (node (node (node (lf 927837191354318991) (lf 3391821) (lf 8707610882799672016918) (lf 927837191354318991)) (node (lf 16443220149) (lf 6715371531134182948888) (lf 16443220149) (lf 16443220149)) (node (lf 7583965201) (lf 9150422825756193669166) (lf 7583965201) (lf 7583965201)) (node (lf 16040714415) (lf 1107983375673507890) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563877015) (lf 3277175) (lf 945863684893851684) (lf 14563877015)) (node (lf 8254873651) (lf 9371702679952213475356) (lf 8254873651) (lf 8254873651)) (node (lf 65426780905495) (lf 9371864826031473524794) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955257345633878072) (lf 1157559260491448428) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11745435815) (lf 1080956277062393896) (lf 9002956955159259398182) (lf 11745435815)) (node (lf 1564861) (lf 8855193846986918133790) (lf 1564861) (lf 1564861)) (node (lf 6241869901) (lf 141303082745889) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099733975230) (lf 1044942874817134600) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7449600047) (lf 6862900443329807499280) (lf 1108015263859523692) (lf 7449600047)) (node (lf 1679437) (lf 6862972514117985091624) (lf 1679437) (lf 1679437)) (node (lf 9445732885817342951584) (lf 945838393777602582) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359007) (lf 7748434229762512535566) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 17314627588) (lf 3227941) (lf 9076599803072016171022) (lf 17314627588)) (node (lf 105015105872015) (lf 8043492064049366286352) (lf 1108019661906034804) (lf 105015105872015)) (node (lf 12249124504285802504266) (lf 8855220874082240544808) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 2023663) (lf 1157554856673509398) (lf 2023663) (lf 2023663))) (node (node (lf 44533509398537) (lf 3359055) (lf 801723201742061590) (lf 44533509398537)) (node (lf 31339772796951) (lf 8043537104443686584344) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432137) (lf 8855337970971087274030) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946257) (lf 13154394182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6107160605) (lf 3449251) (lf 1126007669988999204) (lf 6107160605)) (node (lf 104466222637234) (lf 7600842270470639566876) (lf 104466222637234) (lf 104466222637234)) (node (lf 103367511432038389123694614) (lf 8043735281518988918842) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445854497302812229816) (lf 1157559260625666158) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 26940786663461) (lf 927836086473351212) (lf 107764085473330) (lf 26940786663461)) (node (lf 1548473) (lf 7895981169550786134046) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 725157614459142152) (lf 6241820701) (lf 6241820701)) (node (lf 1056893) (lf 945830694041993224) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9740205152083120300036) (lf 3260715) (lf 1098956382189174798) (lf 9740205152083120300036)) (node (lf 3288670225) (lf 9371765723749927010320) (lf 1071984262045827142) (lf 3288670225)) (node (lf 15906480325) (lf 9371783751342576058408) (lf 15906480325) (lf 15906480325)) (node (lf 16712016073) (lf 909817289648668705) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013723795) (lf 3424599) (lf 1126007669049475094) (lf 12013723795)) (node (lf 101717107859607) (lf 7600878297068635340824) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410819158163) (lf 9298122879135705120814) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528305913909) (lf 137452108128378) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6375596047) (lf 3506557) (lf 8560235096289913225252) (lf 6375596047)) (node (lf 12685107381) (lf 7379535384781250838556) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 9371864833728054919240) (lf 5973401673) (lf 5973401673)) (node (lf 139654890217690) (lf 7748272096877392019464) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 92919941079177) (lf 954865381221621818) (lf 7748542335944778924082) (lf 92919941079177)) (node (lf 13691846853) (lf 7600878300367170224158) (lf 13691846853) (lf 13691846853)) (node (lf 6376087583) (lf 1157507577135939598) (lf 6376087583) (lf 6376087583)) (node (lf 3318163) (lf 9002956938666584981512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11611119755) (lf 3424567) (lf 8707908115977032499214) (lf 11611119755)) (node (lf 168229171789875) (lf 9298239956233342550032) (lf 9003056054142271029322) (lf 168229171789875)) (node (lf 100948774286038799349235726) (lf 8855401018067335692328) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639378441399271468) (lf 1157540564095877158) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 116560313417874) (lf 3260771) (lf 8707809041183276679190) (lf 116560313417874)) (node (lf 3825655833) (lf 8043744270026546003992) (lf 3825655833) (lf 3825655833)) (node (lf 14564368595) (lf 8043618185729653817398) (lf 14564368595) (lf 14564368595)) (node (lf 69827109511255) (lf 141304022384710) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 270365) (lf 927820693310562320) (lf 8560090982201348735014) (lf 270365)) (node (lf 8523341879) (lf 7822347314543632957468) (lf 8523341879) (lf 8523341879)) (node (lf 16711885001) (lf 8855392031758801862734) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672121417788) (lf 9076473698983914684424) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 163831125229612) (lf 1117005965339246659) (lf 9003083062545895768114) (lf 163831125229612)) (node (lf 12101532535098593320968) (lf 7600959365160463040542) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 17114587295) (lf 945833992576573454) (lf 17114587295) (lf 17114587295)) (node (lf 3326223) (lf 8559964868217642598414) (lf 3326223) (lf 3326223)))) (node (node (node (lf 43433863667727) (lf 3408201) (lf 7453223278585886048278) (lf 43433863667727)) (node (lf 11363716799950966136868) (lf 7379409281792660979736) (lf 9003074072938827055186) (lf 11363716799950966136868)) (node (lf 1071978770998050958) (lf 9372080991117006307372) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1648386740367253550) (lf 909824992068845618) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 118209782210711) (lf 3375473) (lf 9224119724561060380708) (lf 118209782210711)) (node (lf 16711622809) (lf 8043492070646436053020) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587159) (lf 9150548930943806783542) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310192311) (lf 1157560358258262098) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413531813) (lf 927828389891956766) (lf 1071947978161831974) (lf 99517413531813)) (node (lf 516145) (lf 6346436652957855711262) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 9372026971011221946454) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186634616894) (lf 882803392626704392) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15906349229) (lf 7822104113566684741648) (lf 1107996572161851466) (lf 15906349229)) (node (lf 12175256455500821782594) (lf 8855392005370522796062) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 2105567) (lf 738678859641421846) (lf 2105567) (lf 2105567)) (node (lf 3522841) (lf 9224110705267177717774) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 142938927595525) (lf 3211559) (lf 945863683417456654) (lf 142938927595525)) (node (lf 1071953480082833550) (lf 8855193839290336739344) (lf 1044946171204288582) (lf 1071953480082833550)) (node (lf 14027432139) (lf 6863008542915004121128) (lf 14027432139) (lf 14027432139)) (node (lf 1908841) (lf 1157559254720086038) (lf 1908841) (lf 1908841))) (node (node (lf 82209907429036952849072136) (lf 3539279) (lf 8707664925995200561174) (lf 82209907429036952849072136)) (node (lf 34638307680295) (lf 6641611576436974796824) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027399313) (lf 7896134300734210031662) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279995991730552880) (lf 141300801765450) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 155037179559964) (lf 3187075) (lf 1062939679261245476) (lf 155037179559964)) (node (lf 137451571470514) (lf 8855220867485170778140) (lf 137451571470514) (lf 137451571470514)) (node (lf 135804653068499) (lf 9298122885732774887482) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979483) (lf 1157562559160598638) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 26940786663433) (lf 1135001672419401772) (lf 1062957276145221682) (lf 26940786663433)) (node (lf 1515697) (lf 7379481342685233922078) (lf 1515697) (lf 1515697)) (node (lf 14832853205) (lf 107762945163272) (lf 14832853205) (lf 14832853205)) (node (lf 2105597) (lf 1098953083654291464) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261243017) (lf 3440941) (lf 8560199055398266290190) (lf 110512261243017)) (node (lf 11879702697) (lf 7896107262643771342864) (lf 1126029657402867782) (lf 11879702697)) (node (lf 44535523139655) (lf 9298059825442386935848) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803241) (lf 1157554857613033508) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12147957907) (lf 3490139) (lf 1071939182068809750) (lf 12147957907)) (node (lf 100617327796375) (lf 8043618169236979400728) (lf 100617327796375) (lf 100617327796375)) (node (lf 117661972979858) (lf 9298239972726016966702) (lf 117661972979858) (lf 117661972979858)) (node (lf 1675405039931916340) (lf 115459526115398) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 52231030431767) (lf 3408255) (lf 9076743930354720194596) (lf 52231030431767)) (node (lf 12685058205) (lf 7896044218846057807900) (lf 12685058205) (lf 12685058205)) (node (lf 8120901717) (lf 9298113886230101524552) (lf 8120901717) (lf 8120901717)) (node (lf 139654822838458) (lf 9002650693891923230728) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 101716168335497) (lf 1116994970222878778) (lf 9002920932959310135346) (lf 101716168335497)) (node (lf 12027664488512367419458) (lf 9371765731446508404766) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8523604047) (lf 1157516373229092878) (lf 8523604047) (lf 8523604047)) (node (lf 3449251) (lf 9003056017858387312648) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13758603409) (lf 3408193) (lf 9224416950041839468558) (lf 13758603409)) (node (lf 837769598330101906) (lf 6420169582758764707864) (lf 9076861044835752968266) (lf 837769598330101906)) (node (lf 100949364644899552838074382) (lf 9298239969427482083368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 1157555957258895398) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47830836387863) (lf 3211625) (lf 9224317875248083648534) (lf 47830836387863)) (node (lf 3825541145) (lf 9372080980121890029592) (lf 3825541145) (lf 3825541145)) (node (lf 14295916741) (lf 9371846809433940754486) (lf 14295916741) (lf 14295916741)) (node (lf 1684415537923154006) (lf 1157554860163170378) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1319069) (lf 783709902542848024) (lf 909834888009039910) (lf 1319069)) (node (lf 12819325111) (lf 7896161312436369653788) (lf 12819325111) (lf 12819325111)) (node (lf 6241869907) (lf 9150666037728258162766) (lf 6241869907) (lf 6241869907)) (node (lf 139104664527069) (lf 738665110377365512) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1417261) (lf 1144030862041055299) (lf 115461874925638) (lf 1417261)) (node (lf 119310502109321) (lf 8855337962174994251806) (lf 119310502109321) (lf 119310502109321)) (node (lf 778273) (lf 1044913185855119374) (lf 778273) (lf 778273)) (node (lf 3457297) (lf 9076473702282449567758) (lf 3457297) (lf 3457297)))) (node (node (node (lf 87420906365067) (lf 3539273) (lf 9076536757075279380502) (lf 87420906365067)) (node (lf 12685058227) (lf 7895918115857467949080) (lf 9224444009022999085138) (lf 12685058227)) (node (lf 7583965263) (lf 7896026214343152943150) (lf 7583965263) (lf 7583965263)) (node (lf 16175194319) (lf 1044932980890206258) (lf 16175194319) (lf 16175194319))) (node (node (lf 963870386419859607) (lf 3482023) (lf 7748434241857140441124) (lf 963870386419859607)) (node (lf 8254890043) (lf 9371657643955939688476) (lf 8254890043) (lf 8254890043)) (node (lf 65427317907539) (lf 9372062982216054931510) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393833) (lf 1071984265468428392) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12081004709) (lf 1080950779504255006) (lf 7748542329347709157414) (lf 12081004709)) (node (lf 499761) (lf 6862945487022662680606) (lf 499761) (lf 499761)) (node (lf 138003676356819) (lf 9372063014101892137072) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889951) (lf 8560090965708674318344) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3288719375) (lf 7822122127965194256400) (lf 1071972173189333074) (lf 3288719375)) (node (lf 120410416455883) (lf 9150566932148176764958) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105565) (lf 1157522970835828758) (lf 2105565) (lf 2105565)) (node (lf 3293467) (lf 7748380186566983991310) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 40133315338245) (lf 3326247) (lf 1098986070748332046) (lf 40133315338245)) (node (lf 1450033) (lf 7822203192758487072784) (lf 1126010965704917062) (lf 1450033)) (node (lf 130306960629963) (lf 8043600163634562908200) (lf 130306960629963) (lf 130306960629963)) (node (lf 66527500509225) (lf 1157562553255018518) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316511015049) (lf 3293523) (lf 9224173760060007530518) (lf 97316511015049)) (node (lf 65425170161703) (lf 7600842268271616311320) (lf 65425170161703) (lf 65425170161703)) (node (lf 50033618231379) (lf 9298086850338686091310) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107185) (lf 127556503478376) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1279072875734892573) (lf 3277179) (lf 1125990074983956516) (lf 1279072875734892573)) (node (lf 4094124061) (lf 8043591149838238384156) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568621101266) (lf 9298140900131284402234) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1702429936701104218) (lf 1157562559697469558) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 57727112241161) (lf 927837185984978990) (lf 1126007670928523314) (lf 57727112241161)) (node (lf 2105521) (lf 9371729702649489375262) (lf 2105521) (lf 2105521)) (node (lf 14832804045) (lf 1157552656710696968) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 8560199052099731406856) (lf 3187075) (lf 3187075)))) (node (node (node (lf 109962438312073) (lf 3195187) (lf 9076707889463073259534) (lf 109962438312073)) (node (lf 11879686289) (lf 9371864802941729341456) (lf 8560235117180634153034) (lf 11879686289)) (node (lf 61028197556295) (lf 7896134297435675148328) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 107763280912422) (lf 1941613) (lf 1941613))) (node (node (lf 14295670931) (lf 3440993) (lf 7748542320551616135190) (lf 14295670931)) (node (lf 9076653869361651925158) (lf 8855337958876459368472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327403610195) (lf 9371765743541136310324) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641074869) (lf 141303082745926) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 122606218043535) (lf 3539327) (lf 9224434976534976888868) (lf 122606218043535)) (node (lf 16980091037) (lf 9297996768450533867548) (lf 16980091037) (lf 16980091037)) (node (lf 8120901657) (lf 9372081006510169096264) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019293) (lf 6567716504954852261896) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 128104447385737) (lf 963880277192015939) (lf 8707809056576439468082) (lf 128104447385737)) (node (lf 1468220762757849154) (lf 7822257243650597011486) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14967070927) (lf 107762945212430) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 9076870015751124008968) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112160656195722) (lf 3522881) (lf 9076870019049658892302) (lf 112160656195722)) (node (lf 102266796662930) (lf 8855139800492854706200) (lf 9224444004624952574026) (lf 102266796662930)) (node (lf 122609439694991) (lf 9297942734051098345516) (lf 122609439694991) (lf 122609439694991)) (node (lf 138554371571884) (lf 1107976778603741222) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 1252047977422454807) (lf 3244397) (lf 882796797435887652) (lf 1252047977422454807)) (node (lf 12416639145) (lf 6641539521041959993372) (lf 12416639145) (lf 12416639145)) (node (lf 16443449557) (lf 9298086854736732602422) (lf 16443449557) (lf 16443449557)) (node (lf 17114800375) (lf 1107996569813041226) (lf 17114800375) (lf 17114800375))) (node (node (lf 29140078370853) (lf 837755297094647836) (lf 1071964474594672678) (lf 29140078370853)) (node (lf 12819292335) (lf 8043744272225569259548) (lf 12819292335) (lf 12819292335)) (node (lf 6376087635) (lf 9298122900026426048596) (lf 6376087635) (lf 6376087635)) (node (lf 9445872510601273245884) (lf 9224110701968642834440) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 7315365933) (lf 1117024657037197379) (lf 134153572876358) (lf 7315365933)) (node (lf 1044953874766045380) (lf 9371864810638310735902) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 729169) (lf 1157554856136638478) (lf 729169) (lf 729169)) (node (lf 3277079) (lf 882795696447848462) (lf 3277079) (lf 3277079)))) (node (node (node (lf 783713206245908618) (lf 3260747) (lf 747680006213517334) (lf 783713206245908618)) (node (lf 12416622757) (lf 9297870665461944008728) (lf 9224435013918372233320) (lf 12416622757)) (node (lf 5436448785) (lf 7600896323561772761134) (lf 5436448785) (lf 5436448785)) (node (lf 132507191861423) (lf 1071954578654478386) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84628054252200188107210760) (lf 3277173) (lf 9224173767756588924964) (lf 84628054252200188107210760)) (node (lf 8254906427) (lf 7822176177757792567324) (lf 8254906427) (lf 8254906427)) (node (lf 65426781003799) (lf 9371846811632964010042) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950943320) (lf 1126027460996972648) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 161631833489447) (lf 774711499381112872) (lf 8560235097389424853030) (lf 161631833489447)) (node (lf 401441) (lf 7822176178857304195102) (lf 401441) (lf 401441)) (node (lf 1126021967399051474) (lf 91270270689318) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578693311) (lf 107761266901000) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 3154436111) (lf 9297861653864642740240) (lf 1071984267817238632) (lf 3154436111)) (node (lf 113263389532298) (lf 9372026940224896368670) (lf 113263389532298) (lf 113263389532298)) (node (lf 1777825) (lf 141297311072278) (lf 1777825) (lf 1777825)) (node (lf 3473693) (lf 882803393029357582) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 40133852274697) (lf 3522857) (lf 945833992576876558) (lf 40133852274697)) (node (lf 7583703087) (lf 7379517363785671557136) (lf 1098993765584617542) (lf 7583703087)) (node (lf 14027432133) (lf 7379535391378320605224) (lf 14027432133) (lf 14027432133)) (node (lf 1621361843598065704) (lf 141300398850084) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7674638256168252850312) (lf 3473749) (lf 1044942875756658710) (lf 7674638256168252850312)) (node (lf 93696104730989123407855638) (lf 8855220865286147522584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1522266157712302146) (lf 9298113871936450363438) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445818463007429755056) (lf 141303217684590) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2080563215) (lf 3391869) (lf 8781559996377811468324) (lf 2080563215)) (node (lf 8389107765) (lf 8043600157037493141532) (lf 8389107765) (lf 8389107765)) (node (lf 1108007568621101206) (lf 9372026955618059157562) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204713140443) (lf 6567680476157833232392) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 89464347826477860678582280) (lf 837769590745808950) (lf 1062947375842639922) (lf 89464347826477860678582280)) (node (lf 614467) (lf 7896017198347805163550) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 1157559253780561928) (lf 1826911) (lf 1826911)) (node (lf 3252619) (lf 9224281838754483224584) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13624270987) (lf 3326259) (lf 8781596013080202592270) (lf 13624270987)) (node (lf 16174686353) (lf 8855391997673941401616) (lf 9076743951245441122378) (lf 16174686353)) (node (lf 52232104501263) (lf 7896161319033439420456) (lf 52232104501263) (lf 52232104501263)) (node (lf 68726792233005) (lf 141298384814118) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295670941) (lf 3539297) (lf 9002920917566147346454) (lf 14295670941)) (node (lf 9076653868811560468630) (lf 8855364980474223640600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262711230546) (lf 9372080995515052818484) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136355885252788) (lf 135250735710278) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 999903581619609742) (lf 783705504496336912) (lf 882803394639970342) (lf 999903581619609742)) (node (lf 4228341791) (lf 8855337961075482624028) (lf 4228341791) (lf 4228341791)) (node (lf 14564384921) (lf 9372026965513663807564) (lf 14564384921) (lf 14564384921)) (node (lf 68727329235005) (lf 8559964864919107715080) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8560118009301034123400) (lf 1144026463994478659) (lf 9224317890641246437426) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 9150422816960100646942) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114587351) (lf 909805195020738574) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 882787999866339342) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1171471) (lf 3260743) (lf 6125057705276382412822) (lf 1171471)) (node (lf 64325255864357) (lf 6420178589958019465240) (lf 9003056058540317540434) (lf 64325255864357)) (node (lf 999913480378728590) (lf 8855364991469339918380) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69826572574767) (lf 107764085309473) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100615582834835) (lf 3260783) (lf 8560036937906308562980) (lf 100615582834835)) (node (lf 12416622745) (lf 7526983236581629083676) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 9298113876334496874550) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 1044950573076250706) (lf 16712130743) (lf 16712130743))) (node (node (lf 1315079681447624741) (lf 819741998096760862) (lf 909818389160575014) (lf 1315079681447624741)) (node (lf 17114325167) (lf 9371927859933582409756) (lf 17114325167) (lf 17114325167)) (node (lf 6107586635) (lf 9298140915524447191126) (lf 6107586635) (lf 6107586635)) (node (lf 69827243663455) (lf 7748380183268449107976) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 15906250925) (lf 5829855753602429288464) (lf 1044946177378549834) (lf 15906250925)) (node (lf 1044953874766045320) (lf 9150512888952648220702) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 106390194915959185433296928) (lf 1157559254183215118) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408153) (lf 8560027918612425900046) (lf 3408153) (lf 3408153)))) (node (node (node (lf 927837191354310794) (lf 3440973) (lf 8781397859094644441110) (lf 927837191354310794)) (node (lf 16443154597) (lf 6862945483724127797272) (lf 16443154597) (lf 16443154597)) (node (lf 14027448525) (lf 9297996778346138517550) (lf 14027448525) (lf 14027448525)) (node (lf 140203773255855) (lf 1157560356110778418) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 119307280507017) (lf 3342711) (lf 1044942876696182820) (lf 119307280507017)) (node (lf 8254873651) (lf 6862963500321660567580) (lf 8254873651) (lf 8254873651)) (node (lf 103367511432038939215151174) (lf 8043708259921224646714) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554793) (lf 1157560360003092588) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282306727) (lf 1116985074618228776) (lf 9076743931454231822374) (lf 12282306727)) (node (lf 1564857) (lf 9150341752166807830558) (lf 1564857) (lf 1564857)) (node (lf 8389369947) (lf 141303619682337) (lf 8389369947) (lf 8389369947)) (node (lf 9445881521099197104318) (lf 1071964472581406728) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7449468943) (lf 7379409277394614468624) (lf 1126029662369038444) (lf 7449468943)) (node (lf 59928820162635) (lf 7379481348182792060968) (lf 59928820162635) (lf 59928820162635)) (node (lf 2900034) (lf 1157540563022135318) (lf 2900034) (lf 2900034)) (node (lf 3440927) (lf 8560090969007209201678) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 1204363) (lf 3309861) (lf 9224173755661961019406) (lf 1204363)) (node (lf 131403384938639) (lf 6715371526736136437776) (lf 1126034060415549556) (lf 131403384938639)) (node (lf 1495254456089575501) (lf 9150368779262130241576) (lf 1495254456089575501) (lf 1495254456089575501)) (node (lf 1958055) (lf 1071945232067444758) (lf 1958055) (lf 1958055))) (node (node (lf 10035244966473436872712) (lf 3440975) (lf 7453286328980669349910) (lf 10035244966473436872712)) (node (lf 31339772698647) (lf 8855193843688383250456) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948557) (lf 9150485876150976970798) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695761) (lf 17248583750) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6107389981) (lf 3473785) (lf 909817289648947236) (lf 6107389981)) (node (lf 1126004373065261234) (lf 7822203199355556839452) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804250415315) (lf 8043744288718243676218) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302006923448) (lf 1108016361022341230) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 31338833174565) (lf 981879282807103532) (lf 909834888814346290) (lf 31338833174565)) (node (lf 1548465) (lf 8043555122140730982430) (lf 1548465) (lf 1548465)) (node (lf 8389369933) (lf 725162012505718792) (lf 8389369933) (lf 8389369933)) (node (lf 1056889) (lf 1044909887320539144) (lf 1056889) (lf 1056889)))) (node (node (node (lf 92919001391241) (lf 3309867) (lf 1107963581578133518) (lf 92919001391241)) (node (lf 7583703081) (lf 8043618164838932889616) (lf 1108013059601662022) (lf 7583703081)) (node (lf 15906611405) (lf 7600959370658021179432) (lf 15906611405) (lf 15906611405)) (node (lf 16712016041) (lf 909817295487451172) (lf 16712016041) (lf 16712016041))) (node (node (lf 14161207443) (lf 3473751) (lf 909809593067552790) (lf 14161207443)) (node (lf 105015642841255) (lf 7896026202248525037592) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410953375891) (lf 9371909855430677545006) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329169461) (lf 141304022990970) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6375858207) (lf 3539325) (lf 8707809048879858073636) (lf 6375858207)) (node (lf 12685107373) (lf 7527109337371195686940) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 7896134315027861192776) (lf 8120901719) (lf 8120901719)) (node (lf 139654890217658) (lf 8559928836122088685576) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 128104447402149) (lf 963872580610580538) (lf 8560199075189475590194) (lf 128104447402149)) (node (lf 14228717765) (lf 7822239229252087496734) (lf 14228717765) (lf 14228717765)) (node (lf 6376054863) (lf 738678859104550926) (lf 6376054863) (lf 6376054863)) (node (lf 3326211) (lf 9076743914961557405704) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13758603403) (lf 3522871) (lf 8781695092272004923406) (lf 13758603403)) (node (lf 168229171806259) (lf 9372026932528314974224) (lf 9076843030437243453514) (lf 168229171806259)) (node (lf 100949364581849158054887438) (lf 9298122875837170237480) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104396091597) (lf 1157552658723962918) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 116560313417880) (lf 3309923) (lf 8781596017478249103382) (lf 116560313417880)) (node (lf 8120639543) (lf 9371909843336049639448) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 8855274924974350483510) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 1157540566511796298) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270361) (lf 963849490866397200) (lf 8781451911086266007590) (lf 270361)) (node (lf 4228243487) (lf 7896134290838605381660) (lf 4228243487) (lf 4228243487)) (node (lf 14564270233) (lf 8855401038958056620110) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792886373586534460) (lf 9224047651573859532808) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 19998818348) (lf 1135020364117164099) (lf 9076870038840868192306) (lf 19998818348)) (node (lf 128107132035269) (lf 7822320294045380313118) (lf 128107132035269) (lf 128107132035269)) (node (lf 778333) (lf 945844441963970574) (lf 778333) (lf 778333)) (node (lf 3375377) (lf 8707538820807587446798) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1215997190170869775) (lf 3424585) (lf 7748371183765775745046) (lf 1215997190170869775)) (node (lf 101716973740197) (lf 7526983234382605828120) (lf 9076861049233799479378) (lf 101716973740197)) (node (lf 1712209) (lf 6863008546213539004462) (lf 1712209) (lf 1712209)) (node (lf 1648379043718479918) (lf 1157536166854606898) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 819742003801809042) (lf 3408241) (lf 882803394505752612) (lf 819742003801809042)) (node (lf 1531963) (lf 8855148809891132719132) (lf 1531963) (lf 1531963)) (node (lf 65426915254343) (lf 9371909859828724056118) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 1126015366369067090) (lf 16577650871) (lf 16577650871))) (node (node (lf 98967590600869) (lf 954849988058832926) (lf 1098969576328708134) (lf 98967590600869)) (node (lf 516129) (lf 6420223629252828135454) (lf 516129) (lf 516129)) (node (lf 138003542139091) (lf 9372081014206750490710) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186097745982) (lf 801715505160667144) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1062952877965025444) (lf 5829873768000938803216) (lf 1126010970671366218) (lf 1062952877965025444)) (node (lf 1486230763086635074) (lf 9298113863140357341214) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 1826977) (lf 747686058896179222) (lf 1826977) (lf 1826977)) (node (lf 3195163) (lf 882796795959492622) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1122313) (lf 3227943) (lf 1044942875219787790) (lf 1122313)) (node (lf 1071961176731410574) (lf 6715398548333900709904) (lf 1062960569982206022) (lf 1071961176731410574)) (node (lf 121509793849541) (lf 7379517376979811090472) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642313) (lf 1107974029086474262) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10035389090458612408328) (lf 3195219) (lf 8781451902290172985366) (lf 10035389090458612408328)) (node (lf 30239992635415) (lf 6715398552731947221016) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948497) (lf 8043708253324154880046) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279994892218925104) (lf 115461874925601) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 155037179789340) (lf 3195259) (lf 1071946878650204196) (lf 155037179789340)) (node (lf 137451705688242) (lf 9297942725255005323292) (lf 137451705688242) (lf 137451705688242)) (node (lf 122609976631447) (lf 9371909862027747311674) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827377979451) (lf 1157560360539963508) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57727649128487) (lf 1144008871808360492) (lf 1071964475399979058) (lf 57727649128487)) (node (lf 1515681) (lf 7600842271570151194654) (lf 1515681) (lf 1515681)) (node (lf 14832853197) (lf 141300398620680) (lf 14832853197) (lf 14832853197)) (node (lf 2105593) (lf 1107960283043250184) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92369178460297) (lf 3506477) (lf 8707773007988211138574) (lf 92369178460297)) (node (lf 11879702673) (lf 8043681215233716191248) (lf 1108016358136594502) (lf 11879702673)) (node (lf 61028331806795) (lf 9371846801737359360040) (lf 61028331806795) (lf 61028331806795)) (node (lf 132506789159081) (lf 801732003941990438) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14295441555) (lf 3318163) (lf 1098960780235685910) (lf 14295441555)) (node (lf 135801968418967) (lf 8855274908481676066840) (lf 135801968418967) (lf 135801968418967)) (node (lf 119860996235410) (lf 9372026949020989390894) (lf 119860996235410) (lf 119860996235410)) (node (lf 1675407238955171892) (lf 141301337702470) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 52231030431759) (lf 3441023) (lf 9224317882944665042980) (lf 52231030431759)) (node (lf 16980091061) (lf 8043618171436002656284) (lf 16980091061) (lf 16980091061)) (node (lf 5973385241) (lf 9298239987019668127816) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 9076437670186895654920) (lf 2072701) (lf 2072701))) (node (node (lf 128104447402121) (lf 1135009369000796218) (lf 9076707909254282559538) (lf 128104447402121)) (node (lf 12027664488512367419458) (lf 7379535385880762466334) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6375989279) (lf 801729253887852558) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 9224416946743304585224) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13758734481) (lf 3440961) (lf 8781713106670514438158) (lf 13758734481)) (node (lf 102266796671155) (lf 6862891440528599253016) (lf 9224434997425697816650) (lf 102266796671155)) (node (lf 131405666967755) (lf 9372026945722454507560) (lf 131405666967755) (lf 131405666967755)) (node (lf 138554573168844) (lf 1098969576328445985) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 47832447000599) (lf 3309929) (lf 8781695096670051434518) (lf 47832447000599)) (node (lf 8120639529) (lf 6198817663272125448220) (lf 8120639529) (lf 8120639529)) (node (lf 16443416787) (lf 9371864823832450269238) (lf 16443416787) (lf 16443416787)) (node (lf 1684415537923153974) (lf 1071967772794011722) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1319065) (lf 837753098071392280) (lf 945863685028069414) (lf 1319065)) (node (lf 12819325103) (lf 8043735265026314502172) (lf 12819325103) (lf 12819325103)) (node (lf 6241869899) (lf 9298239990318203011150) (lf 6241869899) (lf 6241869899)) (node (lf 9445872513900345131228) (lf 7453223270889304653832) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7315267629) (lf 1080981565829988419) (lf 127556503011398) (lf 7315267629)) (node (lf 128106595131529) (lf 9150485867354883948574) (lf 128106595131529) (lf 128106595131529)) (node (lf 761945) (lf 1044923633766301710) (lf 761945) (lf 761945)) (node (lf 3490065) (lf 9224047654872394416142) (lf 3490065) (lf 3490065)))) (node (node (node (lf 96217938927759) (lf 3162443) (lf 9224110709665224228886) (lf 96217938927759)) (node (lf 12148170917) (lf 8043492068447412797464) (lf 9224471030620763357266) (lf 12148170917)) (node (lf 5436465169) (lf 9150404811357684154414) (lf 5436465169) (lf 5436465169)) (node (lf 16175194287) (lf 1157552659529269298) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386419851410) (lf 3506545) (lf 8707664933691781955620) (lf 963870386419851410)) (node (lf 8254890043) (lf 6715371533333206204444) (lf 8254890043) (lf 8254890043)) (node (lf 52232641470487) (lf 9372080996614564446262) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440393817) (lf 1157555961688080488) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1368103) (lf 1116979577060089886) (lf 8560199068592405823526) (lf 1368103)) (node (lf 1056829) (lf 7379454321087469649950) (lf 1056829) (lf 1056829)) (node (lf 138003676356811) (lf 9372081028500401651824) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578889919) (lf 8707664918298619166728) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7449485359) (lf 7895909104260166680592) (lf 1108000970208362578) (lf 7449485359)) (node (lf 120410282221707) (lf 9298140884738121613342) (lf 120410282221707) (lf 120410282221707)) (node (lf 1810593) (lf 107762945277974) (lf 1810593) (lf 1810593)) (node (lf 3326235) (lf 8560036925811680657422) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 22541666164741) (lf 3408169) (lf 1107993270003089422) (lf 22541666164741)) (node (lf 3288719405) (lf 7895990169053459496976) (lf 1044950569250865222) (lf 3288719405)) (node (lf 14832738507) (lf 8855256902879259574312) (lf 14832738507) (lf 14832738507)) (node (lf 1621361844068098120) (lf 801730896981164065) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 11879456905) (lf 3342675) (lf 107762206425110) (lf 11879456905)) (node (lf 65425170161687) (lf 7822203197156533583896) (lf 65425170161687) (lf 65425170161687)) (node (lf 12470404365078758056002) (lf 9371873826633658515502) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 132507057856689) (lf 141302815031400) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1548445) (lf 3309947) (lf 7748542328248197529636) (lf 1548445)) (node (lf 8389107771) (lf 6863008536317934354460) (lf 8389107771) (lf 8389107771)) (node (lf 999917878962176150) (lf 9371927876426256826426) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1702429936701104186) (lf 5534662808028219293704) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 57727112224777) (lf 963865983540813870) (lf 909824986230341682) (lf 57727112224777)) (node (lf 2105505) (lf 6862999530218191224862) (lf 2105505) (lf 2105505)) (node (lf 16980353237) (lf 1157554855733985288) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 8707773004689676255240) (lf 3195139) (lf 3195139)))) (node (node (node (lf 900812294652559497) (lf 3227955) (lf 9224281842053018107918) (lf 900812294652559497)) (node (lf 16174686381) (lf 7822347307946563190800) (lf 8707809069770579001418) (lf 16174686381)) (node (lf 43435743043599) (lf 8855364989270316662824) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930637) (lf 107763280650278) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12147990681) (lf 3473761) (lf 8560199059796312801302) (lf 12147990681)) (node (lf 9076653869361651925142) (lf 9298059816646293913624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672045651) (lf 8043618184630142189620) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664330421) (lf 130852689133638) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 855771900802154638) (lf 684626312694005776) (lf 9224443983734231646244) (lf 855771900802154638)) (node (lf 1564735) (lf 9371783744745506291740) (lf 1564735) (lf 1564735)) (node (lf 14564384981) (lf 9371900864724097204300) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019261) (lf 675614715594063880) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 128104984289417) (lf 1080973869248479299) (lf 8781596032871411892274) (lf 128104984289417)) (node (lf 1646665) (lf 7896044219945569435678) (lf 1646665) (lf 1646665)) (node (lf 17114587355) (lf 107761670037518) (lf 17114587355) (lf 17114587355)) (node (lf 3383707) (lf 9224470989938833129480) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112161729937546) (lf 3547567) (lf 9224443971639603740686) (lf 112161729937546)) (node (lf 1482805) (lf 9371648634557661675544) (lf 9224471026222716846154) (lf 1482805)) (node (lf 131405532717199) (lf 9371765739143089799212) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399170220) (lf 1157560355305472038) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1252047979033067543) (lf 3342701) (lf 747687702794911780) (lf 1252047979033067543)) (node (lf 12416639129) (lf 6715326497336932417564) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206597) (lf 9371873831031705026614) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672215) (lf 1107996567665557578) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 24741763391493) (lf 927827290380328988) (lf 1098986072358944806) (lf 24741763391493)) (node (lf 12819292319) (lf 8855419025868775440412) (lf 12819292319) (lf 12819292319)) (node (lf 6376087627) (lf 9298239993616737894484) (lf 6376087627) (lf 6376087627)) (node (lf 2089087) (lf 882796795556839432) (lf 2089087) (lf 2089087))) (node (node (lf 11068532865974057410596) (lf 1135039055815114819) (lf 135253084520518) (lf 11068532865974057410596)) (node (lf 972891882211803272) (lf 7896134291938117009438) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1056857) (lf 1071945231530573838) (lf 1056857) (lf 1056857)) (node (lf 3293463) (lf 738668408912248846) (lf 3293463) (lf 3293463)))) (node (node (node (lf 927828394321764490) (lf 3293515) (lf 7453232285785140805654) (lf 927828394321764490)) (node (lf 134702591025317) (lf 9371657641756916432920) (lf 9224471044914414518380) (lf 134702591025317)) (node (lf 7583965257) (lf 8043618181331607306286) (lf 7583965257) (lf 7583965257)) (node (lf 17114718415) (lf 1071954576506994738) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573028833030774792) (lf 3211639) (lf 107763145949220) (lf 10330573028833030774792)) (node (lf 8254906427) (lf 8043537106642709839900) (lf 8254906427) (lf 8254906427)) (node (lf 65427317907527) (lf 8043699252721969889338) (lf 65427317907527) (lf 65427317907527)) (node (lf 113643749955258445950812216) (lf 1157562558757945448) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 161631833538599) (lf 837761894164414504) (lf 8707809049979369701414) (lf 161631833538599)) (node (lf 1056817) (lf 7895963155152276619294) (lf 1056817) (lf 1056817)) (node (lf 1126021967399051466) (lf 17248583713) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140204310388927) (lf 909834885995773960) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7449468967) (lf 6198817656675055681552) (lf 1108013064836268136) (lf 7449468967)) (node (lf 119860459298954) (lf 9372080983420424912926) (lf 119860459298954) (lf 119860459298954)) (node (lf 2105553) (lf 909815645481811990) (lf 2105553) (lf 2105553)) (node (lf 3490077) (lf 801718803695550478) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 40134926016521) (lf 3162411) (lf 1044913185855422478) (lf 40134926016521)) (node (lf 3288703017) (lf 7822239221555506102288) (lf 1108000964973576262) (lf 3288703017)) (node (lf 15906513101) (lf 8043618178033072422952) (lf 15906513101) (lf 15906513101)) (node (lf 16712081641) (lf 90164651393057) (lf 16712081641) (lf 16712081641))) (node (node (lf 1237139) (lf 3490133) (lf 1071964473520930838) (lf 1237139)) (node (lf 93696104730989123407757334) (lf 9371729699350954491928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1522266157846519874) (lf 9371900848231422787630) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2007157) (lf 134153573245044) (lf 2007157) (lf 2007157))) (node (node (lf 4228112407) (lf 3416479) (lf 9002920925262728740900) (lf 4228112407)) (node (lf 4094009373) (lf 8855256896282189807644) (lf 4094009373) (lf 4094009373)) (node (lf 1108007568553951382) (lf 9298276008120105762874) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204713140411) (lf 882783601417109512) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 89464347826477860678565896) (lf 900822184887869498) (lf 1071954575231598642) (lf 89464347826477860678565896)) (node (lf 680003) (lf 8043591150937750011934) (lf 680003) (lf 680003)) (node (lf 6376087639) (lf 1107974028146950152) (lf 6376087639) (lf 6376087639)) (node (lf 3260675) (lf 8560235080896750436360) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10537279627) (lf 3391797) (lf 9002956941965119864846) (lf 10537279627)) (node (lf 1466419) (lf 9298113855443775946768) (lf 9224317903835385970762) (lf 1466419)) (node (lf 61028197523471) (lf 8855392010868080934952) (lf 61028197523471) (lf 61028197523471)) (node (lf 1639378441600868428) (lf 909818394999078950) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 98966516727954) (lf 3162467) (lf 9076707893861119770646) (lf 98966516727954)) (node (lf 1515577) (lf 9298086838244058185752) (lf 1515577) (lf 1515577)) (node (lf 1531287651155116117) (lf 7379535399074901999670) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 138554908508340) (lf 141303753916486) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 8191210140627843072142) (lf 810727102260609040) (lf 801731997835083814) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 9371846795140289593372) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 9372062994310682837068) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419804) (lf 8707538817509052563464) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8560118009301034107016) (lf 963883575726948419) (lf 8707908135768241799218) (lf 8560118009301034107016)) (node (lf 12101532535098593321030) (lf 9297996769550045495326) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 14967038111) (lf 909815644944941070) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 675618014128947214) (lf 3244303) (lf 3244303)))) (node (node (node (lf 25840603766799) (lf 3293511) (lf 6567779563046216957974) (lf 25840603766799)) (node (lf 64325524299813) (lf 6641539518842936737816) (lf 9076843034835289964626) (lf 64325524299813)) (node (lf 1071971074416656526) (lf 8043744281021662281772) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856700463) (lf 107764086218802) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118207768879251) (lf 3285391) (lf 8781397866791225835556) (lf 118207768879251)) (node (lf 16711622837) (lf 7600770212876601507868) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 9371900852629469298742) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 1157552661676752978) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1315075283132653572) (lf 837756396606275614) (lf 945847186716409894) (lf 1315075283132653572)) (node (lf 17114325151) (lf 9298239962830412316700) (lf 17114325151) (lf 17114325151)) (node (lf 8255135827) (lf 9371927891819419615318) (lf 8255135827) (lf 8255135827)) (node (lf 69826975227999) (lf 8707610875103090622472) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12684992677) (lf 6420151563962208682000) (lf 1062960575888064586) (lf 12684992677)) (node (lf 8560262142083443753096) (lf 9371873817837565493278) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1827037) (lf 1107974028549603342) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 8781388847497343172622) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1187857) (lf 3457357) (lf 9002758787979561713686) (lf 1187857)) (node (lf 9002857885867424759972) (lf 7379454317788934766616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448521) (lf 9371783754641110941742) (lf 14027448521) (lf 14027448521)) (node (lf 1144046262788145326) (lf 1157562555134066738) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14563877001) (lf 3375481) (lf 1071964474460454948) (lf 14563877001)) (node (lf 1007675) (lf 8043555121041219354652) (lf 1007675) (lf 1007675)) (node (lf 103366625961301253300994070) (lf 8855364999165921312826) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554777) (lf 1126029660020228204) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12282355879) (lf 1144006672785104936) (lf 8781695105466144456742) (lf 12282355879)) (node (lf 1564849) (lf 9297915704756752678942) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 134151224172660) (lf 6241869853) (lf 6241869853)) (node (lf 9445881518900173848766) (lf 1098986070345678856) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 61026049777679) (lf 7600770206279531741200) (lf 1099009164116394094) (lf 61026049777679)) (node (lf 59929625469003) (lf 7600842277067709333544) (lf 59929625469003) (lf 59929625469003)) (node (lf 1958121) (lf 1044923634303172630) (lf 1958121) (lf 1958121)) (node (lf 3490079) (lf 8707664921597154050062) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1196170) (lf 3326245) (lf 107761669554190) (lf 1196170)) (node (lf 855780697969049742) (lf 7379454313390888255504) (lf 1126035159927177334) (lf 855780697969049742)) (node (lf 114912724082885) (lf 9297942731852075089960) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023591) (lf 1157555956185153558) (lf 2023591) (lf 2023591))) (node (node (lf 10035389081661512728584) (lf 3457359) (lf 7748434234160559046678) (lf 10035389081661512728584)) (node (lf 65424767508519) (lf 9297915701458217795608) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432081) (lf 9298059828740921819182) (lf 14027432081) (lf 14027432081)) (node (lf 62129722695729) (lf 111063828348961) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6107389983) (lf 3506553) (lf 945846087204782116) (lf 6107389983)) (node (lf 1126004373065261234) (lf 7895990175650529263644) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 119311441748119) (lf 8855401027962940342330) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854496202495295672) (lf 1157560360137310318) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 22542605918217) (lf 1080958476085649452) (lf 945863685833375794) (lf 22542605918217)) (node (lf 1548449) (lf 6715398556030482104350) (lf 1548449) (lf 1548449)) (node (lf 6241755165) (lf 747686057956655112) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 1062924286098456584) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110511187435657) (lf 3326251) (lf 1125977980356050958) (lf 110511187435657)) (node (lf 7583703057) (lf 7600959357463881646096) (lf 1126027458379579462) (lf 7583703057)) (node (lf 8707854109071898132676) (lf 7896107275837910876200) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638012073) (lf 909817293339967524) (lf 15638012073) (lf 15638012073))) (node (node (lf 14161436819) (lf 3539287) (lf 945838390623387670) (lf 14161436819)) (node (lf 105015642841239) (lf 9371765728147973521432) (lf 105015642841239) (lf 105015642841239)) (node (lf 119861130461395) (lf 9371927869829187059758) (lf 119861130461395) (lf 119861130461395)) (node (lf 1675407239156768852) (lf 111061479538758) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 34636696838159) (lf 3359103) (lf 8781596025174830497828) (lf 34636696838159)) (node (lf 16980091067) (lf 7600896313666168111132) (lf 16980091067) (lf 16980091067)) (node (lf 5973401625) (lf 8855365006862502707272) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663316666) (lf 8707502788712033533960) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 97318121824393) (lf 981886979388497978) (lf 8707773027779420438578) (lf 97318121824393)) (node (lf 14228750533) (lf 7896026205547059920926) (lf 14228750533) (lf 14228750533)) (node (lf 8523604055) (lf 1157515273717448718) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 9224317867551502254088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13758734475) (lf 3350935) (lf 9003056021156922195982) (lf 13758734475)) (node (lf 102816619602099) (lf 9372080975723843518480) (lf 9224416983027188301898) (lf 102816619602099)) (node (lf 100949364644900102929465358) (lf 9371909852132142661672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091565) (lf 1157554857747251238) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1237015) (lf 3342691) (lf 9002956946363166375958) (lf 1237015)) (node (lf 3825639449) (lf 9298239960631389061144) (lf 3825639449) (lf 3825639449)) (node (lf 14832804051) (lf 9150422830154240180278) (lf 14832804051) (lf 14832804051)) (node (lf 66528440148023) (lf 1044946175029739594) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270353) (lf 1134986279256612880) (lf 9002812839971183280166) (lf 270353)) (node (lf 8523341871) (lf 8043708243428550230044) (lf 8523341871) (lf 8523341871)) (node (lf 16711884953) (lf 9150548944137946316878) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245805) (lf 6125057697579801018376) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 19998916652) (lf 1144027563506122819) (lf 9224443991430813040690) (lf 19998916652)) (node (lf 114912455598217) (lf 7896107270340352737310) (lf 114912455598217) (lf 114912455598217)) (node (lf 778329) (lf 945833995731091470) (lf 778329) (lf 778329)) (node (lf 3408145) (lf 8781325797102559870990) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1216014783430656015) (lf 3457353) (lf 8707601875600417259542) (lf 1216014783430656015)) (node (lf 12416622771) (lf 7600770210677578252312) (lf 9224435001823744327762) (lf 12416622771)) (node (lf 5436465229) (lf 7600878309163263246382) (lf 5436465229) (lf 5436465229)) (node (lf 1648386740299874350) (lf 945853789087875122) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 963857191877664914) (lf 3441009) (lf 801730898323456036) (lf 963857191877664914)) (node (lf 4094124083) (lf 9150296715071022415900) (lf 4094124083) (lf 4094124083)) (node (lf 48934106488855) (lf 9371927874227233570870) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050661371592886) (lf 1157562557281550418) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 11544101029) (lf 963857187447791646) (lf 1107976775717666854) (lf 11544101029)) (node (lf 1056831) (lf 6641584558137745408030) (lf 1056831) (lf 1056831)) (node (lf 138003542139083) (lf 9372026973210245202010) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711701987074490430) (lf 7453286321284087955464) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1433647) (lf 6862891436130552741904) (lf 1044950575425060946) (lf 1433647)) (node (lf 1486237360156401730) (lf 8043744273325080887326) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1810649) (lf 1157516373765963798) (lf 1810649) (lf 1810649)) (node (lf 3244315) (lf 747675608167006222) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 13745036271621) (lf 3260711) (lf 1062957273729302542) (lf 13745036271621)) (node (lf 8781505959783715618958) (lf 7379481334988652527632) (lf 1071967769371164742) (lf 8781505959783715618958)) (node (lf 130305886871749) (lf 7822239234749645635624) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642281) (lf 1157560354231730198) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731956873) (lf 3227987) (lf 9002812831175090257942) (lf 9731956873)) (node (lf 65424633258023) (lf 6862972505321892069400) (lf 65424633258023) (lf 65424633258023)) (node (lf 8855378520966094717072) (lf 8855364992568851546158) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192107241) (lf 115461875572818) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 155037179789342) (lf 3219847) (lf 1098968476817080356) (lf 155037179789342)) (node (lf 4094124085) (lf 9371729701549977747484) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164759) (lf 8855419042361449857082) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727731871803) (lf 1157562559563251828) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 31338833174537) (lf 837765192699297838) (lf 1098986073164251186) (lf 31338833174537)) (node (lf 2105529) (lf 7895990176750040891422) (lf 2105529) (lf 2105529)) (node (lf 16980353243) (lf 909815644542287880) (lf 16980353243) (lf 16980353243)) (node (lf 2105585) (lf 1125974681821167624) (lf 2105585) (lf 2105585)))) (node (node (node (lf 109961364504713) (lf 3359023) (lf 8781559984283183562766) (lf 109961364504713)) (node (lf 16174686383) (lf 8855337954478412857360) (lf 1126030756914511942) (lf 16174686383)) (node (lf 44535523106831) (lf 9371864816135868874792) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835670185) (lf 1157522971909570598) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12147990675) (lf 3375457) (lf 1107967979624644630) (lf 12147990675)) (node (lf 105015642742935) (lf 7600959361861928157208) (lf 105015642742935) (lf 105015642742935)) (node (lf 119861130453138) (lf 9372062977818008420398) (lf 119861130453138) (lf 119861130453138)) (node (lf 139104933028053) (lf 141302814277702) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86441664369572614550765582) (lf 3473791) (lf 8781695104366632828964) (lf 86441664369572614550765582)) (node (lf 12684992669) (lf 8855274910680699322396) (lf 12684992669) (lf 12684992669)) (node (lf 8120901705) (lf 9372026963314640552008) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084845) (lf 9224011622776840503304) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 97318121808009) (lf 1144016568389754938) (lf 9224281861844227407922) (lf 97318121808009)) (node (lf 1468216364308684866) (lf 7527109338470707314718) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8523603999) (lf 1157522970298957838) (lf 8523603999) (lf 8523603999)) (node (lf 3490053) (lf 8781713103371979554824) (lf 3490053) (lf 3490053)))) (node (node (node (lf 13758734493) (lf 3473729) (lf 9224434964440348983310) (lf 13758734493)) (node (lf 100067639189650) (lf 7600761203478323494936) (lf 9003083075740035301450) (lf 100067639189650)) (node (lf 114912858300559) (lf 9372080988917983051816) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554573168812) (lf 1098969577201500198) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 47832447049751) (lf 3342697) (lf 9076843001849941131286) (lf 47832447049751)) (node (lf 8120639513) (lf 6346391615862070296604) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771141) (lf 7822347328837284118582) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684412239320891446) (lf 1157555959674814538) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1319057) (lf 927825091357073432) (lf 1044942876830400550) (lf 1319057)) (node (lf 12819325087) (lf 8855392004271011168284) (lf 12819325087) (lf 12819325087)) (node (lf 8255152219) (lf 9372081009808703979598) (lf 8255152219) (lf 8255152219)) (node (lf 9445872513900345000124) (lf 7748371176069194350600) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4094009381) (lf 1144031961552699459) (lf 129755526299718) (lf 4094009381)) (node (lf 128107132035209) (lf 9298059819944828796958) (lf 128107132035209) (lf 128107132035209)) (node (lf 761937) (lf 1157552657113350158) (lf 761937) (lf 761937)) (node (lf 3522833) (lf 6125057700878335901710) (lf 3522833) (lf 3522833)))) (node (node (node (lf 96217938911371) (lf 3195211) (lf 6567788570245471715350) (lf 96217938911371)) (node (lf 134702322573477) (lf 8855148807692109463576) (lf 9224480037820018114642) (lf 134702322573477)) (node (lf 5436448841) (lf 9371765740242601426990) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735759) (lf 1157554858552557618) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253401) (lf 3539313) (lf 8781451909986754379812) (lf 1253401)) (node (lf 4228341811) (lf 6862945485923151052828) (lf 4228341811) (lf 4228341811)) (node (lf 65426781003847) (lf 7600959380553625829434) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295513) (lf 1157559260223012968) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 30239724216359) (lf 1134993975838007326) (lf 8707773021182350671910) (lf 30239724216359)) (node (lf 466993) (lf 7527028273677414498334) (lf 466993) (lf 466993)) (node (lf 138003407855819) (lf 9372081032898448162936) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578824415) (lf 8781451894593591590920) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 61026184060967) (lf 8043483056850111528976) (lf 1126015368717877330) (lf 61026184060967)) (node (lf 119860593524939) (lf 9371927861033094037534) (lf 119860593524939) (lf 119860593524939)) (node (lf 1777873) (lf 141300398735382) (lf 1777873) (lf 1777873)) (node (lf 3391773) (lf 8781397854696597929998) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 40134925950981) (lf 3424553) (lf 1126007668512604174) (lf 40134925950981)) (node (lf 3288719401) (lf 8043564121643404345360) (lf 1062964968028782662) (lf 3288719401)) (node (lf 15906480331) (lf 9297978760649094119464) (lf 15906480331) (lf 15906480331)) (node (lf 1621361844068098088) (lf 801730902282879012) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 14026940553) (lf 3391829) (lf 909834886935298070) (lf 14026940553)) (node (lf 65424633159703) (lf 7895990173451506008088) (lf 65424633159703) (lf 65424633159703)) (node (lf 12470404365078758056002) (lf 7896161322331974303790) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9445818464107209818288) (lf 129755526733932) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1810589) (lf 3342715) (lf 8560199067492894195748) (lf 1810589)) (node (lf 4094074925) (lf 7379517370382741323804) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571222) (lf 9150666026733141884986) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1702428837122097210) (lf 6051171642093026263048) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 57728185999369) (lf 1080959575597277230) (lf 945853783786176562) (lf 57728185999369)) (node (lf 9445588753034933305504) (lf 7379508364282998194206) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353229) (lf 1071945231127920648) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 8781559980984648679432) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1171595) (lf 3277107) (lf 8560235084195285319694) (lf 1171595)) (node (lf 11879653521) (lf 8043708236831480463376) (lf 8781596046065551425610) (lf 11879653521)) (node (lf 61029271330891) (lf 9298086847040151207976) (lf 61029271330891) (lf 61029271330891)) (node (lf 68727060930605) (lf 91270270205990) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295474329) (lf 3490145) (lf 8707773012386257649686) (lf 14295474329)) (node (lf 9076626847213796245654) (lf 9371864807339775852568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262711230546) (lf 9371864822732938641460) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 138555110105300) (lf 141303216980038) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 999887088878010510) (lf 711647910458277904) (lf 9224471005331995918372) (lf 999887088878010510)) (node (lf 4228341815) (lf 7896107269240841109532) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 9371909871923351961676) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366109) (lf 7453160220494521352200) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6789194545579406164104) (lf 1117002666804314179) (lf 9002956961756329164850) (lf 6789194545579406164104)) (node (lf 57729796874311) (lf 8043618172535514284062) (lf 57729796874311) (lf 57729796874311)) (node (lf 14967070879) (lf 88520216068110) (lf 14967070879) (lf 14967070879)) (node (lf 3178761) (lf 6051207674188580175886) (lf 3178761) (lf 3178761)))) (node (node (node (lf 112161730035850) (lf 3211591) (lf 9224470993237368012814) (lf 112161730035850)) (node (lf 64325524299827) (lf 6198817661073102192664) (lf 8707908153360427843666) (lf 64325524299827)) (node (lf 131406606491791) (lf 8043618180232095678508) (lf 131406606491791) (lf 131406606491791)) (node (lf 1957999) (lf 1125991177113255974) (lf 1957999) (lf 1957999))) (node (node (lf 1252047979033116695) (lf 3211631) (lf 7453232293481722200100) (lf 1252047979033116695)) (node (lf 16711622839) (lf 6862900449926877265948) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 7896161326730020814902) (lf 14832804037) (lf 14832804037)) (node (lf 140204444672183) (lf 1157560357721391178) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 29139809902597) (lf 981870486714081308) (lf 1107993271613702182) (lf 29139809902597)) (node (lf 17114325175) (lf 9150566931048665137180) (lf 17114325175) (lf 17114325175)) (node (lf 8255168603) (lf 9372026969911710318676) (lf 8255168603) (lf 8255168603)) (node (lf 69827243729007) (lf 747672309632122888) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 11879686309) (lf 1144046255204073539) (lf 137452107808838) (lf 11879686309)) (node (lf 1044949476249731208) (lf 8043708244528061857822) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1056849) (lf 1157555955648282638) (lf 1056849) (lf 1056849)) (node (lf 3326231) (lf 7453223274187839537166) (lf 3326231) (lf 3326231)))) (node (node (node (lf 927837190414786698) (lf 3342667) (lf 7748380190965030502422) (lf 927837190414786698)) (node (lf 12685058213) (lf 6420223625954293252120) (lf 12685058213) (lf 12685058213)) (node (lf 5436416017) (lf 8855274920576303972398) (lf 5436416017) (lf 5436416017)) (node (lf 17114718383) (lf 1157555958064201778) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268893321) (lf 3252619) (lf 909834887874822180) (lf 10268893321)) (node (lf 483379) (lf 9297915703657241051164) (lf 483379) (lf 483379)) (node (lf 65427317907479) (lf 9298077849736501100602) (lf 65427317907479) (lf 65427317907479)) (node (lf 113643749955258445145505848) (lf 1157555961956515948) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100617059377319) (lf 900812289283219496) (lf 8781596026274342125606) (lf 100617059377319)) (node (lf 96718788214909369626001440) (lf 8043537107742221467678) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 141302814277665) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099734106334) (lf 945863683014803464) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4228243471) (lf 6420178585559972954128) (lf 1126027463345782888) (lf 4228243471)) (node (lf 119860593516682) (lf 6715398561528040243240) (lf 119860593516682) (lf 119860593516682)) (node (lf 1712289) (lf 945844442500841494) (lf 1712289) (lf 1712289)) (node (lf 3522845) (lf 7453286324582622838798) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 40134926082057) (lf 3195179) (lf 1062927584633339918) (lf 40134926082057)) (node (lf 3288702993) (lf 7896026197850478526480) (lf 1126015363751493702) (lf 3288702993)) (node (lf 130306960629957) (lf 8855274917277769089064) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145161) (lf 90170758578212) (lf 16175145161) (lf 16175145161))) (node (node (lf 1466515) (lf 3539285) (lf 1098986071285202966) (lf 1466515)) (node (lf 101717107957927) (lf 7600869289869380583448) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410953392339) (lf 8855401021365870575662) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 141303620337780) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6375596055) (lf 3441021) (lf 9076707901557701165092) (lf 6375596055)) (node (lf 8389107757) (lf 9297978754052024352796) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 9372062984415078187066) (lf 1777753) (lf 1777753)) (node (lf 139105067032763) (lf 639585918575034376) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 97318121824421) (lf 918836583665786938) (lf 1107983372787433522) (lf 97318121824421)) (node (lf 117111747322053) (lf 6863008537417445982238) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087631) (lf 1125988426656464904) (lf 6376087631) (lf 6376087631)) (node (lf 3285391) (lf 8707809033486695284744) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11611021451) (lf 3424565) (lf 9076743918260092289038) (lf 11611021451)) (node (lf 32439284441139) (lf 9371900831738748370960) (lf 8707908148962381332554) (lf 32439284441139)) (node (lf 61029271330831) (lf 9298113868637915480104) (lf 61029271330831) (lf 61029271330831)) (node (lf 1639378441600868396) (lf 1157536166049300518) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 116558702772370) (lf 3195235) (lf 9224281846451064619030) (lf 116558702772370)) (node (lf 3825655861) (lf 9371873814539030609944) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 7600896327959819272246) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982617780) (lf 137449758998598) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1318945) (lf 837748700024881168) (lf 7453286337776762372134) (lf 1318945)) (node (lf 4228309039) (lf 8043699236229295472668) (lf 4228309039) (lf 4228309039)) (node (lf 16711885013) (lf 9372081008709192351820) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658419772) (lf 8781325793804024987656) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959808045) (lf 981897974504865859) (lf 8781695112063214223410) (lf 3959808045)) (node (lf 12101460473106039095304) (lf 9371783745845017919518) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17114587343) (lf 909805198712061966) (lf 17114587343) (lf 17114587343)) (node (lf 3260687) (lf 7453160223793056235534) (lf 3260687) (lf 3260687)))) (node (node (node (lf 43432789811215) (lf 3342663) (lf 882795696984719382) (lf 43432789811215)) (node (lf 11363464596172608782372) (lf 6715326495137909162008) (lf 9224416987425234813010) (lf 11363464596172608782372)) (node (lf 8781650092566125297806) (lf 9298140892434703007788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 107764085956658) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118208171548823) (lf 3309935) (lf 9002758795676143108132) (lf 118208171548823)) (node (lf 12416524441) (lf 7822131141761518780444) (lf 12416524441) (lf 12416524441)) (node (lf 48934106587207) (lf 8043744286519220420662) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783959) (lf 1157554860700041298) (lf 17114783959) (lf 17114783959))) (node (node (lf 1315079681179164676) (lf 900806791725080606) (lf 1044926379994955814) (lf 1315079681179164676)) (node (lf 9371806279240076607646) (lf 9372026939125384740892) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8255135819) (lf 9150666042126304673878) (lf 8255135819) (lf 8255135819)) (node (lf 69826975227967) (lf 8781397851398063046664) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 130304812884133) (lf 6715299469142098378768) (lf 1071967775142821962) (lf 130304812884133)) (node (lf 1663051) (lf 7896161313535881281566) (lf 1663051) (lf 1663051)) (node (lf 1827033) (lf 1157560353694859278) (lf 1827033) (lf 1827033)) (node (lf 3473689) (lf 9002749776382260445198) (lf 3473689) (lf 3473689)))) (node (node (node (lf 26939175854089) (lf 3490125) (lf 9076545764274534137878) (lf 26939175854089)) (node (lf 1499191) (lf 7600815246673852039192) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 7600959373956556062766) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 13153910817) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161576584) (lf 3408249) (lf 1098986072224727076) (lf 7969822190145161576584)) (node (lf 138001394393267) (lf 9297933718055750565916) (lf 138001394393267) (lf 138001394393267)) (node (lf 103367511432038939215151126) (lf 9298086856935755857978) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238745) (lf 1157562559026380908) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100067236446375) (lf 783720897659125804) (lf 9003083055948826001446) (lf 100067236446375)) (node (lf 1564833) (lf 6862963501421172195358) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 137449759055994) (lf 6241820749) (lf 6241820749)) (node (lf 2105473) (lf 1126007668109950984) (lf 2105473) (lf 2105473))) (node (node (lf 91277957943850287122137102) (lf 7822131135164449013776) (lf 1108016363371151470) (lf 91277957943850287122137102)) (node (lf 12249124504285802504266) (lf 7822203205952626606120) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 2023657) (lf 1157552657650221078) (lf 2023657) (lf 2023657)) (node (lf 3522847) (lf 8781451897892126474254) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p39928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ea401c87bb25524eea3ddc00f0012072c3dd8e24a753139c9b8811100fa002402993a9277a4efe86981fb0c0a43f29dec4112777435c9d7c1fb0c0a446a9d4c11100fa01440e581050236003c9c987bb84fe03443e88797103e071a273c09f020a046c00793af09ce156c00381050a924dc4088811b018e003c03e805b0012094c12793ab0f7601641fc939303924ea440f84390f2e1f4406984dd095e4ee686c93b78c0a449a9dac19f072d1eee009800f002200340e58047276a0f8403487bb0f2e207c0e053b596de29945e082d901ff05342a280fea763053407f44e7820a046c9d884e6a7670d3418453b1801e4ebe13f80d10fa21e5c40f81c89c53072c0e044e7800e00e42be81050236003c04081470012093c1368e270392207c3cb87bb0fa201a4069859f09ce4412712c253049e0c8c9c990d7224238a4712830104ce0e5c114823102fd4eb621a91caa75705241a78134a753000403483e5274f1eec487886ea74b4a4c40553a390e2223a9d0c8ad12294e7e034939d8ece21629cdd28110dd4e661f4938110de0b943cb82530fa209fc068539786424e329cac069101a1d9e47b87bc89db1e042d3876689c713b427185daa72709b412753918142001a9c7c7810ecd4e363c1858906ee044c425938b923a1fba9c4c7870d164e1e1bb88e911d6213a9c2c7830f0e18fa9c1c4cb09594e06000810f0fd21e7c43983e8a6ff2474472537d911e22a647b891089cf13c427385610bb622a449488ae914324a4450537b91c64de64948882a6ef242c4685375a58e4b3a9b9c27b02d54dc600881f300024dbe98d8170a6db1e5c9b5c8bf0bf5174641e883f0f521eac42587f106ee17440895369901e1f4e46e87d2a6cf17ac2f18395070215cc0528138a6cb17ac2f180a70ae530862ae9336983f1e3c3c68c211836183460f5363a67a0eba9b0c8ad10b94b5e96b83e88f331e64001535b83e607229a8c4290cf93a6e04780749abf4d4474d878b0f121c9417283990f1e357c33e81e725394cee97788089abf357c2f185f508b64cbc3c587890e4617ac2b88dc9814e4a8a6afd35107323a6c2fe8603265e1e2c3c4872505ca1c8c2a485f10bc615bc2898dc926b64cec277849d111a223c3cb879b1016215c3f3817502e20ec413f82971abe37fc05180ed0232043a6afc78f0f1a357a99dc54926b60b940b6878f0f120e4c1c0933b0cfa081c9afc03b26bb027c003533b873210a41f5933b075e217c0e487a78f4e209a9adc78f0f12079c33e842908aa4cdc0f98dde9b933a6c3c587890e4615bc9a8872505ca1e3c9ac81e703e619f422a8dc8a6b30e6494e53519d361e2c3c4872326a20e7493d856f1d594d463c587890e4a0b94391854926a24a729abc82526ab000c9a9c7a30f414d463c7878903ce07cc33e8db9085211549648ea8a69f0fa496381c8a69b1e9c409534b90260ecc9a4c7a710bd4d1e1ce9334a68b243c3dd5343873210d49645341a60205d297ec28f25fa4bca99fc171267b21744568810a6770ed41d18ea0a66f0e7499b5339a59a0eca6afc6110c26357a99bc4ef266b0ecc24e92cd90ae4a4e487888c90e323dc4384e9b8f161e2474d8722900720840ae879b1005201e3d388069d374b343c587890e4a0b9474d929307323ab298bc78f0f164c5a74dc78b0f121c942f585e3259a3a6c2b85333873a126a948d2ef10393a6e1ce854925224c5425893311d354a461ce82e525214cc620883a6a65f1e2c3c49310a65b0a3c277930ca6570e74350869f04864c2c24d5329915a224a993c8dd11214c9617b930ca6470bdc981532183ea071298fc39d0bf54c7617b92e0a63717ec405890f117d4c6604e8006a62f103c326531589364c4e448879f25e14c461c48381261f0c0c392530d873a1274122930b912622b441c5309813a03b2983c1fd02e94b363c587890ade4b343925305831205ca981c28f25c317ec9708244a603202c3cb883304894bfe3c7878d0bea17c41ea8630a5fb05d497dd28110654be612092f790661e5c4058172a5eb0a3470752f3851e0912978c8c30bf54bbe4858800a5db4bac97085faa5d7096412152e987364afa973d28b10e14b963c6878b099a1ada971c5fb04864b8646192df91ba20da96ec3e725af000c43892d391ee1e62966c549259a4b4c96b52dba51e071a96cc03700ed4b5e74d92d589960e9a969cecf07360fe495f52d18bfe3c1a966c2e5259932be3648caea59f0e6c1f352cd98a623043cd882124f94b0634092c0a5971e343c5826f0d714b2695c83e8a55b17ec21988c5258a0fa2628c78f0f164ab462852c7904a4b164568874a58738a40c48ec8a5831e3c4cb85faa57f4ae41f352bd903e1e5c4058170a577023c1ed52b9a52e21c295bc253256b09fc0ba52b3a53e21ba958c2f704894abe01b808f00ed4ab63c7878b0c7218ec6554c53a4f617ea628cc530c6a3142955c39b0bf54aa6136816aa54f028c00352a584e21ae23c8c15f000620044858790a54700dc00352a1917e4a7e4878856a53b17ec94681c8a53723dc4105299a50a072294bc79b252b23042fd52939dc24a4693e928f8bf64a36410928b91ee2302944c1f5250f49f4942c1752507207c940c90f101549fe0fa8e06a4fb07d40e4527b87320e6c754527983ea3bb293bcee103ea390a24bc39d092d) (ReplayFast.packedGroup 6 0x1f40a3808100220f9c2718a6314ae39941be837926e22aa4384826d06161bca9b8c111017a00149e080529ccb00340078a9902224dc473283230de539963848e649c37386c70c8396a6e3003c0098a630022295c03e800926e202f40628005013e01440298231073e386c70c90e5072e0bec1928a60a6e31c240b581dd1ccb0c24379c2fd14c1138e3848111018e4ec49d7851f0bce17c42a085450a8e14ec27180c316da2f1c5e28bcd06f20df42c187851cca06f430583a526e21a7425e88970f5222c447f85db09ee1bca9b8c74f21fe1a7c5e74e658e1209b418582fd175921b626c827c8f77044405e42a586020a9412944e78c5e1c1a271c111018e4ec4436851f0a8215142a3853b17022f1c5e28bcd063a160c3c281130fde1fc43d487ab1162226427184b887cf4dc408d80c70026003c008807f028e016c004800d09ce0f9c73287ba8ba30c642e847bb80fa0444002805300a2051c02d8a990f764ebc52b8a6306fa04449e0816315514f0624180c50a7a4efe1cf83d4a75f4ec49d780ab0a8a0c645cb53bd873e136a9ddc14d276217c41cb47bb82221eec18993af14ae298c11893bb0652058c60980b303ca06f4325862f0d6d4eee24180c50a7a0e7c1ee860118914ebe9d880ab015a15142a38b97178a2f3416485830d4620fe08982630fe2240c41f4a9980b6052454c81349ccb0af41bd838327720c0c53d83131572295c16c82d314ba174452f4a99951e041454c4c1382c60ca413e43e789ce044408d80c7001e004403f814700b600241f3837b07064ee41818a7b1572295c16c80bc95730c4c15e82db05be0b545b38b690ba308fc19b85d104bd0f9e1f384e726e2044408d80c70026003c008807d00b600240068c1300b2014401c93af06f22ae405f80bd04fa136426690e521ee43e417b855b151e29849c0834d00c24e4a55cc37f06fa044406393b10bbe15042a2813701862db455c81b7020a39929d7c11127724ebc05f8a63276b0e7c29e848307a94ebe9dc8111276215042a280c31572041446883231759304e02d8c1306f20df41bf93af017e02f413e84d921ca434c17b8a8f14ae18040de53afa762177c2a2813715522db2609d3b910da295c1188aa9837a2a0e30081b690db05349d885f10a8215140618b6d065208c41cb47bba77223441928a8287cf139c9b881110026003c008800d07ce21b4088807d00a200e402c81110236031c02d87bb182604145548a99157202fc531853d09060e7c62483dd034a295a55cc0b9276214ec25585df0bce15142b88bc895330dfc02d813706b2177c2db85c127622a640308ab895534ee49d787bb155202fc531853d09060e7c62481a507b92aa613b814d27622aa42f893b4a773052409a4c13818e1eec13b811b00b6234454793af018e1eec13b88d106fa304c0d28e65017e298c29e848326db0e7c1ee4e65818e02e49d8853b0956177c2f385450ae20e945e38bad178a2f241a584930c0e2e848c3829123d9304e0dd8aa90c4e298a554c0b9276214ec25585df0bce15142b883a5178e2f145e4849322992a3e1bf805b026e0d3c1ac85df0b824ec45548061151d234618188d1026a2a0e53080ff175929ee5b582df14c123460a4814d14c10f9e73283df03ae07840ee84e726e2044408d8013001e004403f814700b600341f3804710da031c0888a7b020a0c4c9dc87bb04f6058c9dd93bf070223445418c49277a0cd4609919326da05fa541c3a709ae02e42658a8314ae4ea62db857091a31d4c2ee858f026e2dda1f3c11107ce21b613980bd05be05a21f3c07d0222014c1fc800d00b600440078013018e046c27381dd14f604141898e6503ae07840e5807f0102051c00087bb04f6058c9df833507024ea49e087830b124e3408987ef0fea0f9c3d487b110da21bc43a88e512461e4c3cb87a30e86232446887d1104a03440e28641058a07ec30d868aa753165c3a94c13a776031c60993c1271a0a0c9d48b68a7832a1c07f8c2aa77f4eec09a839714ae17c49d853bb8292053452b53a98b6e04da732c1d703ba139c9b881110236031c009800f0022016c0068a7b000e00e49dd939927521eec732816302fe0d649d753a9a7521eec7328163277b0d549d74c4985ee44ea609cc4918260a0c9c64e6585ee39947318396a7770bdc89f4a7ba77229ec1bd838d04e604d405e82df16d54ee618193ab06f61eec0b193af96da03fc52b53a984e60b5405e4c1b86960c0a53dc7bb02c629ec07f8c1aa73309cc0d081688f7702f43dd80c2a7272e2c07f8a5a89cf027c273536d86b61c92949d2930fa14b1e3f48e2991ba208a273c4e70222046c0078001258e38a403093989c53003c03e80011c5209fc06887d10f2e207c437936d03960712714c07d0002094c172810f0fd21e7c41188731c524db602c83f907cd38a61728e28a58f4dc400492c7000e00e486b93af09ce046c0078001272609fc068936d0fa14e4e12982e5021e1fa43cf882303914b1e273811b001e4e4c13f80d10fa21e5c3f2810f05ca09b412844e7813e139a3ddc5412761139e3dd855b09ce15249b88009258e4efc00481fb27064ee2963c11b0222041427380610f76003c03e8001272609fc06887d10f2e207c43781c707ca072c1fc8058a55309b405e4e2587ca4b1c0e347bb89ce04149b8811b0012)) (q (ReplayFast.packedGroup 6 0x4d0253dc1c514eb20843cd88c1255529c60e5838294cb1e242df85f894c70d3c09d4a5f8c561c1a52ec23102c606da52cca59062a0c4457f4a5995f60c7c599492789064efa09ac135022523461c085e3027521fe2bb882d8bb62a4425e47d18072001a351c5db0d461d8a38ec5db271e1a8e53b88ae8d371ea441e82628927018402f8a5a86bf11f42d9849306be17e41f585d18a7a0e9a2ccc78f09121a6a271c78f0d35124e2c5858d074d1006533805d15250f9e4258376870717ec94681c486db1a04332435f88fa116a1a9c1dd072d0c5e18b806100be2e2a18bcbc300ba31fa15fca7f06ed0af615a860705610a563d988ba84bf081c302820c83ef1eac48041358bb61fbc48e88b081a330641a38bf680ff051c040807f0022003c08d83e701a2016c063837b277207dc52b82e114e2002416c8a5d05a6297c3c2825f02121f943cb87d101a6149453d8a4907060af414a81350d4629a4058824f0605097e19b825e852b051c040807f0022003c08d83e701a2016c063837b277207dc52b82e114e20b6452e8a49057a0c5c1878a590212013c3f28a650f2e010c3e880d30a4a0a5453486a30afe138a14ac0b1000d07de15e800905b60b7c16a82e3159a2da45b38b7b016e2dcc351852b026a0c5c1878b630212013c3f28b6f0f2e15fc3e884e301a504d63c28263107a1ea442588ff06ee0a5437a40d181a216641c0837d0236003c0068009028e020403f801100260f9c0fb81351492298c52b80bb14d20afc52c835314ca0d7c2bf88d114de1224316869b0c6620b21afc07d06a60034004800f0026051c040807f0022046c1f381f7026a29242cc80d1057e015401c8117017629a4532857f14b2031c1b68311063e29840848a7306a20d343f28a7527261e5c03087d114ce034c2d3849314da16cc38f857486a7046c007800d0012051c040807f0022004c1f381f7026a292406880af0e390afe057882a81a300340048147010201fc008800f0026046c1f381f7026a298c063859914ba0d4c9c9806114ce0e041be8a4914ae01f40688a59057e174453742bf8c5a05ac0de40d18236003c09a800d0012051c040807f0022004c1f381f710fe29a453180c70b320d4c9c9806114ce11f41c08a490296045c0278a650afe100415f82e5124e29d41af878104fe03443e887970fca042c2d0849314d614dc2dc85f88927148424985db09722a464588a8f923a225a493c47d07020cd41ab85bf14be17e412f85430f0a29c215fc33514c204241a583510fca297c53a8797057e1e043e8837701a6214429085a7116f1ec445b85da86a70d341a98a60880315fc2cc8335026a00340048147010201fc008800f0026046c1f381f7018e0db41878a6102120d2c1a8834d0fca297c53a93930f2e01843e880d30a42169c36485db115e22c43da87a9124e21e43b184010abe4e0243fc11b001e00340048147010201fc008801307ce07dc09a8a49016220ae021800686a70cd41a9835b14be29d43c0825e8b834444278912a8b33046c007800d0012051c040807f0022004c1f381f7026a29242e0832b0296295c02d80af017629a443f8a5910560e5c11c8a6f0b32234438e8a6491a315fc31c882c8e3b01140034599801a003c00980c70022295c524832b02960e5c1159393047229bc00480bb10fe296453480af06220c7c530810914e61f942cc87970fa2034c06884dd11a209c4136874f09561c7c38e8a6d14ea124c32d86c9224e2a36301912a90571e2c3c6878f14e629c45378581063e1a7c2958637097a075444c8903105521fe195823102c6013c1d38e1a8b83046c007800d0012051c040807f0022004c1f381f7026a292408a85c0905b0754202882d117221fa2e0c14700fe003c08d83e7001a00240408011002607dc09a8a5d0b8229240a58a6314ae031c03e8397046208e41158a5914de4e4c0308a670ba32a340a581170ba12a363c383170b3616fc2dc8a7514d60d1c32d8a8d01a21f443cb87e5037e0422546c2bf0d922a2e1bb938f14ff212453bc929124d174623e8a5d0bf2147c29b85430a7a29ac53880c114d20b2400280a10d46138c02a857714da0fac2b845c180121dfc3c4878b0f1a29d45398a7106361a841648263107a1ea44258377067a0d0c08480d10fca13de48787d0826b00340048147010201fc008800f0026046c1f381f7018e016c0a48135026e0d541ac835d151e0cd42ef85e10b8217445468a9d0f02097c5458a9109ee29dc0308a7e95232a440308aae972f189c0de4b81a25a156c89044f7817602bc00684f71573189c1ee44f7800e01141d3425f861e0afc11f837709ee097a54fc91d10792a7654e8061157d2a36546806115452a2e5458061153d17465258061149d07de063805b029a4ec428f85df0be215042a285470a7604dc5b68bc7178a2f3456c8785016a2e5c35182c903ee138c2bf858117822f3c1998397066a013c5c0831704c60ddc27bc83d123a212a271c785097a225c3d488b111fe176c27b86f483ef08c41158b8127260c5c131883d0f52212c0fb837687cf046c063800f002201fc0a3805b00120f9c38484e3057a0dec1c193b91572295c16c82d314ba297c2e8830914f52ae61c1837b05be2ae41848b6a9533150c38247e7821e223c379c8f70fcd138e006800f018e2a6408d80130012) (q (ReplayFast.packedGroup 6 0x1e2c3c48ced0f1a33ac66e869f0f1e33a43cf8ccb0c1a07bc2fa85eb071e218c666842700724f1477c863718aa01340278a231642366c16682c9183232cc9ae8c1290c718d474c479f8bea17c43cf800d10c6225c1d383d4912f17d43cf800d0be20f6c30587890f1e33a44318ccd08e21e2c67686350b0a1e34675877f072a0e4c202887910fa1ea43d688e512421a341b582270e8a288c350809b196602cc95148638f3e00342fa85f110c6225c1cf92ff07b9225e3c4878f19d21e3467588631832183c166878b19da1dfc66e869f0a56160444b48638f3e00340f7878d0f1617d42f88393071e218c9d78ef92782182c1ee81bd073e09ec35f53c190c607bc9d78ef927824f163c6878b0d6d4f060f78863275e17d42f5839f084e00e43c4878d19d61e2c676877f2782001c05980b119662c841648e64a75f07bc3c4878d19d61e2c67685f50bd61a7c3508cdd19660e7c21380b30fa1218e3cf800d03de1e243c68ceb0f1e33a43c58ced0bea17c42f58637275e31540268a2310c6109c1ee8039009e182c5908d9b19ba4f0467286a119664f0e0598006a7831e243c68ceb0a662a9c056800699cb1e2c3c48ced0b121e3c6748479044e051c3c68ceb0efe0e546724d9b8f161e2467685890f1e33a423c8227028e1e34675877f072a1a7c2958ce58df224043d587c9116602242ed812300b623445d548638f121e2c67693af0f1a33ac3bf839f19ba1a7c295858110c6182c44bc6f911fe1ea444b84bc90c71e7c00685f50be20f6a3cfc1ef0f121e34675878f19d21e2c67685f50be20e4c1c7879f0c16183c60c88631b2a0f740de86370c6a31546668163073e32cc35f86a11b35218e3c4878f19d21e34675879f0c1e30640148a2300562a9c67288630f121e3c67484790f1a33ac29993bf828a0234673c7c90f561f7407a412b818e1e2c3c48ced0efe178c1ca83810b120c842ed8377025604e45d5479f8f121e3c674878b19da339c31b863518aa3334026804f14462c840a382270b120c8474f879f0f8d4ebe3c4878f19d21e2c6768635199a18dc62a878d19d617c41c782cf19ca2a9c9d8809d17ed3a7e0268a231057051c4154ce783de365477483cd1d31339616682cf183200ac5534863844a089c60c8029144520ae23c808c83df1e243c68ceb0f1e1e2c2f885eb0c9a07bc415852b0a5e14cc66e8ccb154e0e7c26d80b90d7120ae0f7878f0f16193441586330f121e346758ced0efe17c42f585e31d3e1a7434f86a119ba32cc26d80b90176103c1cf8aa71642332c2c4832110c61ea448d87430ae2339c2ae855f1d89218e3c4878f19d211d43c68ceb059e05143bf85f10bc61f6c43188ff01e20ef437b80c709f21b0428b8ce49d3f18cc3c4878b19da1dfc74f8b212727050c2c4832126e31d1449187b10fea044a74fc78f0f161934327882b0c661e243c68ceb19d21dfc74f86f912021eac473804d14464d2611384790d194cee18d87449d3f0b3c1648aa7016a32ca732c3210b121be43a288ff124f247448d490d81722a9a0f7c77f0f161e24676878d19d620ac24881ef18320b34493890c9aeb013451149278d3e14ac2c086f909762a3c47f490d83de1e3c3c5864d10561e2466e890d09963a52486c78919ba1e346758c19059a1e2c676878f0be217fc318839f124e003448682550d421ae474f490d8f1233743c68ceb0f1633b46598ea11aea4b9405c80bb1d3e2a9c59086ed01ea1624190890c83df4b940f74797a67605ca0f7c7890f1a33ac7328ccb0a5e1e3c0c0878b0c9e20ac676838f03de32cc60980a704a60b943cb869f19ba132c05c80bb154e2c8474a878b0f1233b419085890f1a33ac16781450f1e193c1c7860114ba0034787c0f5121b1f6c3cfc7a90fde044a3cbceef0c0217fc7288f0d1abe3c3c0b9880b101e1e5c3cf890d11f21c6436892ab8a9231be26e84ae83df1e243c68ceb199614bc3c78ce908ea1e2c415863319da1dfc1c983810d420b2477786f90c0217f44808e511e061eac473868d03de08246374e658c4e1e243c7878b0c9e1934955882b0f1a33ac676838f1dde1a846598e6518254aae3c6878b0bea17c435b839f251b189c1e9482b8f121e34675878f19d21e2c2fa85f10c161834665882b0c9a1adc5e2c39f07a520ae3c4878f19d21e34675860d1996182c2fa85f107b64a343c4878d19d61e2c3c78ce90c1e30641c7864f18262f143068ccb0056028441580bca51b2f14732c0a70f1e1e2c327864d17ef011c0034bc58f1e1e2c5e28bf70c9e193421187890f1e33a43c68ceb0c1a332c3078c190c1617d42f885eb09b60f74015809f009e02fa70dc7b30fc52fde5e287890f1e33a43c68ceb0c1a332c3078c190c661e2c676877f071e193c3268c1319661a8418d8bf7073e337429585810e8a247c3d5889909792fde3c4878d19d61e3c674860d1996183c60c860b0bea17c42f584db07ba00ac5e7c04f01892f163c4878f19d21e34675860d1996182c2fa85f1178a0f4a5e6c16303712f163c7878b0c9a1e24674878d19d61834665839f0d6d2f0e13d86b89783027409c4b8b87120e046af830696f70e6c1f24b6f9dee07d47234b679d8610cc7854b6385f24c3257fc78f0f161932557c49d1123000c44888dd0f391ede48587b6953b4c6c0ba4a9190264d241d84a7f851a) (ReplayFast.packedGroup 6 0x7541108601099a049c3c7878b0be2178c1c783810a260acc0958bc314ba2a9c3268c58978703dc04e80e8954f1e3c3c6878917a5219e09381d504422bfc55380b310ce28cc74c4ab79d663b7c2778efa844308842f885f507aa1e3c3c6878907260e3c6c68e851d2a0eec6978d310c1e30b46178aa6844317c42fa83d50f1e1e343c5863117860882519c78f0f161e245198ab71ad932de17c824299131e343c592a496c715745b14c599cde3bec1c78381199930be13d81bc98331e343c580b7016a1afa5e9cbd30c6a35ac3638d6297a71e343c587891ade1b1c6b24b418f1a1e2c35c80bb0d6d2ade31c8c6294671e3c3c48a3295071e3c3c686310f1235ac5648c4d1a5e184c00f8d9294bb39ec97a8e54946718d431d8c6091cf1e343c580b1015e1afa110c393071e2a0a0eac4d9074d049e3c4878b1a7e075457f878f1a76049c31b886318b1049e0ea8aff0f1a1e2469e878b1a7e0e3c1c48127044209f46658ef88443088457f87890be2178c2ff92e51d66144c77d8edf09de34da44bc38f071221b2093caff0f1a1e2c52e812682530f341d1412783aa2bfc1ca8129024e028c155800710c600dc41f88d101ca02d41274127824e1cee01b935c82532bfc6ca81d51c561e241c9838f112d049e110860b0f1e1e2469d85f507260e5404d8a33044e1dfc23c868d11d21eb445a884f11ce1eac4808aff1ba635e43c68d3d0f1634fc2f1838f07120e0470193bb027a2adc5e98533059e04a409386f90bb61cec1bb4a5d801a29749528ef8912f06dc7238187185d098e3d987ce844307541108aff10c508860ea8aff0f121e3469e878b1a7e1e3c69d8393071e316431b8ee90c1a183c6918c2f037a0034014878f0f1234ec519847915fe1e2c69f8c590c6e35e418f82210efe015452e808d00721f1c44b87a912361cfa0eac1d504c6059a414c3ab0d374a842fd42638d3609ec131469b83961e343c48d3d0f1e34ec0ea8c2f0c1e2bfc4dd878b1a7e1a6c4148ee90e5e3bd43c587890e4a17ec172879b91821e6c41081c690531e243c68d3d0f1634fc34d869f1a6a098c3c78d3b03aa30bc11282cd15fe0e4c1c783810c0217f42ff820919122dbc39c826d01760acc5a0812b02860cfc9c6469b8f1a1e2469e878f1a760754617860f1dde18042fe8c1884c705a40eac1510f121e3469e878b1a7e1e3c69d877f04c6348c29784750c1a075462c8163196e1a8418d82c90df21a6c47f41d5844218dc18f81d50d1a4dfc414426382a21e243c58d3f0f1e34ec131800d005228cc0a3822708f202343e387a9105233ac65b816318b218dc18f81d499d71e24131802b156e00a4519878d1a7a1e2c69f86a119d5098e3c4878d1a7a1e2c69f82630d421a7c65b8d3502c602ec41fc5f5072a0e4c02c8057006e026a131c1510f1a1e2469e878b1a7e17d41ca839304c628cc04d803719da2d0402b85890642058c65b82c9028620fa676caff0f121e2c69f878f1a76012462c863726e63be2131caff0f121e2c69f878f1a76098c0b18c590c6e09ec77c42638f1e1e2469d8479044e051c0a8878d1a7a1e2c69f877f196e0c6c1648263107a1ea43e3884b01120ddc02d8789072a23440908bd299d71e343c48d3d0a660b243c58d3f06361e3c69d8479044e051c0a8877f0bc60e541c08263107a1ea43e387db10960224078837700b6031c093813d17a533961318a9f0fb5333672382b3051e04aa665c6a1196d32ce45e85fa98ab17ec97383e498333c0c3c483930702082472881f519112a9e3c6878b0d7129763c687891a7a1e2c69f86a10d3e32dc69a80bb01722d0455b81430b120c840898533059e03d4511c7ef123a1f6a486c7ad11d1225e38487890f1634fc2f585e307120e04184857519f21c3c69c4867800e218c0b1803f0061218e1c9838903c91e7e37c83c3120a07be475886682571e243c78ce90f3e332c23a878d19d618343c58ced1446315431b877f04421a3447487ad116a213c47387ab0fba24340f78ef90d4232cc44b8aa7059e0514431852f017603c40958b2094471e243c78ce90f1a33ac3cf8ccb0c1a07bc3c58ced07260e2460c86a11966288c66686351dd207943c7878d02c618c2511c7890f1a33ac44b8aa7059e05143cf8ccb0a5e1e3c674847514ba013c0268b211446089c74f87c90f961eac3d687dd109e22d409580f290371ecc40d4c198f12225c553890d0f1e33a40f7878b19da3be431a8ccd1b3629763c48897154e1e7c665801b1ae9225e43187890f1a33ac52e8897017202dc6598b210592339244bc8630f121e34675878b112e33b252ec90d10c61e243c78ce90f1a33ac0f7878b19da315431b8ef9112f1a8444b490d90c61e243c78ce90f1a33ac3cf8ccb0c1a11d43c58ced0efe1a7435c890d18aa088431b831f0d1a23943d4891b0e8a162405d8b20921b30643c6878b0f1e1e7c35c86010c621a744318789071e2974006890d1b371e243c78ce90f1a33ac3cf8ccb0c1a14bc23a877f059e1be448087ab19ca05143e48b210092288c113808c99cb1e243c78ce90f1a33ac3cf8ccb0c1a14bc3c58ced0efe39946728635144601346664c198d3a218c3c4878f19d21e34675879f1996183429781ef0f1633b477486370c6a3154666804d009e288c5908ce5059e0b245538897817232ca431c79f074a)))) (q (q (ReplayFast.packedGroup 6 0x2323dac78f0f1217d41ca8393071e00340de809b189a006452240dd8c020212059c0850c0202cc2fa87b50be20f6c41f80b301b200b406e808f112e2f0405987890f1e06645f980850bea17ac2f18167007e01240268b5f0c0a11841f985710206359a41fc0b30f6a17d42f883d2863f051478740dd8f121e3c0598c4d03322fcc3c68d6b01b22b2406e831f1b291ed606c803315050c7e3038084825b1e2c3c4878f1ada16242c08b5f0176355a06ec7890f1e06645f9878d1ad6036456482cf0a6605143c58d6d0efe0e241c080c7013a03c400387dd0f560c0c4268d1b062a0cec1bb8223043a291401f8c6081671e243c7819917e602143c68d6b01b22b241678533028a1e2c6b6877f071e35ec6098c61063e02cc063809d01e203943ee81770f5632b44268345042a0dda059c7890f1e0e3c6bd8c1318c202141c4827d034618040cc8bf301b22b243c58d6d15fe02cc6ab858101ba2e2c3da40b38f161e243c78d6d18c20c7c0cc8bf301b22b240a2878d1ad602cc05d800716be20fc020858902260e7c52287ef1a5e087c48e812c9b2b0e3c1c082b5025603247058dff0dd6383a6bdc7890f1e06645f9878d1ad6036456482cf0a6605143c58d6d0efe0e3c1c0869d04f6365444b8def019204ac15a86c10dea23fc3d48b411af5225e3c6878b112e1ada6cac2210f121e343c78d6b01b22b241678533028a1e2c6b680c7013a03c400387db008a1ea46bdcb5f0b1236525e0c78d0f16132435b4b8b8f121e3c0428389070205dc65681bf0606346a57fc7890f1e17d42f883dd1a4634ba511c37701e6213444ec9030fb921762f183950702028c09c41998f460664003484b96be162469b8a2301e1211642683768f470e5401b88d08333178c1ca83811781021e1838d1a810b021498c878f0f161e241ca8393070200dc3d1820711a232b45f9805d148a010401f81270caa28cc0438e46810b1e243c780d9159202140cc87a3000e1e3c3c485e3072a0e3c1c0809f02720ac45f987b5819204aa3d8c38f0712027c13e47a38f161e243c78d6d0bd6178c1c48381006e00e46d58d5f061215d46f08d1b0e1e359a0ccc0850f121e3c2f183950702016c09e811b17e5021e3c7878907260e0402d8086810b379c3c7878907260e040428da3010f081c3d840859bce37cc06c808503ce066402d87890f1a1e3c6b580d915920b3c299814513ae003404780f3148a00b401787dd03020ed43d581710f92204404387a308da21741d7419987020e4c10485fd033102166f387890f1e03646568085033217f493f408580b61e243c6878f1ad6036456482cf0a660514006808f01e629143ee82190f561f2404247b183e632b2292c7dd12061f220ccc5f50be20e4c1c781bb07b62a0a070c7b1113903763c4878d0f1e35ac06c8ac9059e14cc0a2878b1ada382c078869f0d421f6c6ab8cb90f5202ec3f78d3716bd03660cc80d9018e1e3c3c4878b1ada1e346b5877f0bea17ac1ca8007006e00e442588d116be2fcc0a18589064234dc3f887f50f561ec444c892301ba2bfc3da87450256088431980e1084e358c26c8525097a355a06ec78b0f121e3c6b6878d1ad61a7c3508d57017232e206cc0c70f1e1e243c58d6d0f1a35ac3bf80d90152037406d80a3014a2fcc5af8d6302561b9c29286c7058a0d047718e7b020604049958d1b0dea2e2c484829d0f66211260cc1fb1c952bfe1a087890f1a1e3c6b582c50f1635b419085890efe17ac2f183890702040c0808d671a3615d418187091abe08f43a082991232210649488408f6b1e2c3c4878f1ada0c842c4839511a22fcc063878d1ad61dfc2f585e307120e046ed8103020204846b38d1b0aea0c0c3848d5f047a1d04728891905561ed40958841058a0a620ccc393071e0e241c081992775212e3c587890f1e35b43c6884b1ad506660cc8007072a1e2c3c4878f1ada1e346b5877f0bd6178c1c080a1015a02ac05481391aae32e435f8b5f17e6160434f831b1af634dc3fa81030f62359c49185730e121d020ccc3950f161e243c78d6d0f1a35ac2f18381006e04f45f9819916be212e05b8c19008a010c6ab81270caa318434f88158c763be20ccc141006e00343c587890f1e35b43c68d6b0efe0e4c1c483810b120c8469b87ef0f5220544258aff18c2366c62682cd043a0ddc1a28341067632b40958d1b040e306c0b682470332054c65c4d9b8f121e343c78d6b005600946978a45043e04b257fc78b0f121e3c6b68589028234dc3f787a90f8e00dc006839307120e0401f8047148a049c239808d0432088c6568c4d040e068c57f81e4825b1e3c3c4878b1ada162423b877f0a5e050c45885db0b52358c42587c7064217c41c7808d0112003400d812d15920ddc9d882c501c204aa6cac7ef1a6d364e07a89071b1b22e43f04d7984361a326bad2791c8934f671d81f51d6d34ee01d80069a734f0c0b44d378642044a69ac0a1095534c6350933a9a47363474283bb1d2933e63d881450fc203d2676c78f0f16193a675c7f9115d33362ed87cb8fba240c45947ad8f5a1f2a665c8e30ff324a43fc4c898be2178c050809d0a291e4e3c9880098b31b44617c833185b243c47a422184424f125e9c2fb25c12a9e0d181688f271e4c659479d8f3a000a433c291025508860ea85f50be2219c1e985ff1912) (q (ReplayFast.packedGroup 6 0x17fc3be47cd8a6e16e423e85f88f97050423380630f63176c675812e8227051c2c381128f47050c18e81128d73028426684ac8cab0b3c29981af8bb61f2c0784093812606bc0184025804a00dc3c5878907120e04003809f0606348439287ee8ba707c49c443c3952205ca166c147059e14cc673808a835b376c6e786eb1bbd067698d81728093231c2fd40258f161e241ca85e307021f8c02485f507260e54012809b0f161e242f8819d0072066400383d5013a20f469986011a4506763c5878900922d842fa8393072a009404d8a470bd6178c22d8d4f00be37040818d690aea36e42198d5f1bae18146d54199882200e402940a98f9e215443540498f161e2402480a917ea066400340a9872a2342024c78b0f1201241ca85e307021f8c042878b0f121e346b78d330c1a02a404e8c890142027c57f85ff109501263c58789072a178c1c0813b17ea066400380a900922b2a0ccc7890f1617d41c98395004a026c52380850f1e178c01c8043008a116c63186551a7e353c31c819880931e243c585f507260e54012809b148e021411384790f1a35bc29985f107aa0b3c9df8019189e03bc1c085e302762fd4058809d1912028404f883d2662212c373817708b6246a012c78b0f121e346b78085001a0094306860f1a66313c1e1802b00522b2c52382cf0a66009e23c93be804b00941e185d30f121e2c0138a47028e003402488b90f9a0232024c7890f16009c52380250f46174c1e1800d0f1a35bc042877f103223b4345865710c605b40d68c4f059a066a013c0250f460f341e1800d0d721e2c3c4878d1ade00a40138c4f15960b340a28533146629146ac8a8318c6012401f8b61000e23a407a83190fc232ec45c87b1103205440ce4a838f121e2c69f80850f1e072c31c86551d3129163c4878b146634fc3c68d6f0a661ae42f885eb09b60284003803d007e2d846318587112d28ce3c587890f1a35bc29986b90be217ac020804d0096001c6318b61063a23a46ac80a109b523a62c1831e8ba700343c587890f1a35bc04285d30b9e11e42388a471a7e00a4013804d0096313c5658c6316c20b3444bc31d063d1e8e01283c3010a1e2c3c4877f0bea17c42f18dcf07a63abc51987a30d1611ac2388d4f1a7e104422d47a3801a1e2c3c488e911d61e8c56580f715fd1e8e3ef89051aee3abc3c587890f1a35bc3bf85f10bc60b3c29986f701e61b0427c80c70f450f0e042878b0f1208941138c4f0052291a012c78b0f1200941e1889694671e2c3c485f50bc6195c21e84611a9d218e2fa85e307260e0452243c3878600923f1c13b17e90f0e042878b0f1234cc23a800d0f1a35bc29780c7028a0b3c07987e310aa21ac1e140258f161e24699800d072a178c1c0813d17ea00945658863150637fa431c0250f1e1e3431881ad146600bc431800694671e2c3c485e307020e5409e883d17e9218e2fa83930f1e1e2c3c485e30702010401f80391a7e33b422d8207146632c433e8b6e804b1e2c3c485e307020e5409e8bf5028202146998475001a1e3c3c6877f15fe18c40d681b3004a291c1138b3501161f3445c88ed10c618cc9a448639b4e1e2c3c4886318c607446e94b358f161e241c9838100ba081c658483d8f1a1e241c783810142027c64482b10dce20f257fc78b0f12178c1c08395027a2fd46e7811b1bfd2a0e0a0878b0f121e346b7852f010a18343bf85f10bc60b3c0658d650a361b046c986f6948b1184107891b8f161e246a78085196219743c587891a9e1e3c658867d00c2375a47fc8ed11cf22e43e6483f844e11e404447a38a3635923cfc4750c1a14bc3cf46b9a5ca1e2c3c4878d0bd6178c35c8b4100721e8c5b08571107d225e07b8aca909b13641d2484b823220f404e80e68d731ae49e186b6907f35a40818bf4907b1e2c3c4878d1ade17c42f1838f0702145c15a8d6502561b1c0678e0e902b16249b847f591721fd23dac7b516b62cd40838aea8f6b1ed45df81031a291ffe13882508fdf0bf417b8e7c8f671ecc3ff47dda70e1a323ddc0850f1a1e2468f860f18451ed6082810117dd1ea63c487a9161d1eae17e81c68f531e24653810518f90c1e17e8c7c857b3914778828f1cd90886096817e8333017c6e9412d871e0e0415e40dd848e0c1a06cc0a7000d02ce1908589010f050c08940858f161e243c78d6d0f1a35ac06c8ac9028a14cc1678085109602143c587890f1e35b43c68d6b016632e435080dd000e02744738e0a810b1e2c3c4878f1ada1e346b580b319721a840cc8bf301b22b2416785330efe0e3c1c080c7019204ac04282b50d821bd447f87a90fde04b40438b5e825b05142c48d36810f1e243c6878f1ad6036456482cf0a661dfc3c58d6d016632e435080c703322fcc064812b071e0e0404282b50d821bd447f87a9123620f418d838904c2037400380b11aae16043a0870905f6021a06ec78b0f121e3c6b6878d1ad602cc65c86a1008601146308655024e088440a40858f1e1e2406c8ac903322fcc0658d63018e1e2c6b6878d1ad602cc65c86a1010a17c42f186070a2e029c00387bb16be010c0228c610caa4b9440a81268167037405987890f1a1e3c6b580d915920b3c29981450f1635b404f826d025a001c01b87b501ea1f6c3ee87a90f561fbc3e48d3716be010c01e804518c22914093821f08e6) (ReplayFast.packedGroup 6 0x3384307860d078532ee1cc8dab1bbe37843c7878d071e0e241c083051b5e0acc14782f9198a331c095860f0c1a1b0c1e14cb98572329e02192a698ff09fc54e4c6d9c96381c73b82f918d70a349704c619e1607d472c4c558eae199a629c4f905223342519c78d0f1228ca628c78f0f1a3244647860d18fd307e75b8e071cee13e417c82911981219e7768dff1cda1d5c4334bd99a92196c6a24a3394662f6436286c318d52f663c4878d146604ac3638ca497834d5c0e448d7921e235a5b3ccc5198e183c6054b0b9e0e07d472a4a75a69605d2523cf0d1dc62f0475048d19ab61c346ae47a989ba0eca213ce471df60a3c73743e58e221c3c01241ad835a17ac2f1857507120e04184878b084e0f9476c82fd11a23b245238ced0f51291e7678393070208240bc860718da1eea468cecf07260e0430085ff0412234476b485d8abe4b3a1f2c3e507362172468c7570f510f961cd84270f1e1e2c4688eff0c9a193c1fc81cb038a2094456887516ce0f92468c42707120e0418488d103922094456887507361e3c3c585f50bc611645b38cff19fa18d41f248d1884e17ac2f185751e161e343c485f50be2178c1c9838108b22d9c46886811dea18042ff82091e26324464a8c8d0d861b140838c8b18ce2e34071851a91a30e6c3c7878b0cca291c6a688d70c76243c40f81c4884f49ec213885d1db1109e5fa927b084e217617e929c884f4a742fe87ef14e24ae4213855b1dce029c3cdc043000d109e21383f9259d109e3cd8ea4835b079c1c4838106121e3c3c581ad10ba0e6c213864d0c9e0fe402792b9161521762f585e30aea3b6476782fd03ea339c71f8c6111a1109e0d685eb0bc615d41c48381061217d442e842705fa29d4673845911a129d63c7878b1dee32ec62b8d0f0c6e344a468c78b0f1233ec680870b19fd21760e5842705fa29d2213c1ad03ce0e241c0830900861e3c6f08f0b1dfe07d472c860118c2001c77a8b6700f61a0442e87ef19f906b60f3838907020c243c7878b0f1217d42f88393071e17f4302867d24f610a40d6864d0c9e308c0f083f907a606e462a8ed91d9238fc96182fd183d06b60f3878f0f1219f42148bf50c0617f41c4838106121e343c585f50bd606b4468842717b23b647648ed71d523b2c17e8c211d8a2f04768872f0dd634725ecc5fd24f6079c3c787890cfa10a41c4838106122fd40d68d2111a317ac2f185750bea17c43cd83d311a23a946288e8b17b229d2628c78b024e33dc3858cf497b31e3c3c6855f1a1e344467886390c1a3ba2468c2fd1d491e6e02185f50be20e8c95d8054835b072c46883f90f36079c3c78789035a19f2468c1cb24f6234496d4a7594ea071a468c1e70f1e1e2433e842924f617ec45f890f10ae0bf493d8ec3075e0ed41d18ea48f371e6c62941ad885249ec2fd88c5115a21d41f282fd1db1010e01c80431abe1e243c5872505ca0e4c0d6805b07022f6410688d10f1e1e3468d8ecf1c7e07ec30081c91d9249ec754881f087a243c6478c9110ae18341d747a98f120094653870f18f9010e01c878f0f16010c327838907020c241c981ad00b62f6410688d11a363b3c76c8ecb03f61ea417e8c51008a31c2021c1ad00b6010c01c8d1a808700e41c4838106120e4c0d6805b17b208344688ecf00861ea25ecc1ad00b600e45fa48d1835a016c1ef8bf51a460e6c3c5878911a21c9439182e50a922f641f48875115a20940e481fb26863ada5ecc439086a3ada468c39300b60e0410683df0bd6178c1c483090aea2f644688c7319f607ec65d48d187be17ac2f18575072a016c468843919762edc0318c7497b30f7c2f585e30aea0e5402d88d1197207ec21c8bd9020e32320d6c037035931862fa85e30c0a11620d6c1ad18c2348e1ef80371a3534861fc8c549a3717d42f18bf508bd06b601b81ac8f533b6417e85eb0bc615d43c587a90eae3b5c3038e3f03ea33b663a870b18f51ea63c480850f5219746804c89921e094c40592b4835b06b4630c0391b8106b601b81ac98bf068c0b34c5b98ae1c3462f41ad8f1e1e2c644864f07be1e343c4838907022fd46eb8dd318c2357c3928dab060618043038dcf1b721a042198d4b18b606b40e892cb1b4d31861ef8bf518c132263c7878d0f161e241c983890702322401b80471bae19340f28dd319da357c3928dab0606180430392cb1b9e36e40d686810866352a676c03719120f7c630c5eb0bc60e241c083090aea378463082fd0abe33ea675d375038d2c2e1ef85eb0bc615d41cd92cf07ca32ec5858ce78cbe19740424b0b8f1e1ea432c8c77020a2c2a65dc55f1e1532e617e8f0a995f0e6c95c4c8983961e3c3c4867d03ce29ea636c7571dad285e6318a0300c6285a631c05f00c22e42630cdd7086636e25ecc78f0f122f745ec865b1719308e3c7878b084619325fac5f50bc6116c59a4b8b862e289a5adc11b00d2000c96987bc96830e6c9a74b358f1e1e241c983810cfa18141034aff82860b2c07a4a918036087c9df4a838f0e0894308868c948f19941f292c511bd29162da877c946731b46578ca092370a3c17c817511d34a0c0e142a7854e094c1a780e487b3123411d809a87af0f5c2f783d890c7120c2c685f890971e1c345483d8d6a16543a748198f160b7435887028fc7029c25747e186421d0a3e7c5c306ba))) (q (ReplayFast.packedGroup 6 0x24c2654c72f0bf61c5c45488c094eb0e6453a48d187324d8c0ba43e58f161e2446883e51a1a1c2c6854c859dc213c47034c7191ee2362610c90b10020572605c55b266d23463c5878911a23412488c719252e24420d6c78f0f1a06b2601c00326a620425fcce7d051a384a556c5fb00064d4c46247bb955a1eea5ecc78f0f122f64645402596160092556c4ef09f237ea52ec2ab01d900963c4878b26220092523c3992559219e1c483810605209e6718de714ba0a4471747bb9dc613c470747a98e324df424e44479bce13c472143ab8f1e1e3463843078c1e184464241ad9952300c3098c82810b329c28a4025981606b41c4838106120c1c0128607155a1ea443382fd010a1d5c3dd817b104d021630382fd010a1e3c3c683ab039220944568893088e094c0be817b18f231dc3078bf8888f0e6405180a71c1e3b8c2ae84f109390eae303878f0f160eac0bd87bb0cb634643858d0f26ca1e6a1d5c0850756111a433c6071d6e3c1c3cd804326ca029c1fb8ee1085230823d4caad004a181c183838907020c2460581ad0fde1ea443393590109219e9ac8eb68f5300943038aad0fde0c1c1c48381061206b43d4808507320eac223817b0f761d5c9708e7a810b182c3c7878d0f161e242fa85f11d7a1d5c0428d1f0d0218344338eb2875731b4673878f0f1617ac2f183ab0eae196c68c870b1a1e15cc1f584910c9a3bec3978a4687570e64305878d0f1217d42f880851a3e1a043068cf30bf60f4c45f9317121e3bec42b86c707551ea63f78c0b1d6e39dc1cc87a9181600943038aad07120e041848c1f18ff02743cd4c1f9e0e17c42f1851b183d2ab60128307181606b47858b0b155931c66508c010c1e327a5b7c09f04a52c2e021935c955b3b0c1cc86071e260e241c083090fde39f45568b0b0cb64a72585c78f0f1a345c36292e0955b182c3c7878d0f161e242fa85f1010a347c340860d1dfe219e6798c710c99111e3c7812b0cb63312012c30707120e041848c0b00861e2c3c483930412111c4338b6f05fa009463d8c7d0e1632f463a402598160c1c223886716de0e241c0830916160bf42f18395055a04e437281ad0f1e1e2c69e8c7f03ea00946f3865b1a32341c5dc870b09e2032c6878e43155a4d9425580b904a131fe703879b26ca029c93b855d09e234125b7cc0b060e111c4338393070208241c4830900861e343c587890bd6178c3f78b6f18f631f43858c750ae6001c630c4a5014a04b43734b6f8fde302c69e839916de09fc63081f525c238ba630d2e11ced2dbe2238c0b1a7a1fbc183886707120e0418481ad0f1e1e343c587890bd6178c3738c61004a196c68c870b1a1e15cc252879a804b182c3c687890bea17c40428d1f004a1a043068b6f19e631c620783d298db339c3c7878919fa196c6804c618f121e3437384dd0732010c2f585e318da143c2b9927707ee157424e84292671219e1c9838104120e24184878f0f163c2c72c8c6110ce1fbc585827f02ea204c4058847121e231c40f81c50396193c9608efe96171e343c485f10bc61b9c65c825290cf1e3c3c68c7918ee49f430792bc888f302c183860b0c110c1e1c483810612302c3c485f10bc60c1c30086071dea3bb47788eaf0eae0bf422388270556146c6ff84f91a19209e3c4878d1a3e17c42f1812b04a61b1c051851b1a19111e757839905fa39b422387a984fe4b823acc8270e32211c48b44478f121e347788eed0eae347c02185f10bc604ac43386c718e23432183c38907020c24605878f0f1a1e241c98209060e17fc77a8eed1aea391475782fd039232ec1cc8c7d18ee207c13f8659121e1b9c42b87a8860f0e4c1c08c0b04120e2418481ad0f12111c63f8759161632fc72583071ca932fe3c5878905fa072463e8c7b103e1c2c4878c7510164d9495b4b0b87120e0418480430f122c2c69e8cbf1c961d5c17e802507d634542ae8e43014e12b49e18250997f2c2c214804303ea308406c8ee0860f1d5c1834c7f9cb23c4c6308ec3073231fc2f885e304a628cc65cc0a3014e14523acc043197a0fda223c3930702302c1048389061206b41ef80430f1a1e242f885e3071e0acc3f78cb9088e109c58587591c9638bc3ab8d1f02561b1c1488d0d1bce31c6676851298cb0e641d981278006215c4878794804b0214012878f0f161934093863516dd109e1c0838f05661e3c3c5878918fa31ec63b8c650e1631d41f5864d18e218d42134759961634f40fa8399260639da223c381071e0acc3c4868b1616111c725875719ce3402345c78f0f1a1e246398c7d18f231dc63286c50cb23c1a223c381071e0acc3c7877f161607d40f48e77051e04ac6628cbf0eb211ac345937b088d32e672c8c6119c1302e0d68c0b197133fe1cc84ef19ef4c4c24e4c0b808611541fb8c0b197b4d940034cbb9dea0bf494c4c0b808611541fb86050702180c1c782b307120c143c787890cfa079c2fe85eb0bc615cc3f78cbb181633dc9ac8e3a981718142fe80430f1e1e341c9838f198a331c307860d181632f400381bb26ce00a403a4cf78c0618140218ce319db02940034ce394ba0a3c14b8dea99c33c4c97e8e7c9977391415e93411cd932e630286030bfa0e3c1c08dcf1b7232ec65c86030c0a36ac2fe8dcf194e36e41cc8ddf0f1e1e342f885e31b46146c14b84f919c6) (q (ReplayFast.packedGroup 6 0x22f448788ad1216215c40588cb10ea224c40083af04fe0a5c0b7815d02b6002412a88131cd639b47fd90891ed6045e04e80f7006e023c5e180bd00ee00bc08b87cc90270e6c40988278ab61272409c39b09d613bc27086c70c36185c23a83bf10c224a444184490ab60fa21d7c1f303ce4c140b98ffb0302061c7b58037011e01dc018842923320ed41d747c1873617ec46288ad11261f043f7c55b073612723e1c84906ed1f0627790e68f7b0e6c14784628f370ddc42a88528d170a3c0c4819c8beb09140e485f19c5220da2f1c037011e01522b9c72d0e5113a61cd932288c717ec45f88c51186243c45688dd10161e8441b81730482055c001438f873213bc1c7445d8bf64a2c46c421188c6178422e420b84160df4108442782362e321f2c39907850e56494882e8727215c48787e4871f156499a43898e324e8443a438187321a6a182c757122105e60c48178857b4a7c41941ada72a05d20bcc25902b504b608d939e8257211c3e14085915a1f02021c4f9076500961c4838116164cbc18285e30bea009402d812b0c0a11840d6817b02f2181c04280430fde1a2c6368f0b19da307a095cb0b035a0604012805b0bea178c1c983890702081c997830518fe04ac096846118320af41ca84e902e10af63c5878918e632546498c670e1a2fe472c412b96164cbc63f838907020c1430184270fde0e041c782b30f1a17c42f188270a3604ac66086c3198d08865d3805f143d06b63cd8b0b07260e04012805b035a18141068221010906b60d68b0b265e0e241c08305004a0af460c85e30bea016c2308393040e1e3c3c687890fde31cc63b8c7918fa0f943de86590d8a15ca15ec3930702009402d82070f1e1e241c785fd0c0619f42138e4519ce3abc15e82b3085229d426e8a328f7b009460c839502ea13a6405890f103e13a4761843d1e1513a617e8c190391125613f82e504a506b61c98381004a016c10387bd1616109c60c860b010a010c2fa85e308c218240d6849507ee31843cd442787260e04012805b040e1e3c3c486030cfa2fd472a8e7b10ce13a40f98f1305f2109a3dec79b0d820e041c78b0b056602143c7878d0f161e241c480a5104e0c0c39287ef16cd1eee47b811b0f7a01a2110c0a504411dfe37586ce8bd713f444388eb114915ce2fe92d089d302143c587890ade1c8a223c8dd11f10eae38b830791ba244a0d6c78f0f1a2ff4648860f191d0216012805b008617d42f885e307260e0404286010c0a181c2308513041a111c18383ab03f613a424a843d07e63af4519817b035a10441e944e9804a02143028607088e0eac0fd8601060e0e4c1c0805b041a178c2fa84610f1e17c46478c510d020f4c6118ab6888f178c2f585f5004a016c042860508c2010c2f886070a260e4c1c0820d088e12541fb87890f1613a4392857289d32c2c43344478c0e1814300878f0f1a1e246a28d491a8e2f647838eed0d8a183c668817b18650f96757843d1dd90eae65f8f06851701840318a00810b1e2c3c483890702021498783890702021418280250516180c60c805b0726083c2f185f508c2010c2f587ef0ae631cc1fb8494835b1e340d6428b810a009402d878d0f121dfc2fa85f10bc60e4c1c783810a260acc1d5860908c2083c3058c1914663af472a8e7b1dc63c1c1cc843d1916319c64a8c9109be13a4140828b0f761bdc38489010ec6240c49643ab810a0e041c782b30be2178c289802500b61e2c3c48393040e2fd459a88670e4a0f9422383ab03e628cc21382f91cf50f963c4878b010a219c3928381071e0acc2f885e30a261e343c485eb0bc61fbc2b98d0d1a1233041f286c51e25111e7618cc51e250eae67e8e54860f3abc77884ef1db902162f885e3010a0c1a1cace3b087a392a183c025060e180c60c805b07020e4c10785e30bea11842ff878d0f161e241ca86e704fe0ab409e83ab088e05d4409880b108e243c463881f16de1c946028a151a0d30163c7878d0f161e246478c951922324c639870d1d863bd430688d096df0094172935a942b10f46424447888e38ea1d5c05b0f1e1e343c483950bea0e4c6458c9f194a32845c7865900be3bb450a83ab0c1a026c0148c80892b338465e8eb6860f009402d85f50be2178c1c983810a26125475e8e550732081c18384611e0e10f46af87bb8f1600940f98c930f123254789870d251e4d6a183c0251caa07cc1c9838100b6081c2fe8b351de210a45b78ca70f7506b60d68307180a18345fd4b6f87321e3c3c68c9f19420ecc307933e892b17c42f18513004a016c3c7878b0bea0e4c1c0820716de118460c8a3304fe125465f8cfd260e204c4058847121e231c40f81c50396193c55b8d01087a341e98f8eac9a031e3c3c58c8f0c6e324a24aca3304fe178c2fa802500b61184021878f0f1a1e2c3c48c8b132a327c6528ca3194219647258eb71dc205d421a88111d9e22b41fb88930a921254258869f0d6e3c0a60cc1f318312dbe6538b6e99fb38ec2778e4299cf07cc7224b6f804a016c59a84290f161e241c7838105722dbc39185491abe38ec99b8e4296df2dbc1c083890611338e1cc83b3253e207a670c439087a3aa2662c4ef1dcd32fe75b84ef1dc132f621a8ece9977243c42b8cb987320eba630c78d0f123182455c3990766199463888588ac315843b188ab1172) (ReplayFast.packedGroup 6 0x35a6a2c8b921cd34fe3fe83769a7b10a408c807a9a6f15241f444e9888e13a2699d2b307d134c60f9817485274a140e2418f87fa0fec143817502e607c40c78294850f0a4c14382949a5f1124441883e9a474b3c690c2e5093534761cd88d29a370e6c34d4d198766452268bc3e10939345629c87029a1b152424e4d0ba52207123e0c5fd0f8134262a48c8a9a0f00247aa4d0184b209023e0c7c111d533f61da8ce789620e92541c18726dd1f0632b863307be124408b87c1150533862ad92ce8f830e6c2fd93290f821fba668c6cf0c2605ca3e0c39b26d64a0494a929b19664bbc66384ef156e028c9518fd503e64d6c24a87c0998f06240e8930502b6071c13f824d84aa0b941264a838cae18cc1ef8491022e30641cd84ef1506442405181d1252a4a6c0e281f3198b4a8c80e4cc1991615249674cbf83e6071265ec6cf0d96329e3c0834312021d92652c08f0061328607b8032993f0e7464285fa991f0eec1d84c8b838e190c172857297eb0ed45fa83a4990b4ca49628c818ab64b3c9998c7f87f231e625883a698ef072c6308c6d8302059a630c3f90c720e8c1da861898a30fe41d383a309620ed446e4c238dd61aaa585c6051615234e46985fa983f13bc60cc39d119523e6616932911f1304e95983b2980b0e8c1d383b509620ec45fcd2cd09312fd6258849885ff0bfc1284bd98ab64afa13bc27702d52e9e17281c6884310841d34b358c0a2cd25b7c1d115312cd61ce85fb26522cd457f910c96cf0ed41d84b35873a4a5494d85fb265207440e387ef05ca13bc27990ab05ee28548ce4b0b873a17ec994922315ff13bc3f74ab789de13cc8304a99832a2a46004815c950713bc27990a894c706040ad4a5f87d24e8c3f74a458ab622f645e87ee9467086c4224a1581460aac1294a0185ee2002494c2f711e524763758913a6d6243e61686ce91d70e742fd93290fde0e742fd9329258a13bc2ad88ea8d0f1a1c0e68640921738e42ad82f7259e0fa408781c907fa1f2e1a287ca920703dc05f4901916e24c247cc2e509d123de396872691eb1bbc14a48f38486071c12a88f1839605aa475d2cf26660fe425883a72291237637586a70c6a185246cc42916f5234e994849891974c4c3f748c9a5662dea463c3ad118b2dec461c3b511830fe41d148bfa53e0ec245ed3a3259d22ee2ad82f707d2091441d88769173028c12948b584aa0942459d2c507d122c621a83b2915f1a24456c90d107d13a636884e909391ea61ce87a8826b050c09a48a388ee2a4232ac1450ca920560a188148f9f1e0c732479f82864e323c4c7850f3d124e3c487ce8803124c200489982864e5a449c52d15fd0a9e05182a691130e6c71247e18f061f82443c7851a6121563c38d788f1b1e3452f44e78f1a139a37cc7850df11bde3c286f68ec71e043b147658f021d923b0c7810ec11bd63c286f48e7f1e0c39f43ad87320eb21d8c399076102360a3808c8113051c044468d8f0e1a3207ac14501e903c60a280f081e7051407947418f061d023a2c7830e891cf63c1873c8e871e0c3a143e387360f8a1f4c39b07d11a263c386888fef21543fb400b9172002a434c8b91111211e45c88688ffb22e43fe4003908e000a41dc84710751fb642387ec8faf211c3eb47eb915a1faa3eac8ad0fa9220e475888690fb23ac43e48799206228a43ac9031131219648188649087240c4214867923a21e242bc8dd11e51fa646e87e890a723dc4694851921e232a3dcc90f0f71213e48588f09093242c46445fb918a17ea2edc8bb0bb520fe45a85da907b22cc2ed48379162176a3d7c8af0bb50dde42883768f4b213c1bb400b8f5e002a001c7a500051e563ca80028ac31e0c2d0870b0af6158224cc39d093112761ce849c8117051c04543b387320eca097c141025d11d623a8a82905f1e24522478b8f1620f2413c78d153120860a3883e902f1e1c9a448138292298a3c7c2d91825026e0a7809a827b052409e4139829204e234cc78f0d311a5e3c786968ea71e2c3a947078f1a1c1a3bec7890ef91c163c687048e071e3438147018f1a1c0209bc149026d04ee0a4813a8ef71e243bd47798f121de23bbc7890eed1d463c587508e9f1e2c3a7474d8f161d321ecc14f07b1202e4818816900309142f881c6852b0ddc2ed829510a51e8617b81c888c717ec46088f710420ebe17b81c6822f045c1d791a3234a43a48d3839d031207442fd88bf118a22f448788ad1216202c4498801260a05740ad827f052e002412a90851ece027407b80e9018213742588498875f0a3c1d78463246a48cc0e881890d1600043cb815c88c70a3c1ce8462875f0a3c88a839d260617ec17288bf118a243c45688f511260ebc368849d09d31d5424dc5490e550ebe2779104822f13a408b91bd21da46cc0c4839b0bf6231445688930f4222fc487880b02e609fc14b908b0736000c0048f6d17861374413411787360ebc8d88e671cd243ac0c481d10bf622fc46088bd121e23dc485880b104220040e2930502ba056c0f381f304fe0a5c00482551ff2421c08b8f68875f0e6c1d7849b03a20e0a24dc39b1c2a385c2fd88c5118222b447b8875112620840e281cd03a61f04149828706ee214c42a88bb0ab6127424d92cf09d613842bf83fb0bb51f061cd8a9c875f0e6c0f381f30f8207442fd88bf118a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f646ad90649abb064c0b94cc18142236626384ac8f2710d49a192ab0765126e26583a4875b0e6c3c9818b075a126c0e8839b11b24a542fd929b10e2214c9b081c503ce07cc62485fd1bb640448e892af08520ecc1f4804309ba152484e80a5095d312696a83f9198123660c583ad0936182c0e8839b11b238c48a4929526d64a6c4388853185a071c0e28cc105ca0ce41fd8df3116a12bc395872909ba1d5439686cb0da218fc162827f0436094c9c482e7227522d60e8839b252a4a6c0e38df3038a079c17285491aba341c45a8c4891b307441cd85fd09964a5494d8871038e35ac2568549259e0fe41d3449b893623062fe91ea8c1307bc41f449b83a20e6c94a929b038a079c65992ef10e217f48bb8a9103e63e8481d83cd1182236495743ad8d8235d41d6849b0c1137062658cc7895a129c05285bb074a14dc28d449b83a20e6c94a929b038a07cc0f381c719664bbc9b5928110a621c466083f925aa126c2a483e9085237046f58cc7255e40326f5d2af05ee3fca6efc53d07a537060e88a91038e3de466382f71ec5366e701872489370e6c94a8871253607440e281f303ce071c1728cb325de2a449b58c2d25021cac3aa876f0ee2366c24d8dc1095e0014052813900f63eec6f5900c9b831b0426e85350da2146c13f828f11723d8c9578ff29b3712b425380a5014e1374368868b852e0a3c84043ad9aea07441cd929526d632cc94d887125024bbc0e381c503ce0eb48b1868b22fa2dbc7af8d6b099612b42a483e9268610a49578fee9ad7029c17b9144894715942b585f8875b07441cd9295253607140f381c705ca32cc977936b185a17ec9b0885310e235d466084a3229e45245b78f551aba15241f0872b0e52010c3aa872d20e218fc05284af09ba1b2c30683ac9abb0e6c94a887107d24d0c21492af1fc9128e1cd929510a64a6c4388cc107f207440e382e519664bbc2fd93610d8200941d183a70946127c29b84dd076a18cc39587290ede146c05284ad098a13243a983870bf20f1c1d88d6a89470e6c94a8853253621c466083f903a2071c65992ef1ba6366c1f08dc10aca15ac1d3853d09464a8c3198ddf0bf20f1c6b593431ab9377e1c883870296053c0f280589b830b940e886330e561ca425784a70ede1dc405284c502721d4c199833115fa04045c24d9b87d215246e0449b885219d424d83e89aeb062c319839b07be4a549b58cb325364a049778d9b23ce35d48a64d9b83a20e6c0c59295253607140f38cb325de4dac94085fb26c2366c31983df1bbe045c54881f3198e3e7481b9215011e00dc96c92a70852010c8604ddf83a20e6c94a929b038a079c0e382e51966213c977936b10a2214c43891731c82390c6ef8cc107f20e8c1d383b5078e0f2c25888dd22f213542fc876f0e561c942d98e038e5a19f433f863e9bf702842564df3814e31226f7c3790ef937ae14b93049b370e6c94a936b19664a6c94092ef1b35379e9bb8cb29bc30bdc8a14ddfa2e62dbc7ad4ddba2a63dec3c98a909baf45340f9900a8d170e6c8a991f3198e1a2a6e9c4c9074d373e17b91409b830284257468ba31a454c34591f29b37062c31983df22ee35d492c4d95886a32be9b083b28317062c60c4c7987362ab259ac255048107b66578b7a831707b46cd818b0c0207b459a8d95148a07b459a8c791b2b13bc27084eb221238747108d9511ed36e69d193329b5706046d141ed83162cd4300839b0bf64b1494a8853253636ac994936b10a21fbc0e893850aa213bc2708e7f03da47326d7c09d254536ae0e8839b0bf64b14994929510a64a6c0e28d6707f20e9c2588da78ab64cca6d1c6810c31297e2ad8a5e9aef02144124b35966a062a68bc2911a011f062589332831723dc47587c1031635dc87e8d171b3713bc87a4d7b852e035a6bbc1d111d60e6c94a929b038a07d40f981e719664bbc54885fb258a062c3e090111ef600dc047807708522f662ad83e88ebf190431e81d30e81062e3e0875f1aee35ec0c58d1711ed062e0c588f787362f620c7c39b0d024dac2fd929511ae4b1494d88530cc64b3c0e4863d0eaa152417288f6831713bc7108e1d09d613840fa83f91b2a44240948f4b07364dac94a936f25024a6c0c581c503a6063a6cac39b26d64a5442888d72536214c0cb4d938f4e071268bc1f507364a5494d81c50bf64ca49b588d70c72345c3324d7b9aee307c8864d7991822dea6bbc39b0bf64ca43f781d1073632cc9778a91252a4a6c0e281f50bf64b1424884ef1aee3e2409483f919c12a460c38a909aef07441cd9295253607140fa8cb325de4dac940863307be488c6baccc7022d358e05192a29a3b07ec0e2475f8f82347486e90d509de10cc1cd936b0bf64a7c96288c51ad115462a8843707d1065e34081ed03f207340e983fd032d07e60fc875f0cc507b634081c7038a18fc320833903da161418a819787f60a5441f86f103de185430b8197077d242e0e284ef09c213cc275890a916b22d40b04d1d8736358c2fd9295258a4a6c4298cc118f30fe463c8d1c9adf10cc1d94d6ba2be2dbc7ab4d6988660eb26b3cb7b0cba19026b2c00926a9358e0e8839b09de138427984eb0bf64a543f592c525360714485d16320e607ec7f392a31216028c89e4cc183a233026aecfed16de3c626adc1f31a9f0a5c0ba4d4b89ee) (ReplayFast.packedGroup 6 0x3dda3afc4f9213113961fd84e50ebe4962463c26d174d1d7e08b839b252a21c490c85fb26c235d481d92f125be4a6c0f3875f218a13e402183b108520eec6f7475fa54613d605189292369139608b83fb03ce0e6c38492950bf64bc494d887126c21f5496f8ca51aea181427288c7085210c421584f507620ed41d183f90ebe358c1dd803715fe4a8c95784571e72028c7b44d639ac600dc57fc29700f6046406b475f87364a5443892cf26d630b442990371b8e370c1dc854d197a22dc375860d12461d7a27acaff0761139608b839b252a21c42fd93611aea4bc496f929b09ca13d427c8e4303e207a4462842b0752358c7258daf08ae4a8c728c09f210d392e1cd92f125be32cc427936b10a24a54438929b022e3f046e38dc308ae3fe40518ba704aa09bc81e86eb18a2186c35492cf0322391e39c857b052939160e581c69ac7430481b8d63125246c2721d0771fd64a8c0518929228132961cd92f125be18148ae81f308ae3294697c09f232d2bfe8b98feb07764abc7ad43fb87360fec64f85fb26522bfc8e844eb88524aba1fdcc9f0c0a23ac0f9839b0bf64ca43f7839b252a21c427784e109d6156c96783e907fa0fec73f8e831a5d38fe6bd908296cf0a5c1479088948b29143f783f9111a0e8c94f8b669af713cc6bd4e39852e1b42714c4ef07613876214867516f60fa41fc8549074e1cac39182e5064e16540e3875303961ad40b54defa55e3e826d5c2bf0ec9364e302914c974f05ac12881cb174d16662cc8239046a059a6b5cc85104a20e44944d19a5463f92162cd9310ed062e37486b6822f045c1cd92f125be4a5463888712536062c1628d19038a35ac31ccb7b0c7219926b5c43308723f5495180a5014e387268cc18b0142045c0fd839b0bf64d8494a887103160b149518e391fa922d605382528f130bdc2fa418b858a045c0c59107086643e41cd92950bf621c49b088c48cc3027c87542c59ad6028408b8d6b1b560e6c94a887103a24a6c0e281fb03ce071c1728cb325de4dac61685fb26c231c432b86330d8222d43008d19001a37bc21983e90a9212b4257872b0e5213743aa85bb0efa16546b486610d961b441bc82c50ea61a743c44defa546401a68cc6571a3210cc1f48549095e1cac2dd877d06f60df41ab8aa9955205fa68ccf7316de473245ac39b252a074494d81c503ea32cc97785fb26c2452445a8433095e137468c4dab9ad6045c050839b252a21c40e88853253607146b383f903f6079c0e382e526d621442fd93610cae18cc3608e290c0237bc2a483e908661974662863f0e5a0e8c70783b51b5605fa6f7c4ad095e1ca439584c509921d4c2dd8dee9c77132c2554e2983f607d47148e3988660fa4715c549095e13746b74e29a5463f9a6b5c11707364a540e8929b038e17ec9b0818b1ad638ac8e58433008642640518e289c5735ac08b839b252a21c42fd9361031638ac717c433118938ae0e8839b252a4a6c0e3809f05ee465a6e7c39b22ba10cc02190770146373a714c2f7230d35ae08b839b252a21c40e88853253607140fd81f5038e0b940c58c49194a10cc1f485490c021ca4396863f0d02356e9519036994b4a8c80d4c49a5463faa08bc117189232941cd8d6b1892045c8868ca5073617ec9b08d5a9c4b0f341d24d6b814a029c8348d6b21dd38861938e1f8b2a1d4a70ed06121ce0a449584e15a5be1e72624c117194a0e6c2fd93611892474405080070f2600dc8084c4987364a5494d885310e23122709c5bb0ef9383e394872506ae20ba08bc605022d382e3958723064e1d4a703c32d0ea5380e16b87029a8b35140294ddb814e0942652c11703164edc30291eb0c0a32943009258994b07441cd92950bf632cc94d887126c24bbc0e28b6f03ce3e8465292189aeb10d44624ca5918a10a421a92af207523761fc83a08577071c2f88242856f0aec1bd82b6918b231465c445785ee4bca1d6c18126dd045e6ba83ad022e115c87a839b0bf64d8446e879325463f4a46ec0a5014e417c65290e488af35d41cd85fb26c20eb422b910d11ba356e3c992a31fb9237605280a720d2329487744579aea0e6c659884f26d630b442892810bf61f549b0929510e20eb422b85fd11ba001405280a71ab60a5c27c804301ae05d40b983b10d9e10a421a811903ce184c03d8fda9ab74c8c82e48dd8bfa357c3c988dd0bfa4a8c1d183a51b4a3f6c20d8593096212fc26485f909463f7c3b786eb0e461cb435348dd876a0ec495184dd1fb612ac25784b1099215247ef88dd259d351619781e488af35d41cd929525364dac94083ad0bfa442422b80a5014e41848738ca5852e4c7222bc4571a8a418414b817302ea06040c981f31e9632947ea44579c3e357c3608d4520c20a5c0b981750326079c0f98f4b1faa0f2c1e392af0946115c28d84ae9a8b35149518fd49a8b07cc9ad817505ca09fc1478d44822f0eb40c590f9075a35d40c59107224e376c1da839b26d64a0494a88710c660f7c70185fd0746448c08b83f90776028c5bd8f4f1ab641942148297255e079c0ba4e0387364a5494d876725463f640f98435268637ce9ad8deb820e01a26edc39b0bf64d840c583b1197213e421a90651fb24c8c6b190ea9aeb0eb486a818b21b20e6c2fd93611aea4a8c3c98fce9aeb0294053905b21a235ae148931c9ab7)) (q (ReplayFast.packedGroup 6 0x29426e908d0da21b2c14488f48e371b0405383531bb6094c53d827f1c1e1d5438d8c6f0da123161fc918d18a20e9c26491c28ddb0e6c94a85fb25e24a6c9b092df125246fc0538007006e41143c992228d5b4b3c353c5490d1702849c14287850e0294053908d228a166614b8172850f12b425884c9184645fc0f992a320a109ce1d384b10d5902462fe80910126045c6e1828683631bac39587290eaa1cb436586a709ba12c42534091812609cc14381f303ce0e6c94a929b0362045c04880a704d20d4c0038037022e0e6c94a887125364dac61688510c66404c80386eb0b320eb42a4856507d21d4c21487250cfa0b9433f81c70c2e13d60e58c6c875b1c8c70f84ac8123045c0d8839b252a21c494d92f125be4dac61685fb26c218cc1d680370dda001c27a80a50dd61a2c46286cf09ba0244391872b1c42129a376c037000e029446286ed012315241f4842925b2024433e46ed8e461cac376832705ca137418192f3069e460c03d8429076523163b787710cea392a376c7230e56129c17286b511e2071a2ccc7550ede1dc436586cd1c7204ec26e827f01da3eea27ac457231d0eb622b8ff2850f06c4302839b25e24b7c2fd9361252a4a6c08b8287075a029c68c43ada2921e4c45884f9014a41c21a9c0a706a50a1e494913a84e7024c13981f307364bc496f81b1201a00dc0038457014e4622139c093036209ca048c48d0122138a13ac291048909ce302914e836309cc0d88a7084e706c408b839b04e64a549b584f5253621c44288677038a072463b8d2284e706c408b86050c660e6c3608273252a13d494d8677038a07240e582e514f605aa139c27304de095413a8de1039109d68a1882325be3784121427389920e940b486bb05c2209a0d8c1e7022e18cc1cd86c1252a17ec9b58cb3253621c49b0928110a2213c70e84f503e607a413981cb03a6059c0b581810b32095433e876f0ee209d40d88c77259e15246e041b18d8206c47328d090e4223140b98cc7085610c45b384b1014e1aac35687850dda1cdc14392a31b9509ce0f384f503e618cc08b839b252a21c494d8e1d10a64dac61692810c0a009436081c705ca366c3aa876f0ee209cc0c08e6511d639a471c817304fe0a3c1d68275116a423c7209000875b376c0b5823103ba0eb46d68e67200139a673482d904ea408c95792d9012206ea734c16b046207741d690231b6e399e264839705c21aea732c17304fe22d45b3c28f1ff62d9c720c0a5254509ce3aa8117073607cc97892df26d630b40f380250d82059c0b482751c8223ac19481d704e638e41d68dd91f920e5c05282db05a204ec07242739d7209cc1cb4e41836238e47208fc3006e392e09c807a9c7313e471c4e4182ce075c0b48329014a4a8c6e68457072e09947fd4d09875a411a0d8d01d0362331227ac633022e0e6c94a887125363874659884f26d621442fd93610c0a1b0472081cb02ce05ac0c0859904aa19f43b7877104ea13d468486eb0d5218dc30b4e418c66045c1cd929510e24a6c70e88530bf64d8430286c1038e0b946cd876f0ee213d44758d09099209d435e871b198d34268b28d75075a3fc2475c39b1966213c9b58851252a214c94d8c511a124ba213ac4c904ea0e9466388270e361ada27ad15f1aea3fb41d6d2a3036300dc03d80a50271024e08b839b012606c447583ad24b213d47259176918f0ca4114839689eb069446343ad91d606c4049811707364a5494d81c5039613d41d6917689eb045c47581b101260e6c94a929b038a13d48f54e078e5a1aa227ac1cb07364bc496f85fb26c24a54438929b02ce068c7d092191aea0eec1d8903b09f24a8c27a90c498c305d413f8297051e426445c918691d7045c47580931b8523ae47581b11b2529ee39587250b1e381a475c5fd022e06c40498633073623ac0e5816702d6060416c92950bf64dac94d887126c221440e482e514f635d401286051c3a45cc7208feb18c200dc96785490e521cac19686770ee201dc048839694f718148ae48eb812629ea0d8c093036229c408b88eb0736327c94a929b038a072c0b381a522a52c2e300916291d70e6c4758c9f252a4a6c0e281cb23a22c2c1cd8c9f022e4dac428816702d606040d18e6523fa3dec37583bb0c35399613d81169cb31bac30d4e558d6a1ca20d8c1b1012629c2725d295253607140e583ad875a059a721c28f04811aa637586a89bdf07140e58167030205c26e1cdc3118d16662cc82390746371e24284e294e329c46e1c18107364dba538c117118f0e6c538816689cb144c073426984d20bfa0d8c60511d5024e04981b10bfa47ac08b81b1012617f43009177243218cc1cd92950bf64dac94d9361250230b427291b5118e431427c829707621b3c0b983b50dd206041d1863102ce12146b1c2350d2d231e05188c69abf09540b444e5851e115c17b883310024a040e58c6d02e50fee147817303020fea0d8c1b1183e139259ac1b302d12bfe223880e8ebf13bc52244e5993e47421fdcb3502d10d4e1378ba6836317f4049c1e7022e0e6c1fd84e5252a17ec978887126c24b7c8f591cb23ce364c0f98d5f012610a48058aff07621d7c01b8457254e461a049c39b16f6010c6528cb91d1e402c84c83f9011e0ed401b807300620154049813103620d4a652cf77077632e257fc3bb255e) (q (ReplayFast.packedGroup 6 0x12b41e585b10f993b662de81369daf035c1d98ed18fae217a767c5351d9716e41cb4ec98ade0fd2762c34f0b6e04e2761c55f07d13af61cd92c88d8f4a0494f83b10d8e05ca478c28d11e13ade36d8e029d6714e438244e7814a143c25542e185c2139a757c52701e13ab62c4892705fa1d0a164c2c90d421bd2754c5bb06ae1b8c3bc4ea5881e0fca750c3310c961d4230fc61f09c5204e2de88129d3f15bc1fa80050959231e21183a290c716342c984ac8467015c02982330135009601288c68947009425147cd804a218a2fcc0250f990d7e012835e872f00942fc430d804a0e5a185c30b06f20c3274cce6d17d931f60818b32838713d40e14c7b98f631f43858c7488bb11743334e959076090a748c41102513a360c081688d4716bc1a486a29b470d243b24b85a6d621446d14b7f967e2f440808cf4959f2b3c5c2810516fd3a2e02f805d05893a16047802e9cfb064c0b8463b91524a6c0e3863b0e2d39ee17e81c89cef13e414b83c29ceb0a341204e71876a32e2737c7a7038d39b6689810116b139a62af82fd1681399e2af92e89ccb0aac0724e5581520f02725c1f7107924a622e8c548d9724a43654e41a5e24b7c1204e3b873617ea71cc11903ce01ea710c39d19ed29760518a5c9c3f1d5c3d44e1d89e633da709c08500d137fe6bb80689bcf2ed45cf80cd14c133ce3858bbe99df33bc32c8cf29bc300e420883f29b9f07940284dc387f207b26e0c1fb0589366e21a88ea9acf029c71d48298d8620a2489c2911225357e36087629a73068c01946cb8eae1b2a691cde70c8534660b181e49a130a3c53a4cf9831205c2663c8591971242e4858242997709fc652c255049d322e0c08d5e858b0b145bd4c7790a61a225fccbf9076531be37586ca98db046c0344c61a6c232e23acc759039131461838822989307f40b84c2383ea05c25d3c927106d2d9e04f8250961722cc4124a9d83ea2a7253dc1f502e929c62ac849c8d9b1b34494c44725e1242e985933291eb1bac9b588510c3523c6601817291d72dec65d886e870707d41c148c5a5360722429c90d125d1e4e3e4871b913a03d2378ccf906ed1bbe01c841707e51bb633d877c8d5b0b5c38246a9828e20fc41e87ad113a022c1b780f48d0f162c2ba4663845e1a5a31cc3590275185e3408de70c81154621c83ad83f6024a0e6c0a50955065e0938cb8831f063c300819681270e6c94a929b10e231c404941b184a2093c172827f250d065e0cb809107364dac9409295253607348a681f503920b94630419781220e6c94a8c7110e24a6c08b81cd032e071431c84331b8645220cbc09107364a5443881cd03ea2f642199148831f063c048839b039a0eb494a8c71022e479c340819707364bc496f85fb26c24a5494d81e7239610cc6528043034642640bf82ab1252461a0cbc6650866472a0c7c091039a0eb41cd936b10a24a540d88c7110a64a6c8f38e911d1a4534805868103ea198c332818f038a1d7421983f9032e072c377803700aa185c04781931eed0eb60e6809107364a544388ce107364a544388bd907364a54438855126d621442fd932918e2214c94d843307c2473473f8e8307591a1697892df252a4a6c49444e188662dea21bc4ef07650eb624e84e1032d07e617b92fc83a737fc6fe8396839b045c048839b252a4bc494d92df039a074c0fc81cb02ce06040d28c9f12521aa4137c09f228107e61cd85fb26524d8494a885310e24a6c3798657038e07140fa8d670c020fe41d384b11b9e242c24c41d3839a02441cd92950362045c00381d30396059c0c081a5193e1aa401b8fea83a70e6c94a81b10bf64a6c0e281f50c02321462441cd81220e6c94a936b10a231c442988710de6045c1d6826f0d0e072c0e681d302ce060464f86850d0231dc30b818f03f218f45bd92cf0f0a1bc437781bf0af610dc21682950282050c08446a983ea4dba343c26f000a0eb4048839b26d6214494a885310e24a6c08b81c51ace0fe41d383a3076a327c3428da3030234e2342c09f236109be1d6809107364a540d8936b10a217ec08b80070d0a072c0b58167030200dc64290371ff21a0430b826f0dd640f2342c007075a024401b839b252a214c438929b038a359c0d88cb3109e4dac4288117193e40dc7fc8c51174e09bc81e43ad87364a5497892df253624a408b4289924e0f9a0d8cc7110e24a6c21c81fb012718e40e240918362180408b809101260e6c9b592f125024b7c34383ad07f60a24342468787364bc496f85fb26c24a5494d8b0b1252451405380070f2600dc7f74685a31a372480843ad83e6370a144c09307364a54438828886a701840454289a5aa0fe43564287851e05ca0d8c39b0d82045c04980910dda4a5494d88711966213c9b58c2d250217ec9b086330362071c0e481cb02d6059c12a82890d0a2dec9678549050e029c13483530e3612bc1d683011c250a1e8c68181050e068c8ce8f6f077610d41d88fff09f24a8c052908c8d0b0e6c659884f26d6214494a929b118a31dc31d83530d5247f2144c11707364a5494d81b1038e072c0b5825525c506c61cd8117012602443769295253621c44298cb3109e4dac61688510c660b9417b871b1ce239d417482f1118a1a1c5bd92cf0a92167c2a681b10e561ca464591c30eaa1cb40e5863d02d61a1472a84ad094e) (ReplayFast.packedGroup 6 0xa52041c7090bca0dfc3bc86c10ef617b41c38751029204fc0a6854f0aba155c1b38a4d18fa1e0c041810318f6379c5da85270e6320f443c84fe81071e0c0a4814d01d6053c09f814b15ae279c58a8b2b01920b0c1a0852709fe380445388a10e6a386c3e187af010603ca1b3c14902961cc217acc5b0bda0e1c38487510292052c17a83670e63041c082870f15d10d9e38485e506fe1de4360877b029e052c59883670e6231ec08189e708f211b4597866f164d1cc65268533059e17b41c387090ea231f43c185570a9e053c09f814b0bee0e4472588b70c16241c27186f50e620a54969810313ce089c59752d3829e05244fc822717710d9e2f683870e121d4463e8a4d0bca0dfc3bd86570ef21b049698366966305240a58bbb02062cc263ec149029631f2969c14f029631ec081834513ce2c0423c8671165d31ee0a7814913f211e42368bb90cde2ec2526c14902960534526810314c10d9e1b1836106ce155c2a78149027e052c2fb83910a66392c45b860b120e23b427186f50e5e1a245dc8103165d0bd638485e506fe316c3bd86570ef21b042f683870ea2053c0a4813f0bee0e440a68c7b09c64b6c17a8bb7144a344c5558d111a1e1e0c19082cf0a66089c23c92d31c361e6c08e80f085eb053c0a4813f05da0bd4758810117d62fb450192d917d14b6e0a7813f029605345968b5916ae27bc5288b5505da0bd496cc783059e14cc11384790f364b4e48488ef0dea1cbc3444c7b8e1217941bf8c5b0ef21b043bd85ed070e1d4430582fd18f54b465ab810117d54b26080858917d93ac60a4814b029a29b40808a509c971e1416785331c961bda63dc657029e052409f814b029a2edc5128d13165a2aac68887830b120b3c29986f7120a241c48685251a1e19bc67d85ad08da22da62dc5ed070e1c243a8814f0292052c2fb8391029a1ed43c092c11ad22edc5128d13165a2aac2d7858925923ac410f82270446086462d8d0f183a31ec6b184e30c5618b43398d1119e233ec299801b08ee017c3544eb182962cb42f683870e121d446898589064205245db85af06920534555814f144a1e0409f85f707224b441bb879b126624249c786c125a6343c271860b1d6234443148cf108ee14c414a4eb182962cb42f683870e121d44689858902922edc2d7814d1556053c51289a70f0204fc29988b70df211dc236872f10523ac2969c13f0f3623bc0a68aab029e28942f9838d08f2149414a860b0a661c1468852d182922edc2d78349029a2aac0a78a250f0217cc1c6813f05960b0c16782c7183a330c6888cb52596343c23c92d10e0a135436086dd1a064e3c682852112014b46305862f109633c44768531116d4b2e2fb83910c56138a964c5ed070e1c243a8814902961ed49608d69165a344c1908bb70b5e0d240a78a250f0217dc1c886570d2e343c32d822708f231ec0a68aab029e28940a48bb7027e0e441bf8209041a016c69f8cc302ee307400c82cb2587022c3d687a49a7f03241618d3f025d4b060a4814b0e221c3474c4d698292052c3858c7d98fa2ef20fcc1f503f1232621983a5074e0ed41fc88c91ad1373e1c883870296053c6e752bf86b619dc10786070ef91a7e0fd86648a5714ac34f86f4a57717f43be44d585ba1acc38344cf899e13541cb52b9881e0fd26ffcdff03914ad61fa847b07ed4ace3a387288cd719ac23f86989dc707848a284230ca23b8c32952b190ee0fa21f8c41107e104f61a5816b027a05a2767c47b10c612bc76784aca55b12fc1d242a986020aa445a52a99d4a16cc1fa52a1a52a31c41b65299873a4c5294bce710745387e2798e1ea51f053c0a58052a51713cc98652878292053453380cd17a94a16278828d26193b6e0a7814900e936466c883bb1db549fe99e8cb8a4f7053c0a4814b00a60fac03a52798e5e348a93bc0f1113a21128e1c3210e8146fe2f985e50c0e146a8bec0c91b0945ce70a8244954312c40624a7d829205345b680c914f9286e0a7814d181a2a8400c8a1aa28b07840b5514384da05a286ec55d0939423e21a8c64a0a300cc016853709160e5a292c22708f2212a28ec2cf0a6603cc292808a8a3314742ef85189fdb14dc2894fdf80ba0d14097422b85a608ac0bb81ba9ef70b3c37a4f7987364722071c0a701c6094c7b6d3ab069e04ec2868f6c81c7029c1aa80e31edf04ec7b6c5b7095d077e2ae933283bb10441d141d983be076418641d783ae0774186435786ae16ec371877c815f02bc02b4f6b88aa0fca709c4f10931198e242866291bf384c46f4f199e323dac21c843d23293dae8d4843523393d7e1ae85c302753d2e2c787509e333ffc7fa84331fed08be11784e29e2702748374f0f8bf216e41d28535072d3c361d383f5074614f42d9858b08fa0e5a3e6c5b10f993c2e5d387409e0f156499947ed8fda21da781c4890d313bfe0b3832902d11bb62df86ec919b1bac466861a9df715bc25747cd8a6e1f3277bc43907d1236e22388da827b0b4c77b40e386aa038c2de813c9df310e41f493a700d13bde11883250619378e6f18d851deb053c0a681a300593bc60a5814d013e4aa2777c4f1268d3bb60a5814d013e02fa774c14f029a00b2773c3991ced3b8e19686450f160e9a770c47f0ce608bc34c48cda6c2233276fc6530c9e121434c4edd8142132c1d383a50956)))) (q (q (ReplayFast.packedGroup 6 0x534555814b165a053c5128149176e020c2f9838d027e0e1c2f6890503ee0b2c16182c7183a330c65a92cb0dae343c3da84790b5e19a43a9870305c239b43608cf10b1214c43514669829a2aac0a58b2d02922edc09f869d0d661ac46818e6d0b0614b47854337804e05240a585f707221e1c3c08d0f0f6a0b26334869683ef009c550890503ee0534555814b165a053c5128149176e020c2f9838d027e0ddc1f388e71b1a1b544938cf10592307400c88931a060cdc38386291056343a164c027154224140fb814f144a020c96582c908f2343a550c149176e052c1a483410f6a1b5c66149058296009c5968149176e0e1c2f68319064232d44828e6c85930534555814b165a053c5128149176e17cc09f837707ce363449386d519e20b8419b8d030b0614b416482948dab363429886ec866f1a743578e6d0b121d020fbc14f144a088c1138c1d2596343a013c083029e052409f814b1d6207dc08083131406009c2e385d50b9a14b429385310a662f845f38bc917d60cdc2b987b50d421ad43cd8223044e2ddc3788be88d6b17cc0a482cb058e2ddc5ce86b305c11a862f9838d029224cc49287630d821c0c34e86af0d6915ce2f985e5071a0dfc36a8900866f05240a58337067a2ea41cac6d70f69009e0a481f70202053c50183131d62052c1ca8b770032088c16585730f6a1a840138be88a570b2c29546a1829e0524501813f0bee0e4434b866f0d422f5c03c8b9108da318c19c8d71258515ce75882cb029e05240808a03062604fc3c0833d0a550e560a481f70202053c5018eb1010604fc0a583870bda15cc1ca836105860b3c1638ba917d62e749658be908f21b5c3da875d0d821b745f385a70ec624c445b92c9120b1ac43a9475d8292052c08086d70f6a053c5018479062617cc1c6813f10321c1470192c917da1c9c305869d1e221d044908923121a22dc3ae85248daf17cc2f2838d06fe1b5c480d2bb0e090e5617883948f1f0e441bf82088ec317941bf86770dc21df2350c5f7072219c434b439583ee04042b9814f0292280c041813f02960e1c2fb85ed07220e5410c822717222fa434b86f10cae19cc3388bc917ae1ed439584770b561d443b292c912010e560fb81010ae6053c0a48a0306263ac404185f3027e1e6c4228925113a1bb45e48395173a1a845f582e10d3a1ac496486b58e822fb2350c1f7020205241ca8b9d1d62053c501813f0ae60c4c422889d0dda2f243788be90f36227c49283870bda1a843a9869d0d6a2f842c184bc872b04fc0fb81010ae60c4c422889d1d620e5407a46a183ee0c4c08080830292052c1c3839125922fb43f087410d4218dc5ce8d19159d1bc62fb83910c5a138a376c01b01e915ce0a487870f0a2fa49658bea872b05240fb8101029e280c75885f70722006c5e483950f0e187c5f4439583ee05240808eb1029e280c00d8bc9001a095418985f3027e052c2fb83770fea044c5bf839517c20e7c55c43958296053455041f782960e1c2f6814d03ee2d643a98395018b1ac435780c48a57006411186f0872b17b41c3814b03ee2d643a9869d02922b8c19d814f13de3ac42fb839116ae0b3c299852b09c62d5411384790ae60e54188830f15fa2c4c3768af50032183c37c89050e6f1eb404646ed870e0e4468c43958296053c4f78479044e14cc16787850d3a04fc3cd87c306ee24243fc839511ce1be47bd860d0c1e2ce4376814b029e27bc0a48ae30be617dc091808b0def00341ed46ed8296255c02485e506fe1b043be86570296053c4f7822702922b8c9a686f716121bb45a3805f10411bde7ef805d0b3207fa2b9c14b03ee2d642f683870e561d42295c5ed070e1d44395829b8bca0dfc2ff92ba83ef05240a58ae306763ac418a829b16ae0b3c299857303ed0b2608f80f083ef1e0c0a5814f13de052457180830bca04fc2fb839106fe3bf416487790f6a16bc0fb860b09c62d5411386811b5507de0a4814b15c616bc3c1814f13de04fc0fb8b55044e11e43cd829512121cdc37c41f78292052c57185af0f06053c4f7813f0bee0e4434b86570eca24b4498893303ee1e6c37c82190e6e2c2445b867308da2d1a164c7830296053c4f78083029204fc2fb86c10592182c37b88fd121229dc3cd821f0432089c57e8b0916aa358c33886570ec21ed2164c6c101063bf43c1814b029e27bc2f98149027e17dc2f6839109c63bcc5aa8681044e183430786350c6e1e6c59c8af516fe2bf449989090ec21bd429582c90f6a1a745a68b130f1e0e7c26d8367814e094c37187e285370c543c1872d0292052c571833b029e27bc75880830be60e3409f85f707220a6c39387b51dfa0d9c27187050e0e3bcc5aa86c10d3a1a041138761125624cc493879b0e820b1c2c08b130e6b1acc5a643678106052c0a789ef05ea367c00d8019167218bc57a42f5829e053417a862f00590bd60a7814d005d0a6e39685e506fe0a6c394877885370c543c1814902962b8c19d814f13de3ac4041813f0bee0e440a686c10dae1b5458d80eb01920b0c70887690d2e2d5411382f70f86210414d40838bca0dfc3848c5b0ef20bd436b86d501060bf40a4814d01d617b41c387090ea2053c09f814b0bee0e445db8a251a262cb45558d0519861e0c2c48321019e149c2d482c3068238043978e090df6138c687822708f2) (q (ReplayFast.packedGroup 6 0x28de0a4814b19862e7c0818b14925f00e41fa49058e5617941bf86070c0a1df2480c14f02922f5c51b805d191923f63018208915f11541fb425f87220dfc12f4893844e1a2241ec22708f222ba418c0a7116a12bc15591be90171d5c36847c98072105c1fa478b84e22d9a3a0c0a71bb61e2c25647398bca0dfc38dc77b0dc3180c3bc43c3829e052c1e146778366059a30fc4ef1a110f0e01c8050859300e41fb41ff887237020fbc1f70e1e1c345f741f799e62eda041c0371db5009e2f9838d029e052409f814b070e17b40a68083004e07dc0838105149227941648ae50f0e089c23c81ff0786195c30f87b50e560cf43a8876515d224ac4978a770af60c54493890d0f5e1d0442585330d3a182c3838ae68c3f0f0c0a5802703ee041c0a481050592187c57246758e3620f230fc14b029e05244f28479044e053452489510be60e342fe86050c0619dc33a870515a201e456e8ae700c237746db8dcd1b52183430786c71cee1e54007851c878705240a5802703ee041c08282c915ca053452485e506fe0f0c3be86df0bfe1b840758ae115aa03347028e010d0237f21e1c61f0d3a07fc0a5802703ee041c0a78149020a27941648ae508f2089c3c3814d14922544041813f070e17b43da872b067a1d4477e8f0915d21a042bd83150e823bcc49189250c0222dc3cd8e571d7e149c29882cb05860f0a30fc1ff0296009c0fb8107029e052408289e505922b9423c82270f0e053452480830be60e341c385ed0ea6187c57487290f6a15ec18a8efd1e120cf434087391de614cc2ff870315cd1ce60a4814d029629242f9813f0f5e0a5453b82c3059e1d8c56a8ae70d82380a30fc5ed070e1d4c2f2837f05371ca43bd41ff804e07dc083814b029204142f2837f0b3a168457087b50d66052c01381f7020a041c0a4859f15ba168433a87b483ef053c0a485f7072207dc4fc81ff08f211dc5dc861f175907fe0a4814f03ee27e40138a4d02962b5c0ff8b31059e14cc14d857d027e1ce43da85a10f92176a39cc29b004e29340ff8b310a6605240a581f715ae15f409f87390bb60b3c0a789f90f9325743b0879f801e2ab23b0ce1b01e91ce6013814903ee16742cf8bb517621bd633a85e506fe1ace36f877c863717fc3be41ff853605240fb802702961bd418d81ff0b3a16845da85730f690a6e0a481f7029617dc1c887870f022ee43da829b09c50c6e0a481f702962b5c0138a4d0be60e3429685270a622ecc5da8bad0ae61ed435992d30e721c1438384d50dba1abc5ca8b9f18fa0c6c16383430f3d1ce635992d302922ee437a814f13f20e441bf860b0c5e2dac00c82cb011a1f24473880b11da066c425816d0cae196c1048b888d6717dc1c886b28deb05240a789f90bee0e4423c847717722eb4359c62909c507fe0138149029607dc56b857d027e22dc41b8923151e009c0a4814b03ee2b5c2be80830be60e340ff869d05eb1c1c2ff870283ff05240a58ad7070e17b48e18bbd0ea61abc25e8bb283ef17b41c381f70ea207fc39541f78d66053c0a580270206279c1648b2f08f2089c0a481ff0f6a1e040fb85a3149a020c09f8c7d0e4e15ec77e8f090d023bcc17a8b31059e14cc14a88b70e72241c37c42f5829e052c4f382f51b3e006c00c8b230c5e2bba359c14f0296009c08189e705922cbc23c8227029207fc3da878103ee168c52680830be60e3409f83870bda195c3b2892f12622434425860b0e561d4463e857b116e14cc59887070d3a24ac4938931027e052c2bd8741116e0c6c2968b110d662ca2164c5f7072220aa0ffc14b004e040c2fb839103fe0b2459741ff83ee052c0138103149a020c2f985e5071a05241bf814d11261bd40ff8b310dae15cc58a80eb019238443b4890083ff195c0a7814b0206279c580805d08f2089c3c389530b46293409f85330ec222dc3d785db106223b43fc826303fe212c7ef808b0c1e03240b9800f18051d860a585f3029e05241c385f70bda15ec2bb854b16662ca43a985fd0cea01e46e68dc50c1a13241e98b228deb009c081814b11262c040fb814f13ce168c52685e5070e17b41bf877d0ec21b0459885330dea15ec59987530d3a3dec36f86e111fa2cac58a87f9019e3f7a449c1f7004e168c0818a4d0bca052c1c385ed07220dfc33b877d0d821d8459885330dea15ec59987530d3a3dec36f92bf0dc223f4595805b162a1fe4067812e8deb009c5268533059e053c0a5810313ce11e4113878703ee168c09f83870bda0e447258295116e183c4838aef0dea1a743a98c7d14b20c6c68c8b108ec317941bf877d029e052c08189e708f2089c3c385a3149a0e340a4813f070e17b41c8814d0dae15cc58a80eb165603241618e010a4e381434081d30df61d4c7048e4718f907de0a58027020605241a4834506821ed458087611629009e01385f7072207dc687882b8d2e19a62fe84e2866f16bc6d141f7829a009c55581f71a2214cc167833702962cb40a78a2502922edc09f83870722089c23c86690caa0c6418e8cb518ae4efc00c8d19183919a60a68aab029e28940a48bb702960d24090811d068a0d043da851d18ea330c14d800d003208ac60e4655844e0ddc4738d8d1042046c0784125844e14cc16783210caa049408f92768cab0c842c48479044e14cc1678295023a19520fbc337004e) (ReplayFast.packedGroup 6 0xdfc10f8219044e2b3c5c88b550c8e07dc338829a83ef053c0a480870202280c1138b55004e052c10f8acf0c922f4432392c9162a0c4c31981f70fc2248c3fa811282430524043810106263ac409f814b070e17b409085c70b9a149c29685330a622f9c5f08ad1179215cc35a87b50f361a8438492c10d5e1d3a090c149010e040475880270c66052c09082c3059e0b1c5d48ad1173a1b5c3da8319162a4b2439392c10fc2248c48c8a77063e169c5f386dd145a1d745aa431f829e05240438101140604fc45b84790ec62d543608a2c86330e1c2f686b104571cac3a74121829e0524043810114060c4c75880270c6617cc09f814b0bee1e943cd83e706ee2434492938b1b1a1b545e481210a5608ac18c82952592161c2c18b7f01ea2f84322800d073e2d541ee860b0fb90c66043810102922ddc5e4814f14060c4c01386330bee0e442e283190d122d543168699063e2c543a181f70cde19c46318bd6863f05240438101004e052c32387a3159d0c6602d8149010e04042f285f70cae10fc2308bd6845704fc043831307ce04840a78149020204945014121829e0524043810114060c4c0138633029611cc23c8b7f16aa19147568b14810f009c0a78149027e052c1c8814d176e2aac5128319010e0c7c2018ad10f0a14cc09092b30e721ed41a486551a1e1754305822b0cd633ea115c13f02922edc0a78a25029a2aac2018ad10f0a14cc18f83190296009c09092b30e721ed41a486551a1e16bc043863308da017c092821f18ae191c58a8589116e248c3a241258f4a1eb40444121829a2aac2018ad10a661e1418f8319029e28940a48bb7027e0494687822708f21954090811d068a0d0428e8c75146e003400c801b183a33c4313822a824b05245db85e5029617dc1c8837f024a0d241a287b518ea19c418d8698824b0534555840315a214cc3c2831f010e0c640a78a25004e18cc09f814b0bee0e442ea860b0d321be43cd8125124a01643228b150f9f16243a246f9829a2aac2018ad10a661e140438319029e28940a48bb7004e18cc09f814b043e086462b8c75104219243388b1519ea1ed42c4874508e616bc5d345d58f0a18cc3e786f91a262424323879b043e315a201c31f010e0c640a78a25029a2aac01386330be60e3409f8aa1080635f4383860b0fba343c3c68629183a00d400c8d9888072a8418f80870632053c512814d155605245db80270c6604fc0a592b30e721ed43c084031a1e089c32a879b0b9a14b44928d030e8a1abc68944038292052c01392b30e722e543da431f810e0c640a68aab004e18cc1b882cf058e2b4465a831f0d62205458a431f829a2aac1678ad1058628dc2f98eb6810f053455585f30d3a021c16182cf146e3adc5684087829e28940438c57043e0c640a68aab027e0c7c2ea85cd0a661e8c56887f515420dda18fc14f144a021c62b821f029a2aac2f98149029617dc4518cf1063e173c2c38583277e2dfc681800d00320e7c55c8c1c863f053c512814d1556021c62b88a319e2087c34e831902922edc2f9813f0f460c7c3f887f50032227460e80f105c20474568878506ed021e34e8319029e28940a68aab02922edc01385f3071a208458a87830b1204941b78223044e3074687878d0c922b4467a853308e6021c09a87f1023e2274078412590422c542c4814f144a05245db80270c6617942fb81251a1e192467a84730fe61eb443e80890806016c02e805f07be31d467d867308bd1fce0a78a25004e208458a81251a1e192467a83190fe6044a092c5890f060c640a78a25029a2aac0a48bb7004e18cc2f9838d027e052c092847915a21c1c550860b102e23b4477890d11ce1e6c5cf82c3183a28dc17086d719e21ed429885af107d208618c80270c8e192c6878cf50b0e20843f980869043053c5128479044e009c31985e50bee1eb443e890d1042100c344805b08720f7c32b845f19f50c66013836906d60c7418c832118ae32d468986471a1e2e5c0a78a2508f2053455580270c6617cc04693bf11ce14b429988ed1a062b44346860b09a92e5e62b8cb5029e28940a68aab071a0e440068019003630746788163172d2ef63a28473174d1f7611384790fb92d9e0a5814f13de2cb4013821f044e2bf43238b5496b319146b448ad88f222b440b4b2b88e620dc4338402818b2d6401392b30d3a18cc0a4814b029a2cac3da80c50292052c56b83490b46053c4f38a4d0be60e340a68c7d1ad215ec39e8919124229dc48687630eca1b0432b87050c16205c597862b0c522d9c5774b59804e4acc34e86330be60e340a7814902960534082810713ca292459587b50e22168419e8a9f15d20c5439f8919124229dc48687630eca1b0432b87050c16205c572862b0c522d9c5664a9f829a052c06242618292052c01392b316561ed4571833b1d621a7409f82ed25820bec3588b13058e0f9c54f826096ab05240a58b5502022fa2516c149029617941bf87790f6a17cc1c687051d62009c0a7814d0d1e18ac314803517662d6400c801f14592ece0a4814b15ea04045bb4b9596ae2e525cfc01901192e562f9838d0e0a053c512814d1556009c347862b0c5230745b3c03500322d666cf8d9d0eae365a5abc5f707221bec599c6030d312cae2f2837f0da61de2568cad11a212c560a4814b1d312b460a4814b25a1))) (q (ReplayFast.packedGroup 6 0x1d843be800d0c0e06ea08fc149010e293406280270c6617941bf85c90b3e16745d88bb5023e04945dc86b30292053c4fc82cf0a6617cc2fb8657112623b447786d50ec205de37b8bac824b17dc1c8866f0d31047e0a485c90c66182c08f868d0c422ee208fc149029e27e452682cf11da1b543138bac818b021c01386330be60e340a78149027e052c0a680c5020615f408289f914c22eec092817705c21c1c3c68bad0c16047c5dc85310f0e205c47686d5116e0b0c2d08395146d05de0928087018a040c0a48105177615f40138633029617dc1c8869d25661ce454f87b518fa16846b483210e8a246453b817706c64b4c3b2862b0cae1a620bbc69d018a021c082810302922eec54f8c7d064215f401386330e8a2484486891914ee052c95987390f6a35a42d08125029e27e42f9838d02ee0d843b186c10e0a182c315811f0d1a2ee20bbc69d018a021c082810302922eec54f8c7d064215f401386330e8a2494491814b25661ce43da8781024a04fc3cd8177068628da0bbc78102920534530814f13f217cc1c6813f07220dfc36a879b175a0d1c3178b890e0a05dc47e4125810e03140818149020a2eec0a68a61029e27e4013814b16d6006409292b30e722a7c3da8d691dd2367a092c087018a04140a48103177617cc1c682f4823f11e423b8bb90c522eb2062c087024a031408f838d0be617fc383420f8f26022a092c14902962cc40838ae6823f021c2f9838d018a1c0a043c5f3071a053c0a58087165a27bc08f8223044e2bd45aa812515a21e343158b570e0904960138087023e052c596814f13de089c5aa812504462bd410c8b0906de0524571814d14a20e341bf8533041e03cc06380c901962c6c5a981770dca0ae2107c087023e2d9c58a814b029e27bc10f8afd004e2cb41138b550c922cfc2c2836b0c661f6c493831f0e8507de08d8123199a03ca092c14b029e27bc1118af5043e2bf40a68a51071a0e44006801b167218b40f081bc823f05240a5808715c60534528814f13de2cb4092811f00b6046c02e805f16122d1c1ee829b06d20c3c589831915a214cc07880270296021c092811f00b60524571814f13de0174584805f168e0f74596829b061e2c4c18c8ad106222bf43238b550f6a098409181f7067618cc3ec87df14ee2434107868d0c1e2eca14dc1490296021c092811f00b62b8c0a789ef00ba2c2402f8b4707ba1ed43c082610246046c596833b029a29442f9838d027e0bb42018ad105361f0c4228a77113a1d8c07986c10a5a1c0c3578b4c880714cc1678a2287bb0e441bf867b04190bb60a58087029e27bc0a683dd14a1083e0a5839106fe1d8c3b286c50cae2c6c0bb820e84c3052c0a7808713de0524571811f02360494596833b029a29444ab813f070e17b438482ed0e9e1ce43da878104c22b4429982cf108a22741f3c79f01e5047e09281f70296021c596814915c60cec0a68a51029e27bc4ab813f070e17b408f870905da1d3c39c87b50f02098456882cf0f4a1eb43cf808a823f05340a5808714a2053c4f7811f07bb255c00793550296021c4ab85fa823f04940fb814b010e2cb40a48ae30676053c4f780270be60e3409f808b11ce047c1ee8ad10e060a6c40c92b3162635fc187837687bb052c0a7808713de07dc0a48ae3029a29442f985e5071a0dfc28e80c70192032c58d8b53056a0ae44188516823f052c0a7808713de07dc04587c514ee239c596814915c60cec0a68a510d820f74568851d0192032c08f8b1b16a61d8c37187b487bb04940a58087165a0524571833b027e0a6c1ee8377061e2c4c369831887bb052c0a487810da61ed214dc14d0296021c52882c3058e2c6c58986d7063104960fb814b010e2cb40a48ae30676053c4f78b15053617142c2858116fe2d341ee81250f6a1c9c1f3843f01161f142018a771abd10fe0a6814b14a2053c4f7801b16720e7c751440387ba052c0438b2d162a0c543c1814915c60cec0a68a51004e18cc2f9838d027e1f1c473892706ee1cfc167869d0e062b421f3c1490296021c571814f13de0e441bf805b00ba2c24106808702960524571814f13de017c5a3805d161204943da83dd03ee2cb401386330cae19cc19b8c7716a904960a58149010e2b8c0a789ef0bca0dfc0928b4707ce0174584867b0f1e24143bd43e7810e052c58a829b0b022d340a4858516fe171459683150f0607dc571833b029a29440a789ef027e34fc58d86d715a20b3c3d287ad0116003400d93b5167104960a58087162a0a6c0a485c5165a0c543c181f715c60cec0a68a51029e27bc09f805f1a7e2c6c36b8ad1059e04921eec14b010e0bf4596429b962a0a6c18fc7090bca0dfc0a4814b162a021c596870d0e361ed214dc14b010e2cb418a878303ee0524571833b029a294401386330be60e3409f87431232248c4928a770f360b0c16782c716362b4458986d70f6a16bc3b188b70d8214b439a870283ef052c0438b2d02922b8c19d814d14a2053c4f780270c6604fc1c885d70b9e11cc23c846d16fe2d545a386490c8a2c5452c81f70e8624943cd82cb059e2bd4568862b0cd507de2f2814902960dfc384870d02431ed4337877a810f021c0fb829b05e2048214dc14f0292021c080802702961e1c3c18b5517da1914323805883ef053c0a480870202280c01385e50296) (q (ReplayFast.packedGroup 6 0x47632e884a820b407482284332055040e0b780f3053a21043ec40c5880e0e8c23e83f2810f1c842da877a804f05240a5811d0f6a021c0818107020a0314013859f15ba167437a8ae0818b1c2439c402782060bc40a4814b018a021c0818105029a041c52482cf0a66053c4f28785004e18cc2f9813f0bee06f40fb8acf0622047c2bd85790aee2ba456d8adf0c8a0484572411f924a18cc0a4813f0296176c3a1811f15d107de0a5814f0292279409f81f70bb611cc23c8adb0c922b920fbc149029608620dec0c5010e040c0828149029a052c0838a49059e053c4f28785004e04fc0fb8acf037a08662bd857915d2192c56d41bd829605240438103020e04fc0628785020a053c4f2814d14920b3c0fb8acf023a1ed429980270c6617941c6839106fe06f4574811f107e24343238ae5044e20f44568219052a195c3058acd061e1df456981630c0e06e20fbc311043e1e6a0dec0c5010e040c0828149029a052c0838a49059e14cc0a789e50f0a009c319813f062a1d0c3cd8923044e087c45b8ae5159e11cc3248ada823b03140438103020a05240a6814b020e29241678533029e27943c280270c6604fc38885a1067a0474574857b062a1d0c4918925116e1e6c2398479043e2b6c5728649159d0476081833d010e03140828149029a052c0838a49059e053c4f28785004e18cc2f9813f0bee04742bc857715b62b7c322864b15ca2b3c18881218fba182c3068bc515b10476013808702060414083811f067a16843888755018a05240a6814b14920b3c2998951029e27943c2838d027e0e1c1bf87af0bb629dc70d87630d821b143618ad515c204843cf80f3018e0472090c149029a052c5248951029e27942f985e50a2e031c1f3411f8296053c0a489e508e611e456d864515c9047615a872b0e81040e0628785010e009c0a78149027e052c5268533059e0474959811f020615f44fc87390f6a16840bb80870292052c013811d2566047c08187390f6a16844ae814f13f215f434e80c5149a14cc3c28633027e04842398b2b116e157c1f089071ef620a475f4121810e047c08181490296009c08e92b30e721ed42d0857d018a293416785330f0a2ebc09082e10292053c4fc813f177211e433a412581ea12f454787da824305244ae814f0f3e27e208fc0870296053c4f38a4d023e003c4a98aac823f05240a58027023a4acc39c87b5010e2b5c2d1814f13ce1a740628a4d059e14cc3c28633027e047c0908b2f024a0dac10f8afb0c92191c5928bbd18f904960a5813f149a053c4f3814915ae168c0908b2f06920984239822b16b22c92090c22708f2098208fc027023a4acc043854f0a961ae4772411d829e052c043811f0206279c52681210af215dc594811d00320494577411d810e047c081814b029e279c08e8b2f08f2089c0628a4d059e14cc0de811b01e61cdc3ef412582962c940a789e7003604943138b22837b053c0a589e708f2089c1664125829e052c4f385f30bee003400d936d164504860a7814b010e047c08189e7023a2cbc23c822712a6168c0628a4d059e14cc3c2813f0bb6098c3cf81f7011504760a7814b010e047c08189e70b46031452682cf0a661e1401386330bca052409f837f05ea047457781210bb620fc45b8e1b10fa248c0de8afb043e10145928645024a31f452c87090e160a543da83450ef619c458041bd85ea053c0a589e7149a0b3c2998633071a0e443238c7d110e2c440b180f5001a006c0de862d1645049617a8633029619243228a590e8631f2090c087023e040c0a5811d15de053c4f380c5149a0b3c3c28027029211cc2368477164a2c9c59186490c5a2bec092821f0f6a0d2414d822a823b009c043810305ea053c0a589e70b46031452682cf0a661e142f28149027e0dfc176847308da2c94593864518fa0474384870b02410476081814b029e279c09f8a4d0b460bd41768473164a191463e864914b20064111863304561d0c08e891f113a03ca17ac14b0af615e463e864516490bb600c822304c307dc2ed8263011508ae0a7814b13ce18cc09f85cf08e62c94324864514b231f43cd89250e85047e0628087149a0b3c2998027029e05240a589f915ae15f408f8b6b00320984115847308f22ebc5dc82e18c92225c56742618292047c5b5814f13f2031404380270bca0dfc130847308f231ec5d78bb90ef619143944261949a05240a789f90032052c56b857d059e14cc3c286330bca04fc1bf876111de176c2cf8bb104322ee4092866f063508663078816823f05240a789f9004e052c2fb8391023e4b4c10f8219159e2e243248baf08e608ac31086710d31047e043814902962b5c2be814f13f2031452682cf0a661e140138633027e047c3da85a102ee2eb4130829b045611cc23c846d175e2ee45d886490c8a3b845678c7d17120c743a18347051108ae043814902961ed414d85a115ae15f40628a4d0a661e140138633027e0e1c2f688b712461f841158c7c85370e1c2f687090e9e35a2130c149029e27e409f860b0c5a09820bbc01b08ee19d208fc0870292052c56b857d029e27e40628a4d059e14cc3c280270c6604fc08f81770c161884130c8ad177105de0a4814f13f217cc09f85f7072209845dc869918f6176c70d87610dda05da130c6330bca0e3409f839106fe11e441e85db0cae) (ReplayFast.packedGroup 6 0x1bee37d86b698f712c4584d2df060e090c584871698ef0a445b14c7585224a2a631c55d0ab6484a62dc4ef18b310cc52f438f88660e3a62bc55d242530760f0937297df15243e44beb846e026a5f0c5bb0eed2f5e949849897a30df441740af83c2451420b80ae97932c048934bc584aa060497c4bbd86ba1df25ddc1cb0ca12ee66019306962b1d1c58a92b2976b0bdc5da4bb78e8e1af25dac28f14fd2ece9948a70976306940b34baf96023e825d6c11b021d2ea616f93b0973f07ec0e44afd830e0672530c28d05f2298231ec2f915f9062e0c5863c973b0bf49ad4737813e1cda5cbc09f1fed2c960508b24972b028404e90c897230a445c44b3182362cc43ce4b8983a22802555c11b15561e722edd36b2502176a5bfc09f21a12dde9bb863e96d7027c04e909096cf027c7894b5b813e46a25acc09d013e42325abc1f31be52d5604e90b896a7027483d4b4d813a433a5a3c09d1f952cfe04e90bc9673027c8784b318fa6035a1d7d29b03960eba499c09d1f851ece9c7812f0f6624ca597c09d013e424a516c09f14592cb659680a3235a180c8d44b2da1722cae30190bc965307d46f74b27813e43a2592c09d21892c8e746817296274c6c5894b1b82364e0258ac72306a21df20c5c72d03152c4e1468e41191605ca588c2dd1d652c2639682550d792c0617b828d25112b569ab927c8f27062456a47418f26028c3a04afda6ae4d6a57dc09d1f8d2bd6088810895df027c4484ae9851a45ca573c1f316b52b6e04f91b495b3027c7fc4425883a109256bc1d103892b566018c4895a710e490c47eda59e1fb40874815902a0912568c1f319f12b3e21c8ebc8f874d543e1436d83fa0db2566c491031d237e04f90e6811f023c029436d91be0db255cc2f904892aae3f4810e95430bdc93e47e78fce4cca54fc28d260d1fce17b87f294ff07cc9a04a6183ea4d0252cc1d1075d211604f88449447027c51148ad915a0294053905c919713c41cc88ca94a310d419d92b0949b0d3c09c4a37a12e028c8c248978142225a516c09d2109289621a8d33116108663408218944702848d149ef813e46124f3c4dd1161279604e80a12131255e04e90b492a7027484b495183ce34f2492d3010e7d248e27887ee8be3074417b83af0be24baa489c1191d35242624e80d7020e0912483c1ef1135241621a8a5e9157028445548fd85f20722477c09d2175228e05088a291a7027483141278732049c35a48b7a6c21ad2456d0eb014641923efc11b0fbd22ae04e90c0914702748324897813a3942449c0a1236d224605091b0910f1da43954845813a420241ec09f21c920c635a92cd1c2520a62ae82fb1951138e11a84e290370e642fd4031876a00c20cdc19b103623ba410c40325f61cfa40cc0a1013e461a40ac10f0fd620e2409d39f19711b5e00286d707ed1fd627c82911dad1fce0f98a7e8fe30b9408747e1873210f40fe8b5a8fbf13e406b47dd87322ab23edc43d03f6046c6ff47c58d021a7a3cbc28d030e1e5c0af403180fa00c23e1c825197d1ed60fd843d11551e963b380688e4f4d8439347a387324d52231c1d108c51e7e17b91928e4f12c43934793813e41723c7d29f1ce1002e00583768e7f062439f478d873213c467b47619a9620ca3aed3691af51d16047802c8e870e043634741813a417239fc28d02e51ce642f88950a2d1be627886f90d691cde04e90888e6b027486647279ce20e8238dc09d20bd1c3625892988e0f0a4462c46f9a59a127237bc4d10dc51bd60028dce8ddb0bec97646e387960e822cec4f1073216721b7c55b06dd1b76278855b268d1b5e00286d68433199410c8cf88daf023c1ac85b700e91b562ae929886b300141ac46c789e20eca1acc08f255e01d41ac81388a3b13c46f084110852147449746b589e20ec2359c5dd0bce1452212c425072d1ac62ad8db9259d1abe11586188d4706240c38f248d430ab407446898652079201ec53b0a6e02fc01e802e80a3052c0a780508cf7044408646758e5e1c5a339d30b093119c61a5830c87c3102c1f0466f8dd6244a32ac71f064e1d3a325c3f7256a3b2a323c5b7026d19160a6814b017908b6116809a8c570d6c3bd41e383c6076c186462985ee4bb2310c2ab04c1176e0fa8d4e8baf07d467c45d5814e093a2dfd2b50b7e11822e7c2fd24f91736277836a8b9313c41b545a38b16164c1fa4585831216122cec003112a1fba2c2c29702e62bfc3bf457b84b2390a2bcc0a50a0e130c25545738072113420583f28a57141c255451d8a924d1a28bc3b309ab10a468683f688e7028477d443f8ade3b2476783f6882b15243f144078ab64b72201c2591ce90fc62ac929887cf0bdc70a92ea87c310541cb43dd807215bc76487c9082a382a1cac1110396015a1b7c891266506c60fa81b086d70e7446941258a5a04921b4c78711590d8e0a387dc86c30504351433d9e1a0fca115c2270455047610d811c86770e64001431f881e4aa218dc00524f50c661638eae80870e64021431587924ab2188c03907e10bd62c487e083ef028c0fb408786a2021a176c53f09a90b861cc8f78859b029c255429b8b2e3a8214ac6c70c350986051824e845711e404488ff112508a600280f71786204c072421f89f20ec210ccc71101907de156824e837b163c3a741218452081a08fc1e102cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3afc02381cb06fe048409f8ea71c7a36f40f9829303d6207c0e082f71de2398a0f5c1f3029e05240a6929f250234c40b8827f030203ac77484dd03d6363a149ce3d03e6053c0a4814d1bea046c52d89f7038a207c412928126aa05c400781811dd2363a0f5c3b1003e00744ee413f942e011c1bf81210bca17dc22d813f039607ac2a48ceb05ee3bc46d641eb804e011c1c3837f141d04fe0e5813f086a38dc65f8825258a07ac50b92ce83d715247788e98827f072c14989e9142e22241628b7b1d160c4c19c81f303d621bc71b929f029205342008cb91ae6053c0a4813f029a0ed400d84771b0e023401a88e702c60ddc1638b9893d305240a58b0300ba2b72149c1cb029e05240a589fd13d20a4c50bc3f9251d0a4e080888880a70e440a7814b00a60fe42f285f708b23b6c1bf820903960a4c75a8ecd1cea3752149c5e50bee116414981ff1d1a36da149c149029a3a9c71e8dbd087a07f45498b8d0526032498c8df4941b319c506805f170d27ee778804682c317942f68ea0808f072c0a7814b070e0e440f28047142e058446383a700a600dc4fd8391071a351c0db825f0be617942fb83db08b617fc2fe8d0b1b9a3b346cb8eb51c9210d40f98bfc9b9b342c2f285f708b63afc76785f30bca05240a68dcd01ce132c2894bfd829e05345498a1100322ff26e6c5f30bca0e341bf851b05722e8c1c18de49747046c0a492871745351e2f985f71d9527ee0a7814b00a600dc4fd8a1704be231c1da85f30bca0e340a485f7072205341e6802d08b606e4303860502f61c1434c80e50c9a1d1c6a38ec71b9a3bac6fe81fb1d66109a6a3c6050c0e17942fb845b0292351c7668dd51d6a3c147028f01086a1bac08d8bda9a8f46fc30385e50bee116c12f8d471d723b3e21e8eb31d4d3ae63038ecf19723ae475d81fb19231bac6484ecf90b2376694d8d1c9a8f17942fb845b1b7a36dc6ee8da11bb23acc37584f91a8d285e0a7814b000a014a480c14f0292285c4804d0b9a163692759c433087236da750c5711d31189e0a7814d005e189c0164b0b96160712531c4351971058602381cb029e053470c928f000a00dc6d98ea1004e0b940e3881d25de058400486451b160954531802c82c33acc0b04ea19d12152470c85f3029e17dc0a68ea10012362c017928d00593a865288e809b37039c24f80be93f717942f6857513f5011e1c8838703ca108c02383f91d42362c744814f029a00bc1da8e811b3623ac6d984291db53a861c8838703ca108c70c80091d412aa61c6839115513a860e583f9070e0e440f284231d120e6c001935510ee20947504ecb8c020f6a75fc39907363a9a75bc43d07653ace12a86449d63007c4f14317829e052418b4eaf82c619125c5c1f302e1283e778830293f7009c1c3837f06110c5e18b8b8b141e018c4fd4b8b829e05245c54ead8bca053c0a485f700e601d410284589d434b3c0e3854905ca009a74cc38706fe134a685cdd51b0636a40fa8d0b15213a3673a8dd51b5239de0fa8433058939d621a81ff058a07cc72444d38606009a07cc0f909a602fa738c4d109ae0e5a736d3291c2509960d0826502d1395e0bd824e9cab136435d4c578b6a1f8a429c7051d6614fc25544b990ea12e2417c77d105e16ec3f1453b8a761504255484b834a05a23a7c1630d7917661aa80e9026d172e196874e8a5f14bc00e86131caa022a1e0c3c118ae48221e0c55b0abe487a1b9c3a907810d962ec837306ca172c32c884b10a61d92728c55b0215392e2a484ae9c8f00e498c467185a219c270ac2f7057538461ce93548b171d1c95987250b6a162c2b84cd1985a4a0494f84ef051e33447144e099c2a115a04cc099036a0f3c01a4e01a052157c8204b819702157c2ae91149be72adc27891109ac7029c25641f789ce143c15681f7017203aa324c6491ac537be4378de791ae31526b4c4f31ad2035a16dc2db01c9370604f824a9b7303dc07345958d1e0cc6328864d066216543a74da38b1614d42d883969b1b36341d24d9f891219326ccc5590e2536361d387cd095935fe0f981fb22ed35f608c80689ae309ec0b44629873618a2414c39d10511f2e2d687ca9a0b0e6c024403d8a6a00f25e2c39b000504962c1812486d3051c1b443638f0e0d8a0cbc399032d0d863c0836095eb1e0c9c9411d88d6047236ec4350db92ba60b58bc502cd2abe30392108ec30a443b04325864a0c0a391c7470e4502f657a80bc8f3b0a34278879d155e34145744d6989ee223424e4d5f839628026a5c11104aa030a69fd063014643a269ed1950146429268cd1a5014642d2057c005015d344e04f809d210534460d1811e87f7216c42f92df269a0fea339c4ef0ce5194e39686529a1f0df418146538396194a686c09d2149342604e906083171a040c586149a0b1f4c08380d68ec31d8413a4d03813e46b267dc09f234933de35e86b704aa1ba41208c2f985e1b3a67ac09f233933963a3865291d3027c8cf46738ce612644468895250220ec4748e4281eb339407a4cf3a52a4bc494d92df11e52c8e0fa81c291d3095411f8b228ce713bc33992f2838723a412a8243106620d4940929b038605c2474c16902d606040e588e902e133c62799210999b16ec3154cc388663bba34bc2390d2d32d62778498991b180c5b54c7b98f64cca63ec6072221) (ReplayFast.packedGroup 6 0x2e32028c0111de2287a008c5f3029e17dc0a6808d0a92020c092801100a208240028e8f06363a62092c8890072105c6e781251de23972092c08d0a921392041c1250852058c74480831b6610d47404163824a10a404685490591049650781251d121e6494d808d0a92009c1728e450785049644483f9178a29f2046c08d1b6600dc1818124811b134c0468e8f14b6016c12484d311120fe40b192dd1d11134e26984db1b65134e444803700a2004420b8e97039600040468e8f07f2052c0a680a1017e133474e92791d46134c7788dce89b70234747888907f2296c2f9814f0bee053408d80a106063a243f682f71cba0c6e7788e19141a00bc31383d286070234747828381421f42124c11b0492286c1728aa50ade009a124c08d1d1e05241c3837f12d215bc552830912b902ce26682710d79023605985ed011a12442f28570824b004402840b3811a124401382e50166027c0b040b3892217cc0a585ed029a191405f82550962136c48582711cb9023601c80070636362c181802705ca222420b8a5b029e05240a583870bda0534017802d0de209245368a0315c62fa423c8227011a1f1c9c580b317da1d4c34e8125013e3972092c8150fce0a0c0924249849236cc08d8a5a86370924181839d1b66009c1728a5b029e052450d811b00fe280a124c303004e0b942488a5b044217cc2f28149029a3a0428a84f115862f9c0648cdf261a397412492a286072c6c1818db306364a8a181c03900a2072c444841714b6053c0a4838706fe373c5c38d8b00fe3bc472e830302360bdc4fc4b87829e053477a802d1c6606040f992bd197d2c6e1ce8aac96072b540fa879505ca322256ec03b1ed522260a7814b00b222240084aab83f62f02552c2fd1d4528360048a0c8dcb053c0a586e48cf32fd4714425f8bca17dc12f80830cf2116252dc22114b600e46fa814f0296004402c83f9006e36845528e05087207b2552c22114b600e40a7814b002201640028df507f2053405f84b10d6237dc11085f30bca180c28d8e4b25d1296e110814f0296014452d8dec8673028419c4a7d90ee2dea52dc1990021287e0a7814b033205824f4c5f30bda4ef2007c00f13d207f46cb4a1b844236cc5558dec942f13c439c4a118312056a507c14f02960e6475f81991d01283619c8d8a940b05d499e83b094030e644fecc0302e11e4621c8bd884431e440518221004e05240a680e513f7091c32249f7980e30dc0318b7c93d3053c0a48a0c93bf21bc43b92810f4e34c49ad88bf84fe0b9445a413f827e4d6a3c8c791029e052c45f816103323972436c64510da02fa45fc0a506721e4472e488980724a3a269c38706fe15bc269479189ca088611080a50292052c0a68d9a8dcb004402c44e5847a3a621bbc8bf10650ce60a5814d099602fa189c4cb09cd0b1e20783a2856300240c38790844302741108149029a027407286e501cd08862f985e50292053427242098ab63a220ffc181076a0f920b1c39b1d1100560f9936e80230044303801480a7363c0298ea6802b005401b816283a7074c66480cb1741074e06680c9178d058e0088ead002904860fd8928808f10e40fd8c54802b27ec00a804719da0582023c25f008d014e0298ec6808f17cc2f2851b0bee116c02380111dea072c30083db0c0a04840b18317058a0c4c1d181d307f2014c77581ff1d8d074e1bf838d056a36246c28c531b39058e2f985e50a3617dc22d837f071a0ad46de8da11b5a37746ea8eb318a504862f285f708b60dfc1c682b51cc236dc75d8df11d6a0b1414881fb18cd005602380111dea05441c6838707220dfc00a825f0c0204846f18da103a6014c6f84121829a052400280e70be617942898011008e097c3008ef50bca17dc22d81210be63bd42fb860107b6126c2f985f707b60c4c18b8db2824317cc2fb83db09363a02029c5f30bca17dc1dd845b07b60c5a00ac04700223bd42f985e5071a17dc1bf80c7056a00547318d891b5a39e43008e6b08b6146c73083db077610d427c8d24802b011c0088ef5002a3aec1488d5e802b031c2f985e5029e05242fb845b0a36005402984351da60a4427c822080a717cc06385e50a362e8a00ac5f3018e179428d8005029e05346c18ddd052213e45528a1f00323abc6084011839627ec00a80111c5a37940298e5305222802029c015002237944fd8e2d1c7a38dc0b18da9086a3a642a48a5105ee2c6a00ac9fb00a600141c6814906fe053407280e70dca0aca008c9fb00a6072c2f285f706fe00446fa8df11bd2005470681630242116c6d081f3086a0b1a0b1c5e5029e05242fb839106fe180c22c820900f1005614781eb006e3682008c9fb071a0dfc1588011008e014c4fd8005039617cc0a785f7029a191412a8163005a38541ed8e611b1239ac1dd819314fa286a008c053000a19144fd8339039600442fe8e610bca053c0a485f707220dfc22c82091ce601e40fa8eb3058d004612a81cb1c29003e0a7814d002228140078a788023053c0a680150022277a19cc9fb00a600147448bf725aa0582189ce930776362a163c14f029205340e28a9314222e3440f929f19720ecc1da801b019600bc6c242c5858a3a9c7598eb4858b10d421e8ecc852705240a68a93171a2ff48be41eb997e04fe9418d3080a704fc029814f029201cc33c8074827f)) (q (ReplayFast.packedGroup 6 0x15bc1f742c7881e17441634ce7887237ac77b4cdf881e3a9418f8cc68c9312143244ccb973e07ec6f3881e999307ec47e4cc7874e0e8c23e833c995f02e401a40af807202bc0034c8984f6030a041c43d058e103c1da8083198d319e2ac934298c31d1c3274c5d8e22199a017c0f7005d109600284248edf15fc3b744ed8d9213b2609c477106d30261d4846908812ac658c8b4b0d922d423b7c46f07fd0e2e3b5876f0e0a0e2c34c471d8f021c722d7c3450b5d0d4e10b801906a528fe7a490fb0326434a514c39921e90e061c0821e943b1e046d549e38b4a169c61c40d181a20d0c19f8c08905711bc2bf8a0c8e3f1c7c7588a288e3f007400c8ab0819328fc4ff89e3143a0d1c06485ae89db0d0c27644ff84fa13fa246c71f1e950d261a487628477123411d882a8a2b17842f7851487c7304c1f14c5387f24a5a1cfcde103ba4cc423e839e8dcf14fc17686ad049d021e45a86e70c06021a608c1fd25410bfe13582fe8d7b15bc35c45118e3e1af2284c5090a22053a601c5ff07b52ff62fd843d195d2fd622783f281f7029428380fb01d12fb607b80e497d3050c0a08e5097cf02745e180f70c0e17e47f683a497af00e41034bc789e62f5c6bd4bc584e2093a5d3c2711747094412782e504fe04fa5d0c28d0f1123ee3bf80d70fae23ea5ccc26d04a204f41274b878a9228925b4c2f716812b8e1368620958716c42ba4aa985ee2aa21d6c43507590aee17c82ba95530004679409b87b2026c2438650954b10d46e183a695034d849628d7494fb0a446b44a798b6e18e2536c11909ba03b2532d0fd0c064402078c2c3019a03c22f9c1450be50c5e191831694b71ebc45084fc94af16cc23d814e91ff0e743ca46a1800a1a8243cc03906050e7e149839f0ada0fd2413c42302510af602182bd04e91b6e25684ab0ac614140a7432b85ae1b6c311882685bf091c70742d991fe05c20ddc2df037509f643c892c84bf03dc019802d09160f4a05fc0f7095a12ac06080bf0a1a0cac2c8827d05b2097a519c43318c238ea50fd26904b2449a480d10704b2486a47fc06100451ece9d6900a8dcb15bc256435d81c607da09cc35d02710cce2d3890081bb0c8c1a580dc837b06f42e5833301850a76160816f053906be0a28583035d066e23a801d0c22066a2d7c5af00c6197c3d9411d823a018c1a286e4889311ac32e811d26f61122354c3410b5a04ba292c01b058614c4079420d86f20e141064375898a0e9a1b8c52511fe17b2107c6a906e20dd41074a1b899a34d23e7c3210f9d283e0a18589174e0bd2316c2390c5a3c0a506c52910590f261e483a494070ea422149fb85f2475a4fcc5b7027527a62d687b085c70b8c2a393b08273170c09c40db81b6001a4b4c5931217120c0a749018d921d8a457c8af12022a040678a78920303240658c10915f2dd452b80cd16d11e1e3c38a328bdb11e42f648898a1612ba436cd7f1fd5200e191834d02991fb672b81688f9b156497447c7a5be4c9c183824326661a9438b470f9d4a4ae40b182c686371c3c0e34311a6620c6c188475982c60fd2103c411040d1c1e21981f516811a6e1cc869b1c511bd614b84f901a91bc638382748dcb332c09746bd893e1af233cc1891ea919c68c4864b8776460a322c5bd0a25189e839907f09de41da2fcc5bd01ca14622fbc187001228022ecc5d90275159e2b383f48be7149c41b45ed844e022a2f2c0a10996003a272cd4f09b7046c9ca44d38b6e16f43f144cf82ea128e9b480d688bf10e46f783e888b702746dc443f85fa1d620d5c4ef106620e494f93290cf1069e0d381ab02991096264800e87c3200c0e343c38a6a144a1cbc5591d790e460f98dfe801f003c255438d82e20e1e99e83b286ff15cc2b3814e86bf0c8c0a6400f801e363219ec00f1ce10ce6007864a8637003c6d14317801e19c2186c00f08490c0e007843e858b003c1f041e3801e078a149c00f099d075e00781d683b3003c0ec425f801e4142124c00f0f9904f6007813c8443003c76e4209801e3c3a103c00f06790096007802483cb003c25141b7801e17e20b1c00f06bd05860078a64829f003c1cb414d801e0c320a5cd7b1c72353a0a4cce706d504961568252811b00ec457408398e24a6c21e81fb0d3e0714008c67f1775003e008814b029e066400740539df615bc00283f6801f003c75f8aac80a310d45bd402788663b0a007c0510022052c0a781990dca108c37a800f00a200441c6814b070e0534436400f80a6009c02880110296053c0cc86e50846373c00289fb00a200440a5814f03321b942118dcf000a003c0a6824f06723bb413889e9005e097c55440538022052c0a781990bca17b419c8570801f004419c85e50bda00440a5814f03320e44372842300a215c40138dcf02c200141bf808d00b6081c110838d0bee053432280bf04e2091c4f4802f036e014c22f808303e6003c162829280a70144008814b029e066437284231b9e0534002864502c209c405f89e9005e17942f6857100b617dc2fe845b00a6240418b855b1b223aaa046c0510022052c0a781990dca108c52d82210be617941c385ed072202346d28dbd1ba20ce46e28db70a2a13c40f281d10ae2156c62e408d80a200440a5814f03321b9421180371b9d0146008833900a1020e52d81491c7a392421c811b03f6) (q (ReplayFast.packedGroup 6 0x89c3be812f0e4a1c8c055804f0da616c423284870a36031c06880df069e05341098147039a30fc6278c2b182e2bdc54387810a520b0c61b85ab035d073651a87cf15e5051e48f8921113a24343468c29150a282c2928c14825f182c319870909260d6c2dd814f0a36119424380c7009e034606885c5025e2394493873d186e16b45be412f825e16b45048817186904be5bc885516c903460688af1184a282461a8c31186e1624294836881a304bc0688c4b180e04745be412f96e62ffc08e8c3c81a3034451a89dd123214a43fc8b6d17f63f7c50340c980321d1c35b86230e8e1adc00c86ff0df6193413c8bb705ba17f43be80c90812053c2b6810386be278495940c98e8e2edc35b82dd00321bec30085fd044e182c32682790c661a7438481cd025e119424380c906b603440818c3316ea309c61d8c450b5a0a22081c1030b4a16a45b8410382062cd461b8c4b1856301c4fb83a90891040e6078b7317fe30c419f8c3c81a305040a389f4819304bc23280190bfa07343a38bb70d6e0b7437d8601044e182c32682790c661a7438487250156013c06882b313c6032414e878302061b245768c0d1666303a081c10318810ace6198c47184e30ec6228c4306ca16ac144c52913b904be00c85fd039a0a243a3864d0df61df45db86b705ba180411386ff0c1609e4319869d0e12053c2cd85b50e4a013c05580d10192078c026830100f20acc6198b751802310c78c812f02390ace14e8af515f21b24576429d989e1b2460b42898e8e2edc35b82dd04f21c8c14492b2839b00643a3864d09261c943918773039a3b12113c2df1c1e0d2c15940ab869a009200cc7470c9a2edc35b8019162202ac20b8bb70e8e1adc16e8279044e0a261a881e2844f2edc13c87470d6e0b7469a8a12842f2c5c3648b3c825f0a4467b40ab8e8e1adc5db82dd00321c14588864d0e46177c2f3869280331d1c32686b70dfa0c345db874704f21934055801881e3148451a891914ee1fe442088a10ec6085c0788141019e04bc4ee8501053a10bc64a40f18f062bac5f980f117b9085e3c18cd5164203c467440ab81562fda0cdc2270335022651a8af512422d1458389ed15c22cdc3d68063042e11dc04441d386520b740a683350d3a0b2c0e98bdf1aa6354466b8b4b02821e0c3e7822505820c8414442cb85960b0418b876316a232746ac8d5706420a7442181430f0d0c5e495892d124e210c14e8b0505ea326a165ccdd174a31a42d78cce83a70ca416e814d066a1a7402681d316322bd466d41d3819e0b044ff8adf17ca2f8c11388988193074c61d8c0f16e6033c06441d382061d8c4958931124e1ff451a8c45182e2df44fb8c37019e1aa2081cc47189e30e46268af90a421e0c078c46b141d00665db87470d6e09e419482dd0c9a1bf450e814d0eda1c8c39285b10b3617843038bcd009e163452b834f10060c5c19a86c10c661a7438481d3003203240788763188e2a246278c39189a149c0a2840081e324ac4968927113a28d46228a8701e2305a064cc4116e62ffc2d78c3080331b043848361028a040c006801f0032300c0268a2b144e28c451786790191040e16583490c9e03cc3ec8a770ec62eac0818b928c9f149c2968bde86930b2c327865b069224b444e80f30a4e14b46a0465b8596352464a8cd50a4e040a327c2cb0c9e196c031812f0ff6227442180f3053a149c2968cd68cb72c3c6588c9d195a1e0c296846b035d193e1a485af125a227407985270a5a325a1b0c3611492292c52785af14a90d863278361152a2b042d78a6886c3050c2c186950ed60d842908ac50b5e2a5a327c143157a2afc5498aa315760c8432d82170c9d1dae2358ac90b5e2a6a1b0c9dd06c22b2a34ac69514d5074e5db87470d6e09e419482dd0c9a1bf43b58a1d029a1db439185b10c06181c02681d28d2b29cc5378a670cf311ac59a440188d627720e9c279176e0ca43a386b705ba0534392834f062e1c8c2c68a5710060b9403c8bd10802074c3a7811e83a706e421188af0d2a00d40e98a3f003e19e43ed4bd1976e1d1c35b82dd0e4a200c13c8329029a0d3c03c87230a920b941fc81cb084633ac804476b8812104c0a7856d0ed61c8a3edcf851f521f6c7924b358a422772599c529141d28d62c0873c93bb1e0c2c089dc943b076c13c49e186fa2782509c7290e4a16d42b885e70bd21634382864d0ed208d434c46958d2a120c6cf49e184e20c924eec837124e1cf24edc1470a46304a078c52101e11df62ee858d16290cfe067811c85330b040b7833f05310d6e1ad802483370b040b7819a8ee71c8c2c693a88da716342d8814e8d2b150c1e9435f8e464acc3b9835e819328d40648a12880310044f089db00c6277227fc39d1c390e2e5e8869886471b2427f84ec84f32edc138827906460e2a327c2c114390e2e67287470c9e121435b838b0b1a053c29c86939a6a105c2b8438b976e09e43a3864f0d6e0b7439192b306a2053434986d30ef90c8e67287470c9e121435b8bb705ba177c19187230ee60e2c34a814c8647177c67287470c9e121435b8bb705ba16d4392861d0e0a343c5994247848e0c8c60d4121873210f409041b3879a389459a81b3195d021e156850f010d0bb62198d331add021e2ea87e3059a021c2ff82ec99e716c428d85e70ae933b60fe84e48ba3) (ReplayFast.packedGroup 6 0xe641ce91cb0a6a358c1fa803b056d196e1f5853507320e746fd91ca856f0e641ce91cb0a0e425428291d523060a442f7900708c204dc08d895b0c0a0ada32ac8f718fe4a621b5c36b19fa1a6a328c41f06e907960a781e50a1a12ba325c2fd0c95193e9a687a70b15192e2ae87a8859715a4165462d882610240a7462785fa1e7a298c2970b322bfc36841a19fe607cc89d4177833e06840a641458a6205140bb45ad8b5a1102312c859111e188e35a8cfd1c2505660ac92e2899f046c0f984ce8c3b13bc45845c7a2b215648a644d389a629320adc1d102b5171612a86aa8b6b33040a745af911a184c487437b84aa09fc2ea40158312005209dc0f70d4101ae07b802f006608dc03581b906f604ea2d5c7a31021168e17b88148b1b07449829283038d162e9ad84951a611606277857190364ca486e452f887a338c5cf4525851e0be409f451389de1ce2280c4dd170d12ee0fe84db153d124e27880d684bf15e412f42bb84b20aea20dc41b07410b7e12a8e0705bd0ea62d283a90a46296a246d04f245610d4926448b882e2b7223cc1f313f911de21c81fb168111d637586cc88b310f402144498866010a150c1af029a099c150824e86e7101c87d83730bfa17fc87e910103f220f2203c005018a07742088de10eb21006002933103ba37841cfc5a30a7a0dfe229814e86e743ec30090d286e30bf4665436f88222b721b4c451029d0d960fd835e86c310441d0435f95ae35dc636435b86b646ec2af91a286b7156c2ae91ae86671f5419943538dd613cc1488c2f1a2d08660fa8218869b0a345c442bb83a20aea1a4c8a109f50c061478300867f046c53e433389e60a4406b4329a69a3412192c55b159d0c8e67c928111fd0c5e46b8664861b15240464301a5ee340217fc09d21290bd61fc86b081130bd40448fe485eb07cc0fd91528597158c0a742c38776064c428829485670014074429d8752148c1df4299813e2e62144c1950012057a0dec58f037909e62c5801884c300e41cf42358b4e0c8a115c39917f9089e3258f62844b16945014223818e37ca10bc4770a5d083e1cc879c83c7169460441db8ada0dfa07cc09d01f100f6002803c83a70d0c19941cd84e239520d7c09f05fd066e193848c82e314f44b441618b1e1952092c0a30249051e2e18bbc82870e6c203412f87360dba08ec39b25ad040e463842303c2047c316865081e308c46a24029891600a45f540e180921e9c68e40df83e610d40b8939b16f5034613080b901c9032694f83b1250213dc06a801f02e502a6072851a811716e422c408983ea4042027c627009e459c278917a809f13cc27c915c80331d1c35b8279003208d4027861d0cd5013e13c8019176e0ca43a386b705ba08d40a680890d1e1dc439186030e0a2c442f385df009d022613c8019176e0ca43a386b705ba08d40a6861d0d3217a42f085ef0e0a1db436c8723009f34d4377857080331d1c35b80190c9a1bfc0278161061901e623b847908da349a027c0190bfa1d1c37d8089009e1c8c2dd8b14809f02243a386b7176e0b7413c83290c9a006437f86fb025e0344055804d0c0217f411386230c4a032430586330d3a1c2436985b10e42013c23285130a36124425280c7011602a40d780f10b0601e406f80e10976227c44d8263121a040c5218cab06a62b1a070c52d0a522ad203cc07901c103c66958d5519b628f40cd8c9a81c3050c34e858301e208940a388ed01c212ec2948c87039a28c2078cbf11a5a290c6558d6d068a017c294878113d102a606386330b120bd448c891f12421fe44208875121a03c408180a90976171c2948a2f19063f7c5e540a99a862f8c66c80a9147503c6063863301be0d3c0a682130d1a0c9411e80f119320a6466c40f1897614b42948ab28117031c34e80f101be0d3c7b6814d00b6084c0458b4916ba2d7c59d89f1169e294c2d58529003a1604107408b8d1a238c47688e514ee239c493808b146a04740d7408b93d61c7c045411d96c22c7c1a185ab0cb21d92078c69d00f203c408e81af13e62d740e68b0c823b1cf451a85c5169e2d0c582811d15bd03c648c89210ff224340788103844a1a32078cb49163a2b944f880a980be1aa2044c7470c9a10743a386b7176e0b7413c864d00321bfc37d812f01a202ac02680a90c0217f411386230c4a0324319869d0e12053c2cd8223020616d402781e303b60cd410b81d301e2022210bcaf50f062ac451a8581011224844938217121a11d44ed89f082071d1c32686b700321bfc37d812f176e0b7413c8103029d088e2fe84930b6e1c8a054cbb70e8e1adc16e82790156006437d86010bfa089c311864d0dfe04bc0688625019218cc05481ae839b197403083711fde09ec0c38fdc835f34a46698c931472066c6a640a980321d1c35b86230c9a1bfc37d812f01a21894064860b035e34b45218d611aaa32ac2948469003a088c03083730152022a0d7c747176e1adc16e80190df618042fe82270c46193437f812f01a21894064860b0c6606bc5188a41144228641d4816f0cba458a0d7c225028e23b4423846b035e326c6518c870a4200741b941af8cba018411541618e5216d4392414788d61a32097c5fd0ef9034623d8a5702c21c8a064c7470d6e006437f86fb0c1619345db827906520b74319869d0e1203242fe86010c46)))) (q (q (ReplayFast.packedGroup 6 0x1d6c3ab868304110fae06b832d07d6130c69a420984120efa1f5c4110472035c19680530732475c7418e7f0c5a0b2c2cd87e306220c2c4ce89a1134e26942918469077e153c304421388220e641098417239d084e196848308220e64319821305960f441f586812399084e32b866301ae08e4196805308220e643f184a708f60c4418581710a7a26841098659007218044d7820b0b863a6a1f5c6570cc608e406b832d00a610441cc83eb08f615a453c81710c5625ac4eb91d7200e046c3ab909509ce475223dc0530fc6189c18589a887d7120c1e98ddf094d0f4e2b492a3014a0d62196c4110d410a6e14d8751065a05aa1a8d0410e5e40f21a4c945137a017c4b3431185ee0bf48d04249865a1d420f5c4cb03d508e61cc8411073a472c050841107320e748e583eb01ae12ba10bc14f0b26129a104c34910c107ae05084a881af09243c087550cba145426281b7073a0e6473f91d72396035c8e887570eb64754285850503d6085c232847b090608e414d82090e5e1ccc18891d3093e1bec8e68681136a28344e44239930e08e44c143118e160c444e842098412275210bc399073a472c36985b483d7121432486d3029e26142cb870b1315035e26283990cba14541fc81eb01ae19fc24286410da6235404687a7200e32fc1b340d78bfa07ac1cc84c5073a472c0db91d704921d5428a80d7239a084c2508351089a180c33e91d50d5a2c4430281e70baa085c8a4435181ae0e6426291cd03d6084c250839d239606dc8eb85150da6023480386030c0a47543568b11229217540f982179236460a109c48307a507ae15b80d7098a14541cc85ef0a6e14e41ce91cb0a0e425428291d5073217f430291cd2292128414b8dc70476138c0f5821312e626244c08217127109262628249096e0e640db91d70b763aa428a86e107320e748e5877506a2475445a918305f220041478366896f06dc36f8be08493145415b898d0492275c24284e30bfa1922124c1b70a2a263414d89d90cba13141ce839923ae472c39791d30d7206dc28a898d0536276432e84c50732475c399872f073a472c06b897d07d6092424f89c71372272c23586110a520ef448384b68cbb0adc2628399239d184e397896e8a2b13141cc82b7239e072c06b81d102ce43d2262c41109490f862f292088413276432c89c481af035c2f2820886231c2c32c89be847306dc32c865d131a33344bf420981ae131411c85150d660824188433980764c6211cce470989035e1cc839d2396035c84a80a50fa2131206bc181036e0e6406b91d70472452430191d11846203494d85ce8473181c06b41a98c0e452206bc39923aa06dc1cc91d7018e131406b851b0bba16c401c833881af035c11c82b70bde19a434b40d7836e035c5f080c703020adc1cc84dd0a32473c8e887570a62275c8a48681239a06940d48a290732473c00081d107c2263417282f90d12376c8c140d7818e06dc1cc84dd0a32035c3aa8ea90b761de41a888b523060be437840d7873213140c084dd0c26115480383670b320a5c40887d50236035a309c3990cfa18140f391490b322034307d29b1cf5131617084a58bca1a32210c4c91ba6108448583a48843131421044a18942274c4db861112f5128625089770c1a25e2250c6130c1e26d20dbc4a1082606da250c4a10cd60adc70581b707360e642b7849f094a003c8e44693878e053a0dbc39b07320e7490491cb007237842088567036e0e8a250c5bb0dbe12841e18fed07320e741d291ca89431b7c2dd86ab014a128428d8537074a1a4c17046ab87320e6c43c85348d53420c08d8ff48d430e741cc91ca8d2715bc36f8755073213743728d63014a47548c1909505ee1bc2335c66b0d7a0b842f2866a8d1b0e6c1ce8399241119ae1cd839d0732472c13092088cb70a5c26745d185fa39ec9638bac8acb464c3ab918c8827159466042b7856e0e641ce91cb0736482420784130b73103c66386ee882716c42dc83ee856f0e6432d866b082610241ab82b7200d0d5e01d8bf4856f196c33583990826102415b90950d1a0b9417e82f723ae460c2b785d10e5622e422683568d1b196c33583990a1e47543e483990cb619ac20985490ade475c20483990d1a208c18387190e2e1d5c39691d10d221932346c399173e4d6c8e883678c0a452215bc05b0cb619ac1cc84130812178415b80c702363b6428d836712ba19e43e485d10a9212941858bad0c0e1f943f491492502208c2c54679873210a42268dff03f647421b3c39905ca0bf417b91d7230615bc1b3872a8827196c33582b707320b2c33c84130c5a0ce428585bb0b7a1434002803b212a401c08d89710d1a0e6426e91d502361a4c8c184cd23a61a8413f86c5049e25b41338d148d43046c1cc84dd099e23ec8a486958c024732349c2f70ec11a366b186e50616189c4ae46798cb60adc16583f507de00142dc88d9029d19ae20783a7093e1f2220cc419078e0e8a32dc399073614d62f291c889730ed446342b78a6e14d41d282e10dde0e641ce91cb0a0a4754283909505c214d429c85370a3e18cc1cd865b056e12e42fe8455239a191c803811b12ca25844b6895f0afe1dbc375887b10ea12da25cc39905c20e748e585351d3e475c28291d50a6e147c1cd91d117c21d5c4dd89cb13721dbc2bf84b910f50ade2ef82e10cb6) (q (ReplayFast.packedGroup 6 0x4a8a00dc0d704720cb400e87e3059a012c00d83ed00ee121c26182ca809710441cc900700be007406b8239065a038c3f18569059a05c4053839d0732014c4de8963136216a40a0834500ba148c4a18487009a0b2c4c1853b0a7e08544a789c301961e1416784fd114e1e6c18e804b12a9014e02f801d01ae08e419680e30fc60b34053886300a610441cc806100c6121c16584c10dde475c8e991cf0e9a184a02fc01d01ae08e419680e30fc615a41668171014e006c208839d0732264c4ca8959132216a4291846900da017c49d8487059614ec29f894b1332032c16784fd114e229470d81ef01e60ef4006860d07b2265a036c399200d007600d823901ae0cb40298411003a01b4313830b00e901860318061126d01d61cc895d131e2684031900680db007400d823901ae0cb4029841100da0c2c31380a5018e3d7c03a899b06aa3dba03ac39d073226bc4c789a1134a197c36485a509da09f4281406d803a035c11c832d1ebe014c208839b073a191c09b93b92756177419a837906aa189c4cd89af134e26943648561135a105c3a8401d803608e401d80770076006c11c848700f6016c00d823901ae0cb40298411003a031c099813100fa147c185839b073a0e64313898f134226942d284fd114a220c22586570cbe1dec4d7401d87360e6409c830b0c4e263c4d789a1134a0d1c32f85a5089621a4498938f09da1b04361899b13560d5416b82b4803708e406b832d00a610441cc91d7003a00ec00d806d01b2460c17d80dd042626944ae80cf000e029484a401b803a00ec03c841107323dcc11c80d7065a014c8eb808101d603343f182cd0a924ed403a82fd133a006c4a6407583ce0b9473d88250fd6043c08c8074819b0e648c191d705f6084c13f830b134a25340669095014a03a2075c081003a00ec02d84110472035c19680530732475c7418e7f00f2079c1cd80eb2306037417d89a1134a1694236844326f201d408c8e7b104a1fac08785490a9e129c3d793b50a462672075c0a7059a14ec05c824f05aa4c649d840dd80a60c2a040c4110472035c19680530732475c06e830b08220cb406b82390732014c8eb80dd0102029c3f1853b0ad20b1206ec2fd127d020611c801d0076035c03a832d00a6020406384d30615020611c841101ae251449a8527128616941968053073a0e6484a84fd014a03a445380dd1c360c6449e401d8822035c196839900f2401c080801d09064ed41ea84a70a8a29e404089370236425405280e68103035c11c8079020210441cc9007065a00749da84a714f20d2402991d7059a460c17d848307aa15140918213073209fc06680eb2129007603c810108220e647b9823901ae0cb402991d71d0639fc1ce80810bbe15a43f18311061626844d389a5133a24fc236854f003a006c1d48975129a031c5d44081858a020411c863900f204042088399200e3dcc2a380fb0246006c4d8805f12bd048e4a4805f129d0406243822c810301e4205822d01ae08e419684110732401c31c840b00fa147c03c8f7300a6475c1a486ef01f60204080895f003625242a082cd23060bec185895c82030e741cc812300be046c27e89b1138622940f783bd0c16183411789c081f710441cc82390a3e1bbc8e780d7200e0d242f3832d00a6475c7418e7f07360e744a08943126e11a42d2811b09fa0ea445287331106251c0f187510cae083203cc079090608e406b832d00a610441cc91d7020208242ef853d0a8a0b34253918305f6084c1e9827f200e18e407d9095023603344a442098472035c19682cb07ee0014257410180f2120c11c80d7065a014c1cc820905961f8c188810084130e64208823901ae0cb402991d700f214f4166918305f6040618589a480f3082400680d704720cb41cd8399044a040403e851f00f226f44d98469077e21849bc84450b5a016c31c896680f308241cc841123a219b403c421383ce17d203ec2cb042d01e606b823904120e64208822502020cb402991d700fa01e2080c32d047215a4164407d873247440f3839d011a08142a482cb2292147c73d843f103e4a04301817523aa0a5c11a407981ae08e4196800d041210441cc8079042601f402991d703ce401c02686ef00720b1402591cf07ee147c2a482631382258c033898312aa1efc31b81010755098e1cd829d0b4a0e6c1ce8399136a257c23585ad023617aa109c06d0c7101e61cd8399081201e410985a508822214445886504c6127c4da85ed00b618e41f54409873625044a1829d88d20a740f143eb87360e6403c82130b4a017c220895f053b2214432829c844b08241cc84110ae64742109c39d073226f44d889c11286148c1df886110d6228413185ed00b618e44b18123023613f2104c00d0472035c196805308220e6432b821323ae0fac23285e1090a102431591cf044a26f44d88523041108961cd839d073212842628523053a16944309379114208921f5c6570472035c196805308220e6473f8e8323ae0fac8e78663096e0b2c3f1847b06220c2c34189a1134e26944ce829d0aae153c2918608896f195c1cd839d0732177c28f862b0412128423483bf10c24de445084c50b4a089611284fd096e016c08d87570c7225c2262c9cf0cb2273225bc39d0732169427d44a1937219644da449f88d20a72104c39d0732271c4de89b11382) (ReplayFast.packedGroup 6 0x7d40b84001800200520acc00102b111e6000847888eb000423a448780023042242c001150511ee000931a88db000433740e180020382235c0010dd911a60008ca888cb000447a446380022442230c001178111760008b02889f0004704444d800231aa225c0010d0911160008ad4888700042ed444180021f0a21fc0010f25109600084628817000431e440980022cc21ffc00115cd0f9e00083e687f7000493c43f18002348a1f7c00125410fb600088f087d700045c243d9800224a21eac0010d950c16000830487a700046b243cb80021e521dfc0010f310ef60008cb28757000494a43a9800217ea1cec00126d50e6e000935480070004001439980024b821c5c00126050e1e2848bc2870b06240fa84330bae0e3440884dd258a34dc3f1438383a20dfe2eb928326410df60e881f315ae4a445484379876a21321b8c09f254e2fb45e183490a6e19121a4c1b906910dae3e68c7f07e10da642683cd01290d265f68bc30b7a01aa1a3c0a709961a2c1668cf30a0e14342ba85e910c616441d0890307b50c6e00085fb258a0c6c96742b189de33444468a70847300041584049800201244038187001208e465d815e863700040e8831b1a450d165d9881a867b10cc00081f5253a3af4388845c866b0004976432d83a239da190c4dd17850c7e0c4819c863b061c147819c8633136400c4249849205aa171c3bb0d3503fe13d9373109a03fc12442e189de0daa16bc42318090b5645b881a805709ec9b9884d00560922139c00124f21cbc1fc827285a74c6404e84d9074e011448142c9879a213215bc001030e01240ce880704fe329414442b5801207da14ec001009109f64668e2880830104017423787f608da131c4ef07762334647424989b22f3c1d342378ce606d667e8e2881b710f40fe838c818309fc0ce4095813e07345e2827109b2030406183a705c6011406d402d812a06d401641b9805e328411b82d303710676000819c8473000457e42358b6e116a05fc0a5099602fa055c1a318be02ac0bf40d9884a0362117d29f191d08b60008a9c844b00047204099814e141c0f282a101ee026209ec26d0279085e0008bb8842b00045e9421380022c4a104c0090f2d04f62ea813d1bb507de0008aac83df00041c141e3800213bc48e41bd80024bc20dbc3cb0d2506a621981f50225066e0fd817180024a72082c10502e2490421a922282e310f421c920a8273152417c932c826f00049b741358b8e452a091c28d024504ce0fa9250826300049714123870e05ca073c5d901cd044e1dd927f1cf904060008aaa81e70bdc17e91c081bb13cc002929f09ee4a041d98429029501d6000861711862e1202ec0010f8e4bc2000c399073600048e4805d00021a3200dcbbb153100060008399073a472c03a801b1bc211f41d14075803624bc0008399073a472c00d807515ba37840b1800107320e748e58de10b66006c06e407580020e741cc8549239600e403a80f3063e15b490b9331243e39ec17e8823060e19d426c921a81e703ac2308de080f33d6c7ce81891e9d0006000801b00720fca000c01b25aa0002010c6db0ad212b2000c0f30852000403c807500360e648eb8e7b103e4d1446b8021212a31b48038add08a6474462a91d501421b6a010c0f300020294010852b059503ce214800100f20e64226844f00ba475c8e8900705fa0dc433c91d50236139c84a4001899601e41cc91d705fa0e6400091cf00f2475c03a81c910460c1c01085490cea13348e940cd87de11341b44021803624ba000c39900ba01e48eb801b05fa03344cf82b7134a01d44c780f31cf6208c18388250fd6207c3dc8e831cfe18cc1cd80010142130c25782cb0a9211941ab843f021a1c5c8038a790b4e162419085d107fe4254440886708b61fdc2f988371ee6044c2918020819b0e6402e80cd23a601e400d80f30962475c03a8e7b103a213c41287eb103e4a0417e82b70616029c3f18549087e043c08c84c305960d5c80385d1212a29740fb914923aa34c45d186c50b8903ce1cc91d700ea39ec41182fd056e0b34185918301e6129c07dc549161103ce1cc91d705fa01d473d882325be0b348c182431346474c35289ad014206f425440cd856e286a03ac0cd00e901f6227837e80eb0e641ce839b241201f403a801b03f6406c1ab80eb88024a8a074c03b19bd037619e83a0819b017403ec07507320b8403e80cd03ea45241cc839d239601e48eb803b0cae006c300860706ae0fd434c91d507160df41c282fd0eae0c244d7407d80ea01f4170839d0732472c03c81f523ae45243ab80d78c0e475203ec07d019b01d41cc81fb200d01f617080750cae006c1ce8399007603341ab83f307ea3a0c8e582cb08a6152403c851f0eee475c4dd89d705fa11c438c89af122a245c03e87eb0f4e0adc087810d0f56273c2d48587063a04d2066c075073207d40d4407d803626ec1cc819b239e18d44ec407587360e6403a91c900ea0e648e8801b07322b7480381f306cd01d6252807d003601d41d3408180721c3a03ac4cb00e901f61ce839900ba486203cc01b036e3b240028efa80eb006c56e839d073218148ae81f3203501b625f86e280c30fcc1fa844d0595017e301921080bb132c1d3801b80360e6c1ce83992412179400d82e080a72ed48f1404b8d76092435b401d8142))) (q (ReplayFast.packedGroup 6 0x7440fa844101d6000c23c83cb087e085c0e7834111c206149a2869f06c6019a07ec22502ae0672075c1f30f4a0efa03ec491006a114c1ac803b00fa03ac87a851301fa417c14684f11e921ce406487d71076223448440fd8d0610a482f80fd09e2141c09140eb8922114c03e85ef01d5144e248833908a7184c2294391887a14bc536839088a70d6401a84531fa512563018fe088a70bdc349444585ee11121f9c82515410dce888860322190d6601a835900760fcc1b990eb21ca10446f0892f08524c642a48eef20b9113e40d83ffa6524d84277851687e700d48738373a6be0d6601a83590c263f4a1acc03506b2184c872435986e60fcc01a83590c2643e21acc03503e60ffc3e880a30c26417c278811b0cb6299421e87b506b2036a1ffc0350a2643ea1b9c0350c263f4c309860b006a43941b985a487e700d41e8c63721cd0f261cd81268743180c877436d887a0db210cc1f504310d66308881286070d241b883b504fe2812116c60321e10866116815d892a05c2093c811104a162a01ac039060608641ff807d024e00e4315815d00124c6401a8f771e720dbc5d7403580720ffc093807d04324c642ef92a3006a0d644f28455160247aa0aec5ef074203ac0ae43a1874213441e443a1889e17fc8f6421980720c0c1ff807d0bbe049c31583a100120f441f98f771f3a37841b785b908523e8410c8f9e87e74a8c01a881887a301f41e883f28743114c03e815d08223784268842907420ed40cb415da3ce06241cd8a01100a07d40ae91eb03a2122c8f4445380fa0f441f981870736204461185fd17ae47aa1f9cbd71eed0f461e880fd1d0901f601c807d07e60fdc2b682c480fb00e4229807d058a159a1ffc0390606049c1ff861320161fcc34243ff824e19cc3e880a1013e225c56c918707fe00d40048f68806b00e42088de119be24bc2b386f70ada06dc0a7848100691a16723909887ff0e6c40883ff03e610a467c8de123cd19e692c860324b919ce09380390c56184c40c88792016461c98c9099118204ae0f984ad087a021463641278cd618ac339851d0c5619cc278803902564c6431b8679024e00248c48f6303121a0c2148455071a07d48c6412789e2049c632867108521a0c7b1467980724c6433c80091ec61a0c2ff84552322110c8c6467382560314342412b8256144e2088de1125e15b4663412b8c56144c34280390ce61a249a68697025640342eb86998c064042095c7a7269a04ac0f98c6d19f22b5c21486ef23e119ce27886730cb606248064685908a1f42336c66d2091144e01c862b0d0a19e428986988d4317fc8c846998d1217fc34bc7a70256405408d81f300d22b5c21486ef23f11a2601c8a168a2713c42898673052e1e9c0aa839d038e23e440d467989e200e433c46858072211434686890d091a4e0f981708d1b391c84046899c8e1e9c9a6858b1f751a1628985ff1c8e4282341c6d7254519e60018738895b209440881f5095a49f20b7c2f702dd19ce289934d0b3119be9b09329036919b630190448cd70bdc0ac4487887a121a0dac1b5196919a62fe90108cc70ab4114424f813e169211cc24f04aa08e2204c0db080305540f7435789f2102214ac33b0796233c14a416f848a05bc0e041999c22204461140f182aa171a05bc1f315ad01562088357080100d620883a10072066402a80b701e200d232ec1d10b8d196612c82388c9307d409b462b8c6e18aa31ec1d118420ef231bc03926b918d60c384788c5b09fc127462b97ae460c31582f71c8e474484a85fd051a24948e6462ba3062c0472390948c2f0bdc00a461383ba10446f08163125d0e7e7fa85d11ec9031601c81dd26623784062839e8c1b467c3548e3e8c133e0c2fdc1f5090917ce0c484788bdb109490b430381420c0a2f5cf6d0e5517a68ce922d176a40822f1c0a110f117768e6918323a6208484a45db814e21e22e8c009030e129e2538c4887db06241f64409852e10222e3c4b7197d171694181c889d30b9427445c38e8e006437392a48b7b1d549a845b785ca05c2274d32709d116d60c38598864f0eec51941e5814a0792011c3a926c20ef442492ef0f6e00240ca83bb16de008c5198a630d5d02ce05380b30d721ffc2da83271e9516d605986b914361d2c56145478d72151c50d45b3899a00622d6c43307523af49b08e2a8b4f10cc29545a58c9e0a722cdc2cd0a8e358a2c9c4350a9d163627c908e85bb1c0c70182dd049d162614882248b0f15249a145618846178a1a2c4f10689155e4038b6e8a9f136442683a7076a0fe4475454789ba1524176454588662fe425888c88a830be40ac40f985220e62022c84d09b2027400382d3074e120c1ed804501f114fe6ca881a8a7b13cc538453b8dd632f20acc29d03ee1e9c0ac81c68a7310d41158537a5563af2295cc6525560472294c4e31add149e14e87a7073a235c0fd8b9f159e10e462e451f85f205c228ac4e308910e261c483e88a171c341d3418b876a0fe40c54509838e314433a450783021d12282c433072d140e428839c85270a4c35b44fd89b213ee21183a6812710cc04944ed83ea17da271d29f0739134e0e884c59cde0a72260c4330e8505261da8148896f1e9c14e44ad85ca4ada254d32718f5129e1cd8810894b062409b44a1899a139a24fcbc50ffe09fc172858c802b) (q (ReplayFast.packedGroup 6 0x4c645f6825f09ba0d2413f81fe82bb091c093854926c2279c25740bf805a02fc075c5e5230502fe0168035017e088428340bf81c605b402085e5212a07cc08d85fd2392084410591d108722e3204cc2d3017d000e1df929b000621dc0f983e901d6041c0e4409788c2041c08e402f882615e40f283cf012e00ba020c41301ee0a9c04c845a805b00d4020802d2052402c0ae8ff907ca406a237c28d03390f9617b8629071640f481f854f0c0610cc81d432d879a209c42690390be240f20aec1f7001201040168f23201600d4814901b065a40dc0c48219033a40ec13f815d0c063f0414b903e865b04a441383f90bfa40e4196903a865713bc2b687ee817b20841f28379206100b6335804103ee002401a802d1e42327c78e402d808200d401680bc85eb248c9d28598805b0bd40168c9f0655114e9748ebd073a4a642338431253e15fc41583b109be20b2195cff7205606240e69031043240bc195902d053a0674403827f194a056a195c8c70c060ed413e9032839b07345e2832b109910262198453095900b60948e2507f212c43588e2509623fdc01685c91f7d0d8e96284ac85eb40247f98db50ab60bd4806818906c6404c1d581bd25d23af494c8137033a1bcc99384b5096609fc49187cb0fe2094a1b1d00d093e09c480781b10d32170a17ad0090ab600b43c68fba817b010405e855b0606401c80e82f5203e045c1c190250c064082181c1cf200d02f60208035203101a608d87f480a30f342ff884d243a24041478224808302f40fb8009008201440f98bb505ee3e940e4881f250233e42ff8f9c80a3010405e81f7006a0c0c03481f3176a0bdc12381c90aaa1534028882480d300d405e804100d207cc17b81c9103e208c94092df19f24bac90a83cd109a486a181d20905ee29fc13f828d216605741c8923680d305b48ec8dd705ee2e8453f81c9213209fc40f8bed268a1ecc6be4041817a07dc0048035008201a47c88f69048e10240934069817a010401a81f706060d8c0f9824700d210260f98435081101a6408882508f22e2a028c43526c2021496288b114c631b4034805109ba11bc291811902821cc422d8df881bf04a454083f9104a07cc06f847982aa0712204c08500d2041c0b84363a34607cc1b192370bfa48cc0c48cf910122034424929b15ae48d446384fd0c060ed491c8e5924750d8e0f9843d081204ac25684dd06c642ca020c0bd008217f40009214808300d40fb80bd0606002490480411ed23e840f98127010a4b1421dcce702e1010690480410876486490481fd0872429c6368767268a203440f8c4902aa347221dd1970bde4872020c041243210e467690a6808305b400382d300820d241da921524360d560c48464860705b46eb80f181e204da05ec1f708f202f4142c55b048f10d40f9858e828b1cfc9b487de821307f4636939d0d8d02f601a81f708f214ec00480bd02122ed417b8a7f04fe0a34595814502bb001c5e18bed007a180c322410980120bdc084815d03363e5a0aeca7f04fe0b4c1c8813b866a493a084ca7f051a066c85c40bd806a07dc004813b0606042405e81458c063e62084c603235902f601a847902760c0c0f980bd0bfa057430181f31daa42f4922811b099e0a140c48cf904fe0e34408825308764d8404287d50fd60b941d8806501a60424087857d028905762fe860302b902f626e84f10c0646b485e802d0c06116c5e180f7248a04647af835513f233e4395881105ca091c3f580bc860700d40fb84790a760024277865b060616947b34303806a169484282d3000e46ac181804182520f34020430382da46941a48189076a09f20aec16d0606001a09dc03503ee11e400485e902763d9c10c8f96827700d40f9813b081246a492885ef2172057426745ef824a198c003413b806a137427885ef2352494409d90b88bdf13c426e81f3006a10f410c908508b62f0c08c827f035904ee09d80068bd300d427784090b4a46a229dc53b0bd210d42ad81f316d117a629d8053847a014c17b8a7f04fe0a3484b83910c06477a29dc16d0a7646140d084350ab6163e58583e902aa21bc9408b8a8a7714ec21a855b0b1d16e621a8eee8b1f22cc093453b83e608648ef85fd23b633e4408880d101e4d84994929b088e2b5c8ee853b0b17180c8f1453ba3b63a1c38486c109de38a421b85c3093a0ee41db843b23c2152c29d41cf8252073c712456d912a20ec4469281050e055c72145678ed2221c28bc7250b1e1d4a23cc4790b4a145c3018567176a000491245678002466228bc5fd08f300d428b85ff0ace0c9423c456783e6129490545178b4a145c01a9211176a465228bc3250bd1144e32e920c8a17209c7c0405380a64612283c001239911e6000922288a74b145ec444186924c621f3ca8107510d8e0428d7d08b5070619d885f112a06d4804416f8be649020a9cad12349048e3d18839104a048c05b8479234e05bc17b81530485048e3d18839104a07cc0918479038217f48d483e7249d09e62fe91a8838309e417281c10396054c63082430d1e46a2150c55b14a100b607b82a7005a0a821accff30cb2404a17ac4230a15085e17b81f308c101e60b6818700f1050e1fc8142839f12c417a407d83120a1a01ac5e3006a01f4229835905ee4a8c1c5912b0c062f24451416382c60772091c441087a) (ReplayFast.packedGroup 6 0xc667a860311d100be01a802d000600341928737023600bc2798d7b25261fba017c003005e180c912402f8006488a006c00d006200bc814900920562e5c0c4809d1f7e0a3427880bc805f00bc065805f246648dc04e8603216648ec146814480bf00bc04c805f01b7255c5aa81890c062cfc2b68287267a06d2065c02f087a07f425d895719f2203403ed29b154100be0178cfb144628b430181890236054a018c00d01be00c40659028806300c40b78603013a01f2018c3bf0ece036c253843d03fa06040cb803100cd037e00680df205240ac0c48199038240bc301903281bf0cec42f88950342037c0b780a30c0606b41ab923b248a07cc19141ad965a42cc0da8a3683431f8421f8d18801b0034097901924120684686811b018e483c13c860310220ccc90841a183fa06841468a9f101e4b7c1208157026d0686252895682a7340c0a1c75d0b3104be04f9194801b0034097823d013a06da097c39b102211140b786030341003680c83cb09ee003469e811b02de180c9048d7b2421037e1cd881102a5003621f8cfa800700b4050802d006a003400180df03ee0024097900b15b20cb4791412f8cd6156c60f812f0bfa048a097c2ed09e217fc5b54123813e3ffa084c43317b1037e001866b172d032e107809d1f7d01460d58e428007027c0018051086a0a1406580df02360a340f981ac81bf279406f85fd1649037e54083f281970a14004918701be3da205bcc8d16b101460018009013e01448d191d91f2202741e68e2521662134056828d247200cc201818125ed01460018009013e01442fe80b700be2d5205bc43d03fa12ec30f85ff167d026604e909700bf13c414684ce80a346147b3802f145a3894301811b09622f1c8d6400380060142029c5ff2475014604f8122805f2d6c5118a2d087a0422006c02d006a00bc00680510012406c1818f1e80a3406c803812f0962050c1d3400d805a014c0288009079613dc0068217232e02dc301809d0c190146029802d006a00bc02f8099019601447c140cb8ab60c940e78f890c0602747c6833f1e6902668e5855b064a02748e890950c06046c53e91d480bf3d948c181cf232d014e04f802c805f406401781870ba20f4c408809f232a483c143805e805f027c8e4850b232a34341a6920c805b00d40168053048e00bc04c80cb0012169c2f28009030e403480883bb052a06c63019014819740ac80483bb0012061c15b81b7052a0c4c8194099805e091c029802d0132179402480cb06b10266029802d006a04aa017c24700a600b40178099036217948068fbb1fe607fe0c4846e836300d4095815d0bca40347dd901300820e1434c9014825717948044099848e014c01680350bca402404c8ff3019618a480940cb8bca17f405fc547202102660178053005a17947dd80352012091c33480e302da195c219859b095a07d40d88211041604ac9b080b91ade032c549404189f21612017c24700a600b401a84130af207942f08041005e026405f8f1b0d463c74265842109ce3cac1808f2c817f104c2bc81e50bc205b40ff8441017e3db431c847d078e40440448ff305ee10cc63940999e420264804402f8bca00bc78e4041805a104c2bc81e5048e014c071815d010e01040ff8f2d1e561a8c7928f1d0996106c1da8464808317940208f1c801f1064328800f097e0792123c053048e00b21a4c0890949091e2f29006836f3efc81583ed1fed057635c8a1b0ffe09c428840e7851e0bdc1cc4053805a00d402980e7001206dc1a4838d006a00b402980e7001206dc1a4815d1ec6002412386290a921ae47be415d801200d40ae8348871b132c345850109550d262f28f74836f039c02981b7005908e60f982f70b8a33e20dbc0090bca3dca073c21700a600b401a80e707964a042f281b7030e05cc13f8239230a10d429541b78792000c7b340e780a618d41e48f6481b7174421f8f92816f0e7c8ce4053805a02dc02984130692039c21a838d176a036c265868b095615242b584dd036e0f8a06dc43501b6046c14682d31dae137450d83cf0c0647cc41091fc879f47d4410920281b7426c8508189079e137406d860321390f3e25786030a922b3c84e438d882605b42bc81ff017e07942208119076a0f1c044881281cf00b405b80530692039c2f2909502360a3411e85dd239a286c39f84dd0945039e209816d01ee15e40f284410bc20f1c073850f176a47521a4c349086a00bc5da838d02360a3476b84dd0b0e12ba1c6c5e50bfe42821a4cbb50bca17fc8ea42d3887212ea03ec3cb250201f41ab873f248901f685a807d217909e6852873f24150686908807d2415014e05b802d006a06842f28052834300b401a8534817f104c0b68579263207fc1a481e51ebe11f424485e10c7219f205bc0bf005a00d405b827905a610d40d081f3048e1524257868b09ba46240c4838c834305b42f2802f0342420427286a085a717948c24279817e000c0168035017e02dc13c85ab02a509e601790850fc209e205bc0bf005a0f240ae80b6836f06dc46e42a789f20a5c76b412b8422082c0448b8c816f00b420980e3006a0a9c0ff85e503e6476c84b8cf9023604ac40691df253602dc8ee85b323c2162c27c829711f50a9e2f2802f212e04ac2fe91de83ff05b422d81ff088214340db4003886a000a0ffc16d08b6))))) (q (q (q (ReplayFast.packedGroup 6 0x138c64741ff8d8e07fc42c42f583f631b216fcb7f0fa10b56951903885a707cc09b84f50b8d004621c83ab01c207b46388010859f09fc19041cf851a073a028c0510006448a164c2f708990a9e0508d3a85371d5c378429585fa0052143c28707b247d41f791f8850f47dc1f791fa850b112c89f427989ba359a123cbe118ae1dda120c0a70fa108e61468214844b0bdc0cd4217853a1e9c664410185f20402059c12f0165083e17e869283ff07ec3dd41e59db2191c25741cf9002072c57441cd833a322c11241c1a1ca00247b141bf9e3a00247e941b585f61a4a07ec28f01f906ae23d8a9e83530be41c541a1902220945944199814e16920b7c25105be094a0aec1fb1df1050e41c882505f223ca023c04703f6137420a845e80f3054403c4141814617ba007c0a5001d04ee2cb829a8267027c0e6412f814e0572015c02b1ae10476206837481eb02745f640e7813e2f12001c1510005036e1558be681a7027c5d340d182821ec2065c09d01a1011e21c8047117e332a05bc55f05fa0c12023c80b11b6011a03ec55b0239014600190f90006441c02890eb00fa449c219800303523d3c018860b000605b45808aa120ca207c3c7844080fb000c02890eb0c06039c89540518006441c01892a31fb22a040934031800600d40189105006200d40019115016e014488f86032236234c01a800321ee01f43124051a1ee0a3c66884ef111a06d442f934d11a6357402840b7806200d40018b26815b0bdc63a4031815a156c04e80030062327c87a905f198643f2018c0ad013a00c40018603019602dc88040cb8ab60a3c55b9324816f180c32b800306e641ac2e08a44815b000c883800321f200c400188a31792000c45180310c0644ac0569129109a0ed468d821e815b13e4236405199a22234146805103564bcc18781b510b61f4c22386f50efe1b3c167853301e900c6001809f0e82237c875855b006213c459c82ed074101a687880a320d500c62ad84f1052e0bd43f785af0df100be87280a320bd000e03481f7016e00c40178003254602b4455406980d202de05b80cb01a600c4017800303ee002440c889101423da406d91b507060dfc8d981cb0ac1036e0c48603237234bc0208ee706f2224a069c031112e032a018c0db0062034c0658003000a0a34083c55b05ee1e2445d8951102900c601880db1196034a018c03101a5036e33580cb01a6327c42240d381a6032c01a802f03ee041c0c481ff0c92343406d8952820f034c065802f006a476c4ab828d05ee2c041229241106620e4301920b253e4ca409940d38276032c00180350e1205bc0e08a2d0286340c097860309e22d6c2eb8811101a4d843ea932925361ad493e83b513de0e942588497020e034c0778e848287062414b84f30b3214c40a184430b0a204419b87d5265224ac06a8499093a2a3c2968577097905be09d8189019600d40b7414989e2052416a416f945a06641cd8b5b1022180c2cc8d028277032c017803519f504ce0da924481bb4d849628e2e815b0a3407e402f8cd600bc0658003112e02dc06e80c70142068471283cd015a3a12008c66507f2004206ec0cb005e206205bc09f019500be017813301ba02dc2788a44816f0374099802f016e032a06ec133019600bc42284f10ab60bb42fe80dc826700bc018c0cb000604cc002813b0062052e04c81f6827713cc3f78a5f111a10a427b9281029504ce68980ca81bb027c8c64053813e460a017c02f019600d402985fd05ee04ec580833511dd014e0658053006a17fc6814053819600d451180cb00a6000c01a8133039e38942588cb5111a037451641339a7a17f4221920e80a7032c01a8a370bfa110c8ef402f805e00d4099820f037e014c2f285fd02dd014e71284c900a506fe0df802f019617f401a81e4841f032c0178035014247620f2c0a103f248da099c02f006a0f8401781bf019617f401a91d9014a483c58090a4805f17f4107802f0bfe00d47cc8133090900be01a81bf03ca00bc0d58456841f00d40df81e5059200be01785ff23c507962ff85fd241e07e490841bf806a032c0df81cf83ee0706004809f1ecd06fe16480cb006a27ba0dbc009163506867b485fb236a180c23d81a0835b10cc0fa8a74832f10cc256819726c2314a0d0cf69237216d4843419786c613820b7cf9109da48da0a9cdaf2115051620981e482470fe432940f189de13c485040cba546000a04cc4010c9101a60c48159026e0ef40ce823f037e4bbc508405f83e603c2017c4ef051e0e2c27481bc805b179490c400d89c61872001c02d0142000c0168035001a00bc02f81f700d202641f2900a8133156c1958099148e032c0a9873e81972d1c3018afa813324cc661866c80d307dc02f8285047210d445582d300d219e202fc05f15b202642ad8189028a13c417681230c060bd4065415390224ca44914145908a02de06f875f016d037e2ad8a4680bf10d406f889715de046c0c482a700be2b6c301809f2371037e21a855b064a16e499b80b6805f00bc016866b0179032e04f9002817b027c7fa4099813e3fea017c035005a000c006802f013202f490a83290e7d02f611c88aa813308e42ad8099051a046c2d14099864a1cd43018bb5169900be016802f1a5d017e21c81fd09b63122017c035005a000c0068325005e0624689811b0286) (ReplayFast.packedGroup 6 0x31d463e4337a36a009c8d14067a36a46e403391a286673e440138fa0865b19ac8e343238c0a004a190c60723710c5e30282f18026441a174d19323220e3c8c242df8026443210ec4f304390a267ca8289247d019e219806685af0c5c1ce42c1a4ce430c8d982f124c90afe17e8e1e857b029400b401183f6004c2a8801122150a4e2af8a4685231c2c25441ad85c23f82064c6fd0525004e16080a1002500be14884f90359004e00990fd00260b0401790f901920af487b84c10e350af601a82be835b1bc415e865f0be903260099101019243e41608005089e0b7a017c2c10142004c87e8013058243e488181ad047a00bc278855d05fa43743259347111e197c46241ad802643e416082d70c0e02740d6429b89f20a6a16bd0f92206032488087570c950b0617492a305820b5c00985391fa50c3e2a482f708ed019e3ab855f00cd0bc627c821c85db03dc287801708b615a42ec42d785ae0ba600990fc85bf316487b41ada0be439486984f1051a29840d69103006a43da16bc01321f2037c16042cf887a3192160c7d1002643da15fc60721a5087617c829a832f0b943c540c9a1f213bc88040138bca004c5eb911b193e449a03ec5b71169005e28784ae802717940648013002e1984219810910de4a7c3638740802f004c064801700fa43ac0cb86072256036c28a906481b70aac30380f701b62f0c2fc83c283a7046426e8a5c80fb10cc03e81090ab621bc4398877253e4a0446b87e90f4e1b1c5f481d3043a102482d82ad024a0b94087811901e908762198c0b081243820e9c4331c2e43440fa870714f6308c2e7932105da199c17482f10582087415f81d280fb01f462d8607061d01f62198c0b00fa0aac2ad832105d901f630390f0802f004c064801721d601f40cbc19721b107fe172819a80fb3d3c30083272245019e17e8388802f004c21980c900ce07fc084855b00fa21bc176929f250213c465c8f31002e416a0ffc43303fe04242ad8c0b00fa21bc94f928119724a8c167812508120b9423b8fce859f43847a88017802e308a0ffc43321a207d404990ed118e0ed465c885910e20422033c0130866181c95181090ab6302c4398fe1264e1f04552401381922f5c87491150026027c0334113887a07fa033d11521d2019c831832321ae003c71284b11cda12b2033d11521d2019c86b800f03ea0f34650818118462044406929b03920b94092866f223d019e88a8607223e13bc155825305ca14bc089401381922f5c5938bd71e9a0324874832321ae4a8c7eb845d087a07d4327812710be021465c801300cd044e9518fd6819317945eb82df0192445486c843303ea044c832828d14f6234440883b5258a35e2089c0c917ae0cb2064c2df0192044c16784c120b60bdc2ad8706859f10cc52f82cf1175044e16f8bd70c2e435a064c2df01be2f5c86b8f4d01924464089906309e20b5a089cbd71e9a07d419b811306650cde21e8daf1fad032619b9063051a13c4064839c866f07d46d78fd7087a121c199c61f222e17fc88f432da22a36bc7ec8a81104a0cae17b8b9e86531f1c43942df97ae0b7c5eb82c30647181c182431585ee156c5a0430f898241aa182c2e1223d0b7e88a82c381ba0ea2153c40f25a9098e1de872f16ed07ae01c8cde823b126c18a83c5023a053c165850d03d508ee14e82f91d2908b621e843680db001466f40698326098a007c00f07a24412007c00f00d243a411690f7222a01b486b911705861a6c7a683b5164e2134220911d20c60a5c0f1422da1ae029c14e92a30c9e3f5a036c603223d01a60368069045a434401a858121e501a6034806d0476434a13cc60321c108ee30181fd85c24382034c06d03fa180c00283a900ee0ffc03441fd847616940fe80350b02440a11dc5a507524d840fe84ef076610a46f041fd8c063f8401d92a700ee41aa041c4d9266101de1d4932909e213543a1406d80ee434487583ab253601b41538fd080db00d45ce90f280c301b403040778106448c86d8035226206647ed83ab253602342a4845500760bf473d846303ce1d5403b867d091608ea041c08321b207f48694219898600820fec3a904f208847a34083810607f40cc935f1fa5020e041822103fb07f49af8fd883fb00d4107912c810700d40fe912d1e9e0bf40c9808306de3f620fec19906de3c5c161849481074d6c9418b8a801f0b7c0078083220a43dc88d81f5222e43a424882191a7e00c4312860f2241020e16f8035010644bc14a913081070b7c01a830f05be00d40078083221a44d40fe8035226a0bf401d86931fb907f6953906909e215c2041c2df006a020c14a911281070b7c007808326be00d43e8800503fa440a041c035010600ec9538295029241b2041c035060a3f8c243808322650c1601c92a70e1e0c1421e81491f6d07f67e9855d087a4c640fe4305860a121c3a18fb6860b419c2ae8eee83fb3bbc82f400f85be0c1488290e9222e446c88a8dc921ee3f5c21e81fd02263d34191906306ba447c1ec9121090e003c88c432383fa10f4636876707550c1616f830521ce441c6e481991fa90c4e2659330860b0b7c18990f9224e448c875832300723f6438792a7224a0c148324323a6be43aa189c2df048200d4187d0f3052a43ba182c11b06d909e61dd936104f20ec2161c2c307390b7e16f90d68607)) (q (ReplayFast.packedGroup 6 0x4ca465a81df20b1014e277853f045649041718f96807f004411e81f7007e472c02987d123921814803832523a100fe30086070012004411e803f1a5e3e0c3e880db2412429c1d587670c0a406c90c834105e900fe30280110c6e058c01f80bd204a408480c80b7204d02f604f80db07820ea419f92c5265212741bb8cf0807f004431b8163047a00fc05e90252032036c2ad84ff1f7900fe008863702c6084404f80db000e06bc15285192772069c19f811b004a13cc9168325242100965ba8bd502aa055c5c18b9b007e099c012828b171d058e0048f8d1e3e3e147c48f8106ae027c0b1813305ca06f47c5885702dd0dde3f7879109e648b219fc33f214909d627c837704e90b1e3018012821b0bdc0868d4b04850046008837f0645033616380cc86ff0044335838f1fe60dfc1c18c9f1fed0dfe3e88e4701420dfc56c438f802219ac1c78399272200e41629184873319ac1c79187071e19ac1cc9185002210d42ad8ebc87330044335838f0d1a0e5601c8076871f179400883e70cd6004430983a926c2468c3028f19086e181c8d642c581420dd201ec56b007a146a0edc03903b60fd41fb845105890e36303901487131814808438589e213bc85e43838bca3fe21bfc1491f71033620783a7096203321bcc4230b2a0e9a1bac4350a6e14fa1b9c3bb23b508b685c822d21790db67238f4286c73cac79382bb1e5d0d6e17e850886a70bf42ae85088677286c28086b8866f132c27d42cfa3be47ac36e909c84c30cec42f88b1059e4942008c26121ce00448898fd5042e181416f426184c200441888ff506a646548d0855f066d0d4e1418352844b08947fa4353802209841a991a11fea465c8ca855906220cde23b833686a709848cb801104c20c448c1801104c246842ae8e4708221aa41d384b10fcd03ee35c84cd01f50bfe7838c7f259d0986008831102b1058e1e08ace802300448738011230600440b185e5232d058e0088163193e46520b1c0111fea058c040919a819b4ccc26b854901990896070919c82c707440708336802318143358fd502c64414008910c82c7058c7ea87d10c0e4094803806d203e02745c88fbc82c71f44112816321e9089617f860504c208948e842ff8fa2181c0b182ff000a18148e5856f07ba16fc1fb42ffa3a6475434a835305fd0d5e0cd8f8882c700146f0841102c60fd21a6c0091ee50d06569901a867f0c9485543378c0a4672196c2f925d50c5e95180a1005d0ba62ab829c832f065c26942c18b3e21fa02ac1d10c8500be39d86050c0e00bc02a9197254646e48da90eb0582468c1d493610892225a160c3a926c2225c04e83d300863da4214868280ab1814017866b05e100be30282c1254600bc02a91950ab619548c1405580aa460a0e0c6810c7d00be16092a3005e181c0e082e9040b08148c242e98382181c17482e106590ba60e08c9f14590706002806d00ee2112017c2c1254600bc17483170382461218bd2a305820ba40a48316865b46b426091c4862f2d6406f8a2c85d300143038055089e4642160d2a30cd60b02161c1d107e10b0600990f51a120bdc02a91050ab60cfa15fc0091eed08168c68c5b23210706303918b159a4642083c01321cd00662ad801909621ac499983f9111e0ebc67240c580123842033c0091ee900be30292a3013e03140e092a3005e47bc0339219241202dc303921c80cf027430382fd00ce0ea415f8107258a009c862402fa54603140e082f1005e027440c860705f20afc5ca90c50eae08145f78462805f487c8dd926b05ee0274865802f0c0e49ba15fd1eb057e00bc8f642bf81f248720e0d2a3013e031495181c1057e181400282c12376465c19b835b05fa21cc43b87e90f4e04343d581110396074402b842323650b0600282f705820ea43f592c5058648241e083d31d86043c7c1842912250b0e1d492c50fd60bdc16192370abe21741e9810d07f20cb419942c387524b1417b8027066a134c91a84fd24710b0690f923d058649aa15fc0c5062d070606292a30c0a03a417881c1237646cc14dc2fd09a507062f6809d0382181c06882c124c1081621290c28383499c2f8808324d9041e91b90b3053648ea068c2f909a5033e2b29190818b4a8c04f80c52546001402d80d1069a07048eb8e83230627ec8e485590752041c36a87eb258a4ca4087810d259e0fa43f785a90682160c23380ce83834a8c15f82050cd6461442284f10b3a297c27581c0857f19ac8c6860705d1034630282bf01a203149518c6306ae19548ca435785fa1b541d484b1258a0e9c1fc885d1a1a31d4557432d8222023a15fc0d1018a0afc951855d0cd60274196834505fa2d6401384d310e621dc84587e90f4e108c1ab432d8aba46a484284f11dde1894325929b0cbe39ea068c0c52546001402d832d245e4684760921318c60bdc1d481070fd64b14994810f021a2f6424e93330b520d042c1842d019f033c29080d0865b031415f92a3065a19ac8d78109086621bc94f86c7165d0afe30280c52546004c886809d222641841e082bf18f90316951809f01890d5e00282fd0f560e5408640c5869a4a8c1ab80c50c4e15048c1855d06b21bbc2148eef10890d66269918a86af0d34062919323ae0ea4994842523f61f242a48607093a13bc903434da546181400990e722263424188855d067f) (q (ReplayFast.packedGroup 6 0x1f606990e8807b0b1c01e403f8026005c008803f00fa025a043c087002501f6053801100fa434a05ec5fd0025029e053807d058e00360069100814f00fc01a90f700fb00fc0098017002201f404bd0d9010f00d4042d1150bfa0142040c00d04f101f6008807d058e07f203ec01100fa0f9c016c02d002501f61f3803f001707cc01a8e231c4e004c2fe9117163605c409b82e705de064c0c68191001500fe03e801121a600fc03e81b5220501f601f8017002201f486c81b5225901f601f8017002201f404090e321be435c17c84350ab20ca41f44081836a448421a8b811d7901f62088de1125e10a42a483a90e4e4a6201fc0130c06004c008803f07be00b201fc03f002e020403e90f8807f184c00b803f010344ac88f8c67227100fe0098011002e00fc2fe800d001d00fe1f39114802f179400b402d8bfa003a00bc011005a004c886820b21aa07ec050803f222600d4882808122220214873830f002e06ac83040858026443400890d5006a441421c8211010e0aa483093b9084d0206009910d01022ed48734081807e444c01a91050142277c0938085087500fe050803e805b0044301802c807f07cc28f829d0c9e439a016c02d21aa44445da819921cd00b601685fd21a600d4162800f176a447a016c5fd005a003c869803d83e62ed428f9138805b10d41d58ebd0ece4a6c5ab90d28023009400883231fa900460088025005a020401e9061055608f44568605007e443201ec025005a00f40409106807b020430380250022181488681fb0236025c097803c812f009400880e3221a4444889824701b502060128322805b1244016407d801a43da016c6050059014e1ce84f9045d00b6012802d00263f52016c0250026441c8868025010200b201ed10f002600f43009108807b004c04f9111077a05c442782e505fa05bc889402d864a4412012c6050022009401680bd00fa00f4053805280fb00b401e900680a740242d69010807b1794012402d8c0a00b405e8011004a038c01e8053012e297426e85e500fa152451291de812f029c04b405382c6029c06584dd059a132c02940cb83f614bc75b88590ece4a6c4388ce715ae425c19b90b6812f0dd485c40538b5a425a01ec607017a00b40128011007a137427c82cd0fc6152402984cb23fd014e08d843d03f605741af8813249612e48f1403d805a02f40128011019600f402991df2402157c512403d805a02f4065811b002200940718211018e029c04b925123fe10d45ea826100123ecc345803d000d025e01680bd019600942f291df086a22c47688096819710f40fd812d1d6d02f600882410049025e10884f9018e004405382a503ca20bc08d87df17ba2f5413f86c50baa2f6c3008b10805b1814016407d8196358a016c0bd004a004403e802d012e036429390ab06ba48b206cd23106ba42c204bc025012e01f405e8011004a179406c40538c020d1a016c0bd00fa00b402980f18c0e48b2029c11b00a6157c0ae40d9808e475a016c02500fa00443608247017a0f7c108849101c6036401691d081b3046c21c8bdd0eae475c353815c80fb009403e86070bca475203ec02500fa025e2f291d080fb004401280e3017a0f7c108810b014e10e40fd809700fa0d3484a80f71cc901f606c807c812f02f401280110d82029c152882f012d036636080a7053e0aac30080d92152214c856817d1921025e0fd8439012e03c2085c0a7054a046c0858607245a20bc078410b8236029c15286c1105e03c48e881f7001208847c440f1887207ec0ae8d211bfd032e15580ca817b02f401285350022009405380f123a24254155803e81e30c4c01240bd817a2abc01286070626475205ec011004a02f4120920f24261b0412380e30236036e17e81fb0eae2e4c5df820d276502f62ed91c907520f4c1108f8080a7181c918403f83fe094a012c605007e0094029900b010200441088607017a47bc8f6812123d502f68f691eb047a036c40c82bf054a06bc0d380f123da47ac8ec8435018e13e405e8519186621640aa8dd881b747ac06d80f182c6426206dc58d23b1014e0408025007e014c1c6900918b60e22029c6070c0a07dc0408025007e004411e805301b6211407882ab142a001c482822900cd03c6850800d212d036e01f80250102031c08982ce80a713bc078816323fd009601f8011047a07dc0298081004a042c56c90290c0e036c81f8fc109f214a4302903a8217181c01f81f70102181402980250022027c06d83e702ae42ca012c0250c0e18141d492c505c2414c0849032804b181430380530022009404f80db07ce0ea41c2932921ba08ac929402580a60844008809f01b64d740d782a50a324ee40d383e707520e149b08025023608b2040c6370021014e00480531e4602041f38f908103014c0048e471e723c8c08d8039010210441458fa10ae6180c6f0892f04663e9421485490222010c1c9810a851700247cf843d06c9014e004805305163c8417186051e510b8e62d86071e590a2e0048e47072a3c52133c2e509a5014e303860500a5074e34d85cd076a12c41b04053801200440e982670c02014c7d981631e85099e278800905c23e642a28fb283a714741b684ef0456391c79f416383f610f450a82e51bfe074c297415782ae0f9c91d415787524d8405ec4f908b214fc91b40b78752) (ReplayFast.packedGroup 6 0x7441de829d25de4d3454881551f26099c02a415583a20ef49778a91037a0c1c14e87a7269a2b5c269932103ce0b9402a8fab1f5a3ea4131872f072e19fc2de8d9880ab4c14508827f04aa370201ec15500aa00f41e6884d00b60a7441d815d24c646cc91a921707ce100c81c8daf2185057601e83a9258a06f499381551c4a12c409483f919c205ba0aac05500b6074414e87a702aa29643d591ba82ab015401e805b037a4c9c14e87a71c4a12c452c8da703be46ba069d0231fea0aec81340939f163d9415d8f8e807b016c02a80930bfe21341da81d507f200f40aa80d324ca46cc18e8f9e81a7016c02a80930bfe21341da81d507f200f40698155853a1e9c1de92ef03a22a440aa8fa706363e420abcf651f1e06a47c6403d853a0e743d3929f0286036465c848d02ae40e401e91b282af0e7494f81631c52492a0a1c3bd25de074432e8a911e363cbc0d48f2c8127015402d80931b5e050c06991b324ce08e486140d387524b140de93271b5e32040694143877a4bbc0e8815515223e8c7d382bb1ed1024e0ae809301b2050c0db8f9482870ea4962839d253e35d41b5904e81b3466c80f81b5245501561b4809f00b6050c951812907f20ef49bb80d902ae19741a8805481b306f49938e25096204a41fc80d902c605be0ef924c82c70ea496280bd091a07b206cc3bd26ee197402a80d920621cbc81a40d987524b1405e80d88287027c0a192a302bb024c0abd23520720f9c90b4143813e4a8c0a140d381a648320aac3bd25de36bc0e88a91193e3e040a48f36828705540498127203e40b48268505209d024e1de92ef03a219740a18a9103ea3c7c0498f2082ab027c32b810702870a743d383bd109e4bbc30581d10cba2a447958f2f1b02098c1fd827315ae11c410d825d04b6174a09dc13b00020ad409b413ba37a410c0da9272826f3cbc2a08f1a825b197431e80091e45049e02f81f6820f16940248f2681bb03740d0403f807e041a088c55902864b1499482fe820f10641c3408197ae0202074d1b30292422a040c2990101034e0a490b6818340e480f902d068a3f1205ec559259d029e14a91b481030204053844b2365029e1b5844b234d0206933924d1ad6470202dc00b008a05b402d808107be03a401d800f2266449498c910b05f2419c009830d2509020606d808100b6049c1789115220e41945c0839d253e4ba41fc83a3076a087c5464081a25a44845c0865480b7002c022805b01d202f4885405b8222011402d8081014e030406d85fd05be004c06940db9b5e002a060c379020d029e39d800a8103002c892910b22320d146d7906680b702f4889404580b601140b6863301022f5c06040818056029c04040d9993e40d2060c0c101b20a6409b40d981820a6406d836b0aba0bf423491ab039e42ea060c0c1053204b2060c0d9018236bc0de92df075622a41b58dbb1b7e40c47fb90190e5e0be411b8b230e2a073412181c30e2e16841a1828104ae07a454540c184da05ac0e5914303020274060824b05ca131206cc2991b5e036209bc13708960eac454812e826f46ec10990ca81b70ea406d8213190a42fa096cdaf025904be8db91a305fa157c33a412d9ff2410481e82f91c0211a206dcc85235d03668028d6b20690116005804500764c641ef816d025e036c007800b01b204b411c9060825f002c1b782f081b7011400580db025b0dbc00940db801600ec98c906107524ca42ff800b2222088c221849d061a0b7a06cc00b0076444c03b906c808b002c06c80db0222011439d812d20ca08e4875412d808a049e0b6836b001e08e4831411181b6002c2ff81112256441c6d7884d076a002c39d906521d60be413a4111909a0ed4088911f220a38a4277885b264e4372088c1d507f221341da800b0ab2044437c8daf03aa0fe48358ab7117904462ac800b22224b3c43993270a7a36bc83040db83aa0fe48908b8125d1036600580db02220e74093812d0e760362096c39d02da0dac0079117223e3344882412782da44b48899139226244dc0f1806919a209fc14b8f5321e60dc4836411181b605b40888127001e4454414911c824f049c088c2c72225036e2ff80db0222049e085809f06d60362088d115223e0b84882410ba546002a06dd12d22260b8489c40d9a1d644a417c8b8108d1034e530906081034dcc6b88081046206ea065c09f04da450c0c0862d0339016e02d80c985a6002a026c1290cee01340d940a789b221346b881d504f618bc09d86be812f177c064408f806e023a043c36f0c25020613d824880fb003486c402f862e0042012c1510049003601780108017002c0068fd2802f0ea4962872f0cea4ba41f4871305e60ff4218871c801b002c00685e51fb100360058fd300163f5400986030359002e00b800b220e0034008800b21a90036005800d006a44140f9824f21ce01f48868439062901f6005824f21ce180c5da9110801b00341079102807f107c26b83a6801b0034005836b22250036006803f21ee00e49ae90e4807f0034309824f21d1003600581b52225002e00b8011007e002c86c808721b2003406990ea801b0034896403d83e623f2006c0130c061494895400b8022002c006808100250036008800b058e438486b81d321a5002e01f800b058e164c006400b807e00f401a807d001600f6008803d0059)))) (q (q (ReplayFast.packedGroup 6 0x4512011c5e50046000c024802d220e008c01a8003193e4412024cbd70092112c14c802d193e465a024c44b05324654016c02300060124009804b02da00b42fe8c9f00a10126025804900460a6401b8daf00aa081c02d91b3234603748da8603031e46e202dc14907523214842404b8046000c22580350026021402d844b004600d4001804a80b7008c001844b058d015627d842303c2451405d80568097327c1824029817600a402c40498096008c001800b0532184c02a80491ff2400c3af8ff680ab008c309804b0006002c14c860305a63fe47ff8ff7190a0682025c0230006112c00540498046000c06440238bca008a01ec06b037203d2011c03d1dc6008a01ec03d03d6008a01ec03d00b6008c024805509fa01e402581bd118e36bc96f83b50102029c17c824525d60a348634081a47a49ac519921e8097012c03cc0790a823fe400091b080f3487c049904080ab012401e805b004617f402a882709fa36bc03c8081010629842fd8f3881073e8450f8209218902068da85fb1ed101e693585fb1f4d01560b685fd041600f4024805b0046209c27e80550616084404081f500f2468c2a0923c80f310cc7348c7305ee46ea024c03d00b6008c02484fb09fa36bc2588c9f037a4b7c99381df24aa46bc20190be8097231c27d842309fa1344198869107b64a8c058808e8093012402d802309f612c464f86d5206a0004923404980b601e401140458a06186201ec02303d6012c02d80450e7600f414e87a7009240ec14a9040809300049ad82fd24bd00f6022802309f612c446383b5009613f402d803d0106027c418829d073a16949a6929f009232e40a081050bae3f1a024c049193e3c82022c02309f612c446383b5009613f404f805b0c064a8c02280838106024c81b903d06aa40fa049c00107ce48ca041c0b70d3600041f39244808b012c011805b013e4a8c02292150002406a025c02303d6012a040d23707ce40ea025c02300b6012c2fe8079118e0ed404f83bd053a0e741d587b7269a4a7c4388cb92546231c1da882701020ccc7d34081830e002416c8649207501e627d84b1104e06f41d493271b4e077c0628f9a8097008c0258827004613f402d805586f2182490c404b8046011627d84b1007b0f0494c4023804605440228080804700f402d804b00f2008c3e8809d01e6021c06c815901d100f602d803d009601e40978023010604ec14e934d107601542eb836f036e3eba03cc04b007a008c02d80790126197414e883b012a40dc92f91b11a762ae414688aa812b0a74403865d03a20c7c50884d3047e021c7fc409380b6008c01e804b00f2020c32e8093010e197401c8e4700ee0302049c0d3010f34ec208808f01624cc203cc08700f204b431e800901320dbc7d0408783a2197414e8807152204dc01d93190126136442681d509060fe41ed82c30a861cb435f809704aa055c50881491e75012e31b8022807b00f47488022807b00f4011805b0096021c7cf404b8096052404a810700764c6415a8f3c820f0ad4793409580be2c6a01ec03d0046016c748809481833ee47e682bb1f9102560e8829d100e2a4404a8f691f4e17fc17c838b1f4902560e8865d053a0e74403929f1522024c42685ff076a050c0ab86b50d3600ec98c8f428127024c0a4809500764c647998f4105763d1204ac3631e3500f6011803d00b5021e2fd808724c100f6748803d013e34ec083404b9f0e021c2fd9228807b0da401e83cd025238941fc84d103a2027c1de93770c82025433f81810bfe0b74318403d83a2027c1de865d25de2a4414d8d3b1e5d008e011803d00b6012c06081d507f204bc1d492c502a6150405e91a682a719ac8e040c180b600f4011804b053a20ec060812fa366150493340c180aa000406085411ffa054c8cd8345234d03068e092750c52493202ad273237a0cb4938404b8096015426c884d03aa0ed41fc81d1077a0a7416192ef10921e9c39680c124be0c6c919405583a20ef40de92ef060e015418f8a1109a608fc09791ba80ab497c8d882bb24b5012e02581d507f221341da84d903a20ef416192ef10921cb402a80c18312284430d82550dd21afa02ac29d0f4e074464f8054809707441de829d037a0ea432e92ef269a1e9c99392c500964c1450884d3047e030418892a30292320451640c18f564012025cc9f248e490c15d91a48047027c01e805b0096008c92b800105a9008e02d803d0096027c011923f00024a8c816402380b600f4011804b053a4d3404f816d02aa0004982827f2546413c060814106e1055604f927324420e5c21a92a32085012e099804b013e197404a81891ab5012e0e8809f053a19743d380950312060c0c28cc500aa2b5c26981ef03e2012a02ac7ab248d012e0e8804b072e0bac21592a3208e372c9c4826280974a8c825402380aa00f402d804b077a4bbc01181d115223da42a08fa6809700f40aa84d9109a075424183db0bce150c025415580aa00f402d83bd07524bbc0ad815502ba0a248d382592491056e14e87a7077a4bbc0e88a910f563dc47da81791f59015601e805b00aa056c011d2571f3e485c011923482b701e404ac3bd033a4bbc269827f049a056a02ac095013e01541d4815502ba48fc15b8f9482bb05741a28397086a06dc7938daf1e79057693980231f6105561e98f8680ab) (q (ReplayFast.packedGroup 6 0x2ac129402d805a029460e8010805b004401480111a2200b43028011015e07845d890111e3a4024193900c805b181c30090250d3a004480e86eb01ea3fd49cc8701007a3ef4016858881eb043c07a403d8c0a004401e9021013a0abc07a80f7204e0f543ab84dd01da3d7c1a782fb1a3d00f69cc81d9007903d607a80110052401a07ac60701ea039480540f581ea039480a40f58c0213bc00880e5201a0c0c6888f1c81cb00a400840bf81ca02fc7f340e58c263f9205fc0f5001e03d47f583a9258a3fa40848fee804f02fc01384250015009e01380550c0a03d205fc01701ea1814013c0f70506041401390550866206c0f6936118a6405a013c283020a009c07280a5017e157c17d8468817f043c07b900505263ffa013c283020a02fc00880f500160a0c08280f7014a0eac438802708d60072013c10f01ee40140138ffe820b043c07b8ff7206a40bc17d8115014a0cd439781bd077a002c96f937700aa32dc07a8255020a059442581cb038240aa08ac10f1fee039400880f5089a0e2c7df84a12065043e07e80f5020f0a6400840fd847a005a072c0f700b5029680980a5207a327c0724029a28a047c463842303c200a427d40a5814a400414c80fc814b404c05280f7010a415a072c0e52061029600880a481fb00447f88023202503965eb9012814b008c7f84079814a01e42f580e481ef041c07e80f700220a645548ff4820f178c07e8c79203103f608385e501fa02ec80841078bc604aa082c011034a40ac008818103460fac1dd8f20817f179405f40fd8c0a03de05680f58bca3f92056c0550006002a025c2650c0202b4025403d807a059a020c2a3008103ce0cf816681d30b4416d40678046019a071c0231ee5037602a8034815b067c0ec81770e923b7a034c1a32285010615781d8807b05dc0ec8276803b008c80b40158046428a007c00f0046003c5eb8605002a003c0208605002a003c301801d0079010664f915a807b0b848b8401d802a327c0074015802a18148ae800f007a01f45eb916b0cd609bc951801c807b181400a80318532112c8a0401d87ce3faa00ac023001f00c402a80dd0062180c020800f03ee03f400b400f806200540468603007a010402a800b001e0e74668801c802b180c018803d0082015405690f5001601a41588014815b0364018404180aa44040018040811b015487a800323ad01a6018805521ea003c87b403d8062015430185fd23ea43ec00191f70352005a007c03100aa002c87c85fd0c0a0f7c01a808d001e04e4881403b80aa442400192268063364c1b386030c0a455c27785fd229e38c471a80310d3a00ec1dc83b7037a0ea42e6932726c2127416083b28077364c301860522ae1a6c1b340318c0a00c48a68605006200f48aa86050c06455c2fe914f183e452c718865700763f9467f855d0aa6152c1ce84ef253e30b421b8e2918de1dfc21783b9194d00ee302860322ae34ec046803b013e152405980ad227500f630291490063015401890f5000603648eb403180aa00c487f800301b24812018c0310bfa015487d860323ea0a7441d857b002d00c630180e300aa00f488084ef00d2001c98c935d0062417c8729103052e2d8a034c00b0076306487b403d8c06000c01e804181b2481a01ec189000618142fe860301c601540208069060209f442283b501b2428c01e8f7e81c7015406ed0f9000603648f7403da63203dc01e81b90bf20aca06cc541002d034e225906e81973f948a9821722b103262129174804302840108219098e053c1658888818b34748b140c383aa13640c5884c81834c6483c40bb814216b2059d31920e1015e06181150611005e02a80150016005c01181271fe5005e00a8017004602cc05d80550016000c80b82fd098a0ea40e587eb0f9200e420b80570a9219ea05dc0550016000c80b829b201d02ce02a812700150186208803900c1005e00a802300aa002c00b91c90176402200bc0550016049c80380b3201601540058003202e36c46da80168167401c05980550016000c80b833d053a404440385fd201a062418f837b02bd02ce02a800b0006405c0df833d202202cc071829d01ea17f49a6827f260a4032059c0550016000c80b833d20223eec05990130bfa403402081b08177017c3ee401581761cec00e80230006189c1ac848b002a463200ec73b0176007401180c1230502ee02a873b017503068c280032326397c72d9187002f0ea499487cd0ab24a64538857f09be005c22940bb8046439205bc1230e2d02c621a885f10ee22c495583e88153156c0874075830201d200bc559075206f419e87cd072e4ca41838467086229c441f84ef10fa005c20240a786e63dd204bc3ab05fa157c31d8e6680d7095411d405580aa04f403540959c8e023a049c44b230501ae02a80a108964a8c035408f857a139c28782350d0d016e26693731ae21ae450d805b0e9e0cbc2d885911e9602bc2ba408585f2020e0de829d25be1e9c47940818896461a03cc5bb1ebe02a202dc0a1099a3222024c7710091015614c80550896008c8c340558196015422580232306016c8c68603183e464202dc1a1258a042202ac0550896008c02d40558046112c14c805480d7008c02a405b8532460c8c2803b263201dc840405585a63fca028c1d702cd012e0ec81668093145c395402d84aa) (ReplayFast.packedGroup 6 0x132c552801a81971804058801f00aa032a058c055003e02fc04485e3003602c43d387a080a305dc02840bb889600bc05d40d38402080c0a640bb805602ec06980e18bca452205dc0d3017603fc001828d003e008c4fd80e081ff015405c40f9858a006a069c0bb0592006c031c2c500c502ee2f280f900aa41c405d80d30c0a00ac85c40f9805e41c400f80ad2146083c7dd40d381a602ec01590a481a7195c06980d795521f72069c0bb005e004c07c801b062641c205dc0bb01a6015407f40bb8bca035c30280bb2139034e01780d301ff179483840d381a603e600185410029035e06b80f900ba41ca07cc0550f7a418206bc0f901ae41ca07cc607215d03c630081a30bca097a077c0fd229103b600b913a81d3112c89d40e1a29204fc80340df98f2484206bc023212903560878ff281a7008c82f40c7803e043a002c00501c1030e00280e880af001402b40b9800a042a058c005016102ce002810c8147001417640a1800a0e4204fc0050fd902760028d3a80eb00141344073800a0a92036c7570e2901ae8ac802b003645a41f38063803e02fa00ec0ad0039013e2058016806b2ed400b403380aa006a015c0050fa1001e0028006803f4a8c002c02b0922013c0198005003e457c00691cd013e35ac5eb920a803f00d4002801f00561244019916900c6003201ac063006a00cc002802b013e124400690d500d610948b0406b8066027c0368319003618a401f40638896027a01ac033000a00ac04f849100e6452200fc063000a00ac00f91d1013a027c01a821d01ad007e031809d0146007c0158491001a001404f82f9014203c404f806b00e9007e0158491001a001404f8111003d028e0158491013a00340318102813b00cc0029149014600fc04e811322c101d60b58169039601d2051c00500c600cc8b19149077a21249bb80c309fa4582050c09f01f200d204ec02b1052027a03ec00d21a9007e5eb920c800b01f400280b3003d01f601580a3013d0016015803509e2001471087430a92156c21483f70035013e2ff809d0066180402784070035013e019807d0c0202848b09167005612440c7804e814300cc3008113013901f6015807d0139013e0198601013e00ac2488035018e02848b485ff009e31dc8b340a180661804050801b013a00ac28e8034814300ac01a8345013a00cc300802b05c217fc8c0409d8c0200ac031809d006a13c40199153014231648a540a18056027401a800500ed0276019807b8c024522031c105005500ce04e809e803f027c01a828d08f605d40b983a90302079c01a802b09e2027c146800526c21f541d886c7092603541da84290232018c077801f00f600cc78e409f813e02848c180350056027c050801722760014302860700ee0812059c035029200aa050c02b00fa028404f8bd72329028664f802a80fb052401a402b814201f4335802a80fb02cc03e844b005502ce015809d859200d2015c09f0056005c8a0402b801a180404f802b089646c2015c00d013e02a4006802b030205a4303809d006a027c00293c3074a0ed41ce929f043e112c8dc402b801a112c01a80c7001a02749cc802b0166027c8db8465064100ae01580fe81670274006809f076a0eec1d280b300e63da2059caa7017234e2054c44b232d027604f8073230d00d604e80a9089602a401a866b20bd02a601a809f210100d601a802320e602a4225809f210502a62f2800c806b00149c880a9005e02cc01a844b145902ce04f8c9f0896421a054c023015200d483a907701be2d4a054c0a900aa027c30280d2815302a4017802320e502a60028023272200bc301907f05c241da01acbd700690176225802e806b279404f9081015241c402a803521460eac0de855d05f622a402e87190e2e0a4484f40a9813e4204051c49100e7112c0064019a276112c869913b05ee006419a803e809345248698073007201248a887c90a921e34059408b80924542039d13b2292434c00d855b00e602fc15086dd086a4cdc683907122ae2d9c2f740738036452408a9153021210cc437887310ee302c94f87e90f4e455c363907101460ab409282e50152072408c81e701da00dc03d80730902022a08acc1f0c06455a070c0e1229a2e6402490d281c304f486992a301c20a6c8ac40e1817e452443c837500350126024803f032e109489d40498be244ec0e881510092391c00d855b01c20d6c8ac40e19c8e006c04f92a3017e1c2408a860301c2454a024c4d305fa456417285f12276027c951869d03a218cc128825304d60b4425b81c50112159c02482b8822b455c08b915882270cdc8ae81eb010d011600b913c807f4554022803f22fe0416248800e815736bc05f4087993e006a01fd165015645e401f90df22aa07dc0048f61020a006c723808720fa044c05f4105815645e47278e4d0ab6114a07ac3e7017d02ae2f29154807f00fc8aa40458bca45e201fc5e522f200fc6b58bd7003500fe14c91468037006c89f803f0cd6435a01fc2850037452c00d85e522d5006e00d804522e1006e00d85e5007d006e14c8f590bfe006a01fc0ab22e245ac8ad83a926c24ca401f862320e900fe14c90d7055a049401f82e509a645ba055d16b008b0b848ad401ba1ae45b40ca80ab22de231c21183b5053a0114403867f003502ae17490d6807b099405182ab0c42))) (q (ReplayFast.packedGroup 6 0x1c0048025001a00047ab82b50015002600080250012441403381f6804b001c01d80a9000e007c01e803b004a48248e58029007e485c04b921e8077009401d844b0532465201fc26500e601d4028403b993e00ec8c181bd264e4b7c3f4855b1b4e12c4059403b993e00f43038ae3037a4c9c3f791d509e64252012cbd7000e0f7c00091cb1ee602741ce900707524d147088e47212a046c03f806503f6003c8e8400b800e01f2004c0010012002c00b805501ba444c10a828d06724182005c2b501ba03647c7400981ba00247c7820f1e3d002602a82b5001500060048025007e015400091090076013c04e901c8003037402a800101b20274005400180aa444c0008058807f009402a9105000603649094025800e009400d800d034605a40b38255039600fc70a9194807f0094016801a804b001c012800d00d2001c006809d18be2a9c30281cb04aa38541124025804a435401ec44b05320112012c00722ba452404e80bf004a44f417b83a9084a066c9949161019a458a012c0072292027405f915d007a00fc089841122c21bdc14e81d1004a1e9c03581db018900f609991488013002403d801f001200d602a800b011a013c80340098c0200d404e8008806b01340058601104e3a4400d8513203100b600380690019009e0038049229900960e88352802709b404f4011800e003a004c0230035001e004802d024e001c008801f004d0046003801f001202b40168011004a409a008c009005a001c00f80ad002e0df401a80bb01c6008c04a91d4800f007c0038009015a00b400880d9209d004601681270013010401e802d03ee0024009801f017e004400391511eba01840254041805a004c020829b00d5010601e8013003e02fc2f180f8807b004c070402d803e002c2f28055002600ac00d801f017e0b148a4402581a2005a009c605002300440128089002e00b42f28025007a004c8a9403d827a00b42f2805500220094044913a804b00443008024805b18040084025802200948b18055002e0b7c001922f05f20e2c2ff922c804b0094016803d00aa005c05d80db013207e406f403d805a001c8b0801b007a011405d8551015500f60129167005a006c01e9169000e458409e8116807b01048b3402d81c2005c72380ba804b17fc008c5e5002200948c1802d006f1cec083402d804a00440778044804b007c01280ad005a0eac94d832b01ed00b600880072452458c303922d0122178c9074025802247440088025042e401a012c0bb000e48ac81385511c8e484a008c5e5006e181c016801f004a03dc21e80370022035c021881b058a08ac9b084dd09f232e42399097230a00f40534043803e00dc00882992321009601b801f002200b400385e500b6181c1d5804311520354052900f202e009480a404383f610f41434037803e00dc01680bf087a07ec00383a905ae4d8465c83b50086126c8a84043875a1a0400d81dd229d004e00f8013017e07ec00383ab25362b5c07f9150806f00b402a814b002500b62f291f3005a00bc01680370532463201bc0d7005d00b68a98055002e004c0478348804b1cbc17c806c8043009405f400780ae001c016860701fa01bc00d87c90ac6018c3778417004211fc326402d8bca00b400380c7008e00dc16291e2806f001c07e8047006e0b1400d91e50c0a04848ef402d800e03f402382a70dde00b4214915710364d840218e4720e101be0038047058a031a02bc007006e1e2c13880e7099a0d2c02b4063800e00dc2e581611bb5011e003813d005e001c2f280ee8083011c6e480be800f00dc0038041008a018c02a808522d1018e00380410bca00dc8eb90f501b2452202cc01f204d01060178041000e03aa020c037000e0c4404140078bca001c020802f006e451412a862702610106003806f0172015401b808500d5001e0378017000e43440208063006501060378017000e02bc868402d815e00ba003c02f006e016c30085e5231e00bc8c486072322001c0c081a300b1001e2f291890c0a463401b83bd109206f4223918f232600bc8c880cf02421bac6378475005a137427c827f2102001c0bf930901e219c41858627028e01c41eb8cef0c29001e7b190810082001a037c06f002e01bc06c806f0bca00dc0478127202d013e02f804e80df17940a8802f227600dc03582f9066a00fc07d81bc80970f9c00d40378bca00da020c1a3008100de05880a30c02181c01b80bb009642048c891832312014c7b1404b853201ba01bc007006e012a02cc22708c9012e051800700de0284025860101620f5c30380f7015e078408f9145042203cc0bd809b0af2051420e848f00b219fc05a82b300f213742a48093144a1ed48ef40b181463444037404b80e6012a051c06f014201548a480b1053244ea050c06f00aa181409e80e880df02e4001802f0bc6006c8a4801f058a03da020c1671dfe05a4020817f01a601bc061408f9b5e02ea044c01f011e032c00986010142028c0118f1d011217da051c0cb0026049c050c08f0196004c30080bb0142047405f91531a0e04042f1806a8143180405f808f0196004c00d83e71a0e31e2047c601003e023c05f80cb002602ec723801b0c520cec01f408f803e02ec06580130c0208f400180230112189c05080a3011d02869a0827f051e405405091fe8197179406540ff8626) (q (ReplayFast.packedGroup 4 0x52001c00500060002003c017000b00140048000800b00bc0a880018172001400080070056002a003c0070172001400080550061002e64f80328003007c003805d0c0200dc00080e5002200ac78c83a907564d849628c7100163fe46428ff6801735d48d391a50f8a46a2002c00501720a64225800f001a181c005400f800e02040038607005a09b457191ed1eee212c84c91e700a60002006c013089600ac8c2400ba322156c71084ef0001001605c8005228a002c13680ec8017001c02a80af0036451412a914d047a0bdc12188350032001c00d9159026a001c8a6929b10e222a40e380b70179001605c805522a2001407440098012054411e800d0092002c00d8c9f0019002e0068151047a009c000800b007207ac03b80c0801b0034015801a801b001c0059175229a231c1da800d22f6180c8bb8a3300010036003914d001a41dc0059175118e0ed41c08000801b001c000914d1b5e03d2005c00d0c66002a006c00d17ae021a006c00703a20eac94d81c5001e001c00f886c8017001c045914c801319ac004801b0002002c01c8e4700ee41ba005c0070036450400581eb0191002e003914c80130024003866b22810026000855b003e4d0c01040018002008c000801f006900060038025001a45240008007004a003464f915c8003) (ReplayFast.packedGroup 1 0x7000a0004004815903ee0be402f80028013001c164800480070014001801d1b5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39928 : (runProg 6 (evenMask 217) (s39928,get4 s39928 0) p39928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h13 h21 h34 h50 h51 h53 h57 h67 h70 h74 h85 h99 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u77 := (R u13 Z618 13)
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
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s39928 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3488,Z7125,(R u1 Z7 1)⟩,⟨Z1180,Z4778,(R Z7765 u34 34),Z1180⟩,⟨(R (R Z1946 u6 6) u34 34),Z5334,(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6274,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨Z360,Z3679,(R Z7343 u34 34),Z360⟩,⟨Z1362,Z4946,Z1362,Z1362⟩,⟨(R u112 Z2065 112),Z5545,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2841,(R (R Z6534 u34 34) u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u13 Z621 13),Z3860,(R Z7529 u34 34),(R u13 Z621 13)⟩,⟨Z1505,Z5104,Z1505,Z1505⟩,⟨Z2214,Z5731,Z2214,Z2214⟩,⟨Z3100,Z6690,Z3100,Z3100⟩⟩,⟨⟨Z989,Z4331,Z7632,Z989⟩,⟨(R u96 Z1647 96),Z5212,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2360 48),Z5957,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6848 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3521,(R Z7141 u99 99),(R Z163 u3 3)⟩,⟨(R u32 Z1216 32),Z4847,(R Z7782 u99 99),(R u32 Z1216 32)⟩,⟨(R u70 Z1968 70),Z5370,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u115 Z2661 115),(R Z6367 u99 99),(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3716,(R Z7360 u34 34),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1389,Z4992,Z1389,Z1389⟩,⟨Z2113,Z5574,Z2113,Z2113⟩,⟨Z2959,(R Z6564 u34 34),Z2959,Z2959⟩⟩,⟨⟨(R u13 Z738 13),Z3877,Z7545,(R u13 Z738 13)⟩,⟨(R u32 Z1535 32),Z5137,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2243 48),Z5752,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3147,Z6740,Z3147,Z3147⟩⟩,⟨⟨Z1017,Z4523,(R Z7704 u99 99),Z1017⟩,⟨(R (R Z1760 u66 66) u97 97),Z5248,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2404 48),Z6106,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3325,Z6865,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3572,Z7157,(R u70 Z277 70)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4892,Z7804,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1998,Z5402,Z1998,Z1998⟩,⟨(R (R Z2757 u50 50) u53 53),Z6422,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3769,Z7377,(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1418 32),Z5041,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2165,Z5657,Z2165,Z2165⟩,⟨Z2999,(R Z6599 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4011,Z7581,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1578 32),Z5164,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2281 112),Z5817,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3181,Z6776,Z3181,Z3181⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4635,Z7726,(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1843,Z5268,Z1843,Z1843⟩,⟨(R u112 Z2436 112),Z6140,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3388,Z7061,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z310,Z3652,(R Z7311 u99 99),Z310⟩,⟨(R Z1330 u10 10),Z4926,Z7823,(R Z1330 u10 10)⟩,⟨(R Z2028 u99 99),Z5505,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6498 u99 99),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z548,Z3825,Z7499,Z548⟩,⟨(R u96 Z1457 96),Z5067,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2192,Z5694,Z2192,Z2192⟩,⟨(R u115 Z3043 115),Z6640,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4219,(R Z7600 u99 99),(R (R Z908 u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5192,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2316,Z5858,Z2316,Z2316⟩,⟨Z3233,Z6815,Z3233,Z3233⟩⟩,⟨⟨(R u70 Z1140 70),Z4743,(R Z7745 u34 34),(R u70 Z1140 70)⟩,⟨Z1873,Z5293,Z1873,Z1873⟩,⟨(R u112 Z2474 112),Z6168,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3437,Z7093,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3498,(R Z7129 u34 34),(R u1 Z38 1)⟩,⟨(R Z1196 u85 85),Z4791,(R Z7769 u99 99),(R Z1196 u85 85)⟩,⟨Z1953,Z5339,Z1953,Z1953⟩,⟨(R u115 (R Z2626 u99 99) 115),Z6282,(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩⟩,⟨⟨(R Z377 u6 6),Z3686,Z7347,(R Z377 u6 6)⟩,⟨Z1370,Z4951,Z1370,Z1370⟩,⟨(R u112 Z2073 112),Z5558,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2864,(R Z6538 u34 34),Z2864,Z2864⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z3864,(R Z7533 u99 99),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5110,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2225,Z5740,Z2225,Z2225⟩,⟨Z3105,Z6698,Z3105,Z3105⟩⟩,⟨⟨Z993,Z4359,(R Z7691 u34 34),Z993⟩,⟨(R u96 Z1651 96),Z5224,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2364 48),Z5986,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6852 u99 99),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3528,Z7145,Z186⟩,⟨(R u96 Z1229 96),Z4861,(R Z7787 u99 99),(R u96 Z1229 96)⟩,⟨Z1977,Z5378,Z1977,Z1977⟩,⟨Z2671,Z6372,Z2671,Z2671⟩⟩,⟨⟨(R u74 Z486 74),Z3733,(R Z7364 u99 99),(R u74 Z486 74)⟩,⟨Z1399,Z5004,Z1399,Z1399⟩,⟨(R Z2131 u97 97),Z5581,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6572 u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z742,Z3881,Z7549,Z742⟩,⟨(R u96 Z1556 96),Z5141,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2253 48),Z5766,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z6744,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z1022,Z4539,Z7708,Z1022⟩,⟨Z1770,Z5253,Z1770,Z1770⟩,⟨(R u48 Z2408 48),Z6118,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3331,Z6870,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3614,Z7161,(R u70 Z287 70)⟩,⟨Z1292,Z4904,Z7809,Z1292⟩,⟨Z2002,Z5410,Z2002,Z2002⟩,⟨Z2776,Z6434,Z2776,Z2776⟩⟩,⟨⟨Z518,Z3793,Z7381,Z518⟩,⟨(R u32 Z1426 32),Z5053,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z5666,Z2170,Z2170⟩,⟨Z3018,Z6608,Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4055,(R (R Z7588 u34 34) u99 99),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),Z5168,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨Z3193,(R Z6796 u34 34),Z3193,Z3193⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4659,(R (R Z7733 u34 34) u99 99),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1858,Z5272,Z1858,Z1858⟩,⟨(R u48 Z2458 48),Z6144,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3394,Z7065,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3658,Z7316,(R (R Z326 u3 3) u5 5)⟩,⟨Z1338,Z4930,Z7827,Z1338⟩,⟨(R u48 Z2035 48),Z5525,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u115 Z2818 115),Z6508,(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R Z562 u67 67),Z3829,Z7514,(R Z562 u67 67)⟩,⟨(R u21 (R u13 Z1474 13) 21),Z5071,(R u21 (R u13 Z1474 13) 21),(R u21 (R u13 Z1474 13) 21)⟩,⟨Z2200,Z5704,Z2200,Z2200⟩,⟨Z3052,Z6656,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4235,(R Z7604 u99 99),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1632 32),Z5196,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2332,Z5868,Z2332,Z2332⟩,⟨Z3248,Z6832,Z3248,Z3248⟩⟩,⟨⟨(R u21 Z1149 21),Z4760,(R Z7749 u34 34),(R u21 Z1149 21)⟩,⟨(R (R Z1897 u5 5) u53 53),Z5303,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨(R u112 Z2478 112),Z6250,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3446,Z7099,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3505,(R Z7133 u34 34),Z153⟩,⟨(R Z1200 u85 85),Z4818,(R Z7774 u99 99),(R Z1200 u85 85)⟩,⟨(R u70 Z1957 70),Z5357,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2647,Z6290,Z2647,Z2647⟩⟩,⟨⟨(R u70 Z382 70),Z3703,Z7351,(R u70 Z382 70)⟩,⟨Z1376,Z4969,Z1376,Z1376⟩,⟨Z2083,Z5563,Z2083,Z2083⟩,⟨Z2869,(R Z6543 u34 34),Z2869,Z2869⟩⟩,⟨⟨Z671,Z3869,(R Z7537 u99 99),Z671⟩,⟨(R u32 Z1521 32),Z5116,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2234,Z5744,Z2234,Z2234⟩,⟨Z3121,Z6710,Z3121,Z3121⟩⟩,⟨⟨Z998,Z4383,(R Z7695 u34 34),Z998⟩,⟨(R u96 Z1655 96),Z5230,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2378 112),Z6002,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3317,Z6856,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3542,Z7149,(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z4866,(R Z7796 u99 99),(R u96 Z1238 96)⟩,⟨Z1988,Z5390,Z1988,Z1988⟩,⟨(R Z2680 u114 114),(R Z6409 u34 34),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u74 Z492 74),Z3759,(R Z7369 u99 99),(R u74 Z492 74)⟩,⟨Z1407,Z5014,Z1407,Z1407⟩,⟨Z2136,Z5586,Z2136,Z2136⟩,⟨Z2985,(R Z6582 u99 99),Z2985,Z2985⟩⟩,⟨⟨Z767,Z3885,Z7556,Z767⟩,⟨(R u96 Z1560 96),Z5145,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2260 48),Z5787,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3165,Z6765,Z3165,Z3165⟩⟩,⟨⟨Z1029,Z4559,Z7712,Z1029⟩,⟨(R (R Z1789 u3 3) u51 51),Z5260,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2428 112),(R Z6129 u34 34),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3337,Z6877,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3618,Z7167,(R u70 (R Z294 u66 66) 70)⟩,⟨(R (R Z1305 u81 81) u121 121),Z4916,Z7813,(R (R Z1305 u81 81) u121 121)⟩,⟨Z2017,Z5427,Z2017,Z2017⟩,⟨(R (R Z2783 u114 114) u117 117),Z6440,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3810,Z7490,(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5059,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2177 74),Z5681,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6620,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z883,Z4123,(R Z7592 u34 34),Z883⟩,⟨(R u96 Z1602 96),Z5177,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2306,Z5839,Z2306,Z2306⟩,⟨Z3208,Z6804,Z3208,Z3208⟩⟩,⟨⟨(R u21 Z1102 21),Z4695,(R (R Z7737 u34 34) u99 99),(R u21 Z1102 21)⟩,⟨Z1864,Z5280,Z1864,Z1864⟩,⟨(R u48 Z2463 48),Z6150,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3424,Z7084,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z346,Z3665,(R Z7322 u34 34),Z346⟩,⟨(R u74 Z1343 74),Z4934,Z7834,(R u74 Z1343 74)⟩,⟨(R u48 Z2044 48),Z5533,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2822,Z6517,Z2822,Z2822⟩⟩,⟨⟨(R Z588 u10 10),Z3842,Z7520,(R Z588 u10 10)⟩,⟨(R u21 (R u13 Z1480 13) 21),Z5080,(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨Z2204,Z5712,Z2204,Z2204⟩,⟨Z3061,Z6668,Z3061,Z3061⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4251,Z7610,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1638 32),Z5200,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2343 u77 77),Z5883,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3252,Z6838,Z3252,Z3252⟩⟩,⟨⟨(R u21 Z1159 21),Z4764,(R Z7754 u34 34),(R u21 Z1159 21)⟩,⟨(R Z1919 u97 97),Z5308,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u112 Z2482 112),(R Z6258 u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3454,Z7104,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3514,(R Z7137 u99 99),Z158⟩,⟨(R u32 Z1209 32),Z4824,(R Z7778 u99 99),(R u32 Z1209 32)⟩,⟨Z1962,Z5362,Z1962,Z1962⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6362 u34 34),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z398,Z3710,(R Z7355 u34 34),Z398⟩,⟨Z1381,Z4974,Z1381,Z1381⟩,⟨(R (R Z2107 u9 9) u57 57),Z5568,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2891,(R Z6552 u34 34),Z2891,Z2891⟩⟩,⟨⟨Z724,Z3873,Z7541,Z724⟩,⟨(R u32 Z1531 32),Z5131,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2239 u99 99),Z5748,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6735,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z1010,Z4411,(R Z7699 u99 99),Z1010⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5239,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2390 112),Z6018,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3321,Z6861,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3560,Z7153,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1245 96),Z4881,Z7800,(R u96 Z1245 96)⟩,⟨Z1993,Z5396,Z1993,Z1993⟩,⟨Z2750,(R Z6415 u99 99),Z2750,Z2750⟩⟩,⟨⟨(R u74 Z501 74),Z3763,Z7373,(R u74 Z501 74)⟩,⟨Z1411,Z5031,Z1411,Z1411⟩,⟨(R (R Z2158 u10 10) u34 34),Z5649,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6590 u99 99),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R Z773 u77 77),Z3991,Z7566,(R Z773 u77 77)⟩,⟨(R u32 Z1574 32),Z5152,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2274 112),Z5810,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3176,Z6772,Z3176,Z3176⟩⟩,⟨⟨Z1037,Z4587,Z7716,Z1037⟩,⟨Z1826,Z5264,Z1826,Z1826⟩,⟨(R u112 Z2432 112),(R Z6136 u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3352,Z7057,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3645,Z7172,(R u70 (R Z299 u66 66) 70)⟩,⟨Z1316,Z4922,Z7819,Z1316⟩,⟨(R Z2024 u99 99),Z5480,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2795,Z6448,Z2795,Z2795⟩⟩,⟨⟨Z539,Z3821,Z7494,Z539⟩,⟨(R u96 Z1450 96),Z5063,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2182 74),Z5689,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u115 Z3033 115),Z6628,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z900,Z4199,(R Z7596 u34 34),Z900⟩,⟨(R u96 Z1606 96),Z5185,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2312,Z5852,Z2312,Z2312⟩,⟨Z3223,Z6810,Z3223,Z3223⟩⟩,⟨⟨Z1134,Z4731,(R Z7741 u34 34),Z1134⟩,⟨(R Z1868 u99 99),Z5288,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u48 Z2469 48),Z6158,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3432,Z7088,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3672,Z7327,(R Z351 u67 67)⟩,⟨(R u74 Z1352 74),Z4940,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2050 48),Z5539,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u115 Z2832 115),Z6526,(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨(R u74 Z595 74),Z3855,(R Z7524 u34 34),(R u74 Z595 74)⟩,⟨(R u21 Z1484 21),Z5087,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2209,Z5724,Z2209,Z2209⟩,⟨Z3078,Z6680,Z3078,Z3078⟩⟩,⟨⟨(R u115 Z969 115),Z4299,Z7615,(R u115 Z969 115)⟩,⟨(R u96 Z1643 96),Z5204,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2350 48),Z5934,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3260,(R Z6842 u34 34),Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1163 21),Z4773,(R Z7761 u34 34),(R u21 Z1163 21)⟩,⟨Z1924,Z5329,Z1924,Z1924⟩,⟨(R u112 Z2487 112),Z6267,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3460,Z7121,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z3491,Z7126,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1191,Z4779,(R Z7766 u34 34),Z1191⟩,⟨(R Z1948 u6 6),Z5336,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6276,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨Z372,Z3680,(R Z7344 u99 99),Z372⟩,⟨Z1363,Z4947,Z1363,Z1363⟩,⟨(R u112 Z2067 112),Z5547,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2843,(R (R Z6535 u34 34) u99 99),Z2843,Z2843⟩⟩,⟨⟨(R u13 Z622 13),Z3861,(R Z7530 u34 34),(R u13 Z622 13)⟩,⟨(R (R Z1513 u77 77) u85 85),Z5107,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2215,Z5733,Z2215,Z2215⟩,⟨Z3101,Z6692,Z3101,Z3101⟩⟩,⟨⟨Z990,Z4339,(R (R Z7688 u34 34) u99 99),Z990⟩,⟨(R u96 Z1648 96),Z5216,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),Z5958,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6849 u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3522,(R Z7142 u99 99),(R Z164 u3 3)⟩,⟨(R u32 Z1218 32),Z4848,(R Z7783 u99 99),(R u32 Z1218 32)⟩,⟨(R u70 Z1969 70),Z5372,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u115 Z2662 115),Z6369,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R u65 Z446 65),Z3719,(R Z7361 u34 34),(R u65 Z446 65)⟩,⟨Z1394,Z4994,Z1394,Z1394⟩,⟨Z2116,Z5575,Z2116,Z2116⟩,⟨Z2962,(R Z6566 u34 34),Z2962,Z2962⟩⟩,⟨⟨(R u13 Z739 13),Z3878,Z7546,(R u13 Z739 13)⟩,⟨(R u96 Z1546 96),Z5138,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),Z5760,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3152 u117 117) u121 121),Z6741,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z1018,Z4527,Z7705,Z1018⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5250,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2405 48),Z6108,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3326,Z6866,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3575,Z7158,(R u70 Z281 70)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4899,Z7805,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1999,Z5404,Z1999,Z1999⟩,⟨(R (R Z2759 u50 50) u53 53),Z6424,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3771,Z7378,(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1419 32),Z5042,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2166 74),Z5658,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3005,(R Z6600 u99 99),Z3005,Z3005⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4019,Z7582,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1579 32),Z5165,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2285 112),Z5819,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3182,Z6777,Z3182,Z3182⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4639,Z7727,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1844 u34 34),Z5269,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u112 Z2437 112),Z6141,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3390,Z7062,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z320,Z3653,Z7312,Z320⟩,⟨(R Z1333 u10 10),Z4927,Z7824,(R Z1333 u10 10)⟩,⟨(R Z2029 u99 99),Z5508,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6502,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z557,Z3826,Z7500,Z557⟩,⟨(R u96 Z1458 96),Z5068,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2193,Z5695,Z2193,Z2193⟩,⟨Z3044,Z6648,Z3044,Z3044⟩⟩,⟨⟨Z920,Z4223,(R Z7601 u99 99),Z920⟩,⟨(R u32 Z1629 32),Z5193,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2326,Z5859,Z2326,Z2326⟩,⟨Z3234,(R Z6829 u34 34),Z3234,Z3234⟩⟩,⟨⟨(R u70 Z1141 70),Z4744,(R Z7746 u34 34),(R u70 Z1141 70)⟩,⟨(R Z1893 u5 5),Z5294,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u112 Z2475 112),Z6238,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3439,Z7094,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z61 u6 6) u10 10) u34 34),Z3500,(R Z7130 u34 34),(R (R (R Z61 u6 6) u10 10) u34 34)⟩,⟨(R Z1197 u85 85),Z4795,(R Z7770 u99 99),(R Z1197 u85 85)⟩,⟨(R u70 Z1954 70),Z5352,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2628,Z6284,Z2628,Z2628⟩⟩,⟨⟨Z378,Z3688,Z7348,Z378⟩,⟨Z1371,Z4966,Z1371,Z1371⟩,⟨(R u112 Z2074 112),Z5560,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2865,(R Z6540 u34 34),Z2865,Z2865⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z3866,(R Z7534 u99 99),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R (R Z1517 u77 77) u85 85),Z5111,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2227,Z5741,Z2227,Z2227⟩,⟨Z3108,Z6700,Z3108,Z3108⟩⟩,⟨⟨Z995,Z4363,(R Z7692 u34 34),Z995⟩,⟨(R u96 Z1652 96),Z5225,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2375 112),(R Z5990 u34 34),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6853 u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3530,Z7146,Z187⟩,⟨(R u96 Z1232 96),Z4862,(R Z7790 u99 99),(R u96 Z1232 96)⟩,⟨Z1978,Z5380,Z1978,Z1978⟩,⟨Z2672,Z6384,Z2672,Z2672⟩⟩,⟨⟨(R u74 Z488 74),Z3739,(R Z7366 u99 99),(R u74 Z488 74)⟩,⟨Z1400,Z5007,Z1400,Z1400⟩,⟨(R (R Z2133 u97 97) u121 121),Z5582,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6574 u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z743,Z3882,Z7550,Z743⟩,⟨(R u96 Z1557 96),Z5142,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2254 48),Z5772,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3157 u117 117) u121 121),Z6745,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z1023,Z4543,Z7709,Z1023⟩,⟨(R Z1786 u51 51),Z5257,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2409 48),Z6120,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3333,Z6871,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3615,Z7162,(R u70 Z288 70)⟩,⟨(R Z1301 u81 81),Z4907,Z7810,(R Z1301 u81 81)⟩,⟨Z2003,Z5413,Z2003,Z2003⟩,⟨Z2780,Z6436,Z2780,Z2780⟩⟩,⟨⟨Z519,Z3794,Z7382,Z519⟩,⟨(R u32 Z1430 32),Z5056,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2171 74),Z5671,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6612,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4067,(R Z7589 u34 34),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),Z5172,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u13 Z2302 13),Z5832,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3201,(R Z6797 u99 99),Z3201,Z3201⟩⟩,⟨⟨Z1095,Z4671,(R (R Z7734 u34 34) u99 99),Z1095⟩,⟨Z1859,Z5273,Z1859,Z1859⟩,⟨(R u48 Z2460 48),Z6145,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3395,Z7066,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z328,Z3660,Z7318,Z328⟩,⟨(R u74 Z1339 74),Z4931,Z7829,(R u74 Z1339 74)⟩,⟨(R u48 Z2038 48),Z5526,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u115 Z2819 115),Z6510,(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R Z563 u67 67),Z3830,Z7515,(R Z563 u67 67)⟩,⟨(R u21 Z1475 21),Z5072,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2201,Z5706,Z2201,Z2201⟩,⟨Z3054,Z6658,Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4239,Z7605,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1633 32),Z5197,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2333,Z5870,Z2333,Z2333⟩,⟨Z3249,Z6833,Z3249,Z3249⟩⟩,⟨⟨(R u21 Z1151 21),Z4761,(R Z7750 u34 34),(R u21 Z1151 21)⟩,⟨Z1899,Z5304,Z1899,Z1899⟩,⟨(R u112 Z2479 112),Z6252,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3447,Z7100,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3506,(R Z7134 u34 34),Z154⟩,⟨Z1201,Z4819,(R Z7775 u99 99),Z1201⟩,⟨Z1958,Z5358,Z1958,Z1958⟩,⟨Z2648,Z6292,Z2648,Z2648⟩⟩,⟨⟨Z385,Z3704,Z7352,Z385⟩,⟨Z1378,Z4971,Z1378,Z1378⟩,⟨Z2084,Z5564,Z2084,Z2084⟩,⟨Z2870,(R Z6546 u34 34),Z2870,Z2870⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z3870,(R Z7538 u99 99),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1522 32),Z5122,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2236 u99 99),Z5745,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6712,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z999,Z4391,(R Z7696 u34 34),Z999⟩,⟨(R u96 Z1656 96),Z5234,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2385 112),Z6008,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3318,Z6857,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3555,Z7150,(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z4875,Z7797,(R u96 Z1241 96)⟩,⟨Z1989,Z5391,Z1989,Z1989⟩,⟨Z2734,(R Z6410 u34 34),Z2734,Z2734⟩⟩,⟨⟨(R u74 Z495 74),Z3760,Z7370,(R u74 Z495 74)⟩,⟨Z1408,Z5017,Z1408,Z1408⟩,⟨Z2139,Z5597,Z2139,Z2139⟩,⟨Z2988,(R Z6584 u99 99),Z2988,Z2988⟩⟩,⟨⟨Z768,Z3886,Z7560,Z768⟩,⟨(R u96 Z1561 96),Z5146,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2261 48),Z5788,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3166,Z6768,Z3166,Z3166⟩⟩,⟨⟨Z1031,Z4567,Z7713,Z1031⟩,⟨(R (R Z1791 u3 3) u51 51),Z5261,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2429 112),(R Z6130 u34 34),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3339,Z6879,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3619,Z7168,(R u70 (R Z295 u66 66) 70)⟩,⟨(R (R Z1306 u81 81) u121 121),Z4917,Z7814,(R (R Z1306 u81 81) u121 121)⟩,⟨Z2018,Z5429,Z2018,Z2018⟩,⟨(R (R Z2785 u114 114) u117 117),Z6442,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3813,(R Z7491 u34 34),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5060,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2178 74),Z5685,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u115 Z3030 115),Z6622,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z894,Z4147,(R Z7593 u34 34),Z894⟩,⟨(R u96 Z1603 96),Z5178,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u13 Z2308 13),Z5841,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3210,Z6805,Z3210,Z3210⟩⟩,⟨⟨(R u21 Z1104 21),Z4711,(R (R Z7738 u34 34) u99 99),(R u21 Z1104 21)⟩,⟨(R Z1865 u99 99),Z5284,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u48 Z2465 48),Z6152,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3427,(R Z7085 u34 34),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3666,(R Z7323 u99 99),(R Z347 u67 67)⟩,⟨(R u74 Z1347 74),Z4935,Z7836,(R u74 Z1347 74)⟩,⟨(R u48 Z2045 48),Z5534,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2823,Z6518,Z2823,Z2823⟩⟩,⟨⟨Z590,Z3847,Z7521,Z590⟩,⟨(R u21 Z1481 21),Z5081,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2205,Z5716,Z2205,Z2205⟩,⟨Z3073,Z6670,Z3073,Z3073⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4255,Z7612,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1639 32),Z5201,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2344 u77 77),Z5903,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3253,(R (R Z6839 u34 34) u99 99),Z3253,Z3253⟩⟩,⟨⟨(R u21 Z1160 21),Z4766,(R Z7755 u34 34),(R u21 Z1160 21)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5309,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u112 Z2483 112),(R Z6260 u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3455,(R Z7118 u34 34),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3515,(R Z7138 u99 99),Z159⟩,⟨(R u32 Z1210 32),Z4839,(R Z7779 u99 99),(R u32 Z1210 32)⟩,⟨(R u70 Z1963 70),Z5363,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6364 u34 34),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z404,Z3712,(R Z7356 u34 34),Z404⟩,⟨Z1383,Z4975,Z1383,Z1383⟩,⟨(R (R Z2108 u9 9) u57 57),Z5570,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2892,(R Z6556 u34 34),Z2892,Z2892⟩⟩,⟨⟨(R u13 Z735 13),Z3874,Z7542,(R u13 Z735 13)⟩,⟨(R u32 Z1532 32),Z5133,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2240 u99 99),Z5749,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3134,Z6737,Z3134,Z3134⟩⟩,⟨⟨Z1014,Z4471,(R Z7700 u99 99),Z1014⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5241,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2401,Z6020,Z2401,Z2401⟩,⟨Z3322,Z6862,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3561,Z7154,(R u65 Z233 65)⟩,⟨(R u96 Z1247 96),Z4885,Z7801,(R u96 Z1247 96)⟩,⟨Z1995,Z5397,Z1995,Z1995⟩,⟨Z2754,(R Z6416 u99 99),Z2754,Z2754⟩⟩,⟨⟨(R u74 Z504 74),Z3764,Z7374,(R u74 Z504 74)⟩,⟨Z1412,Z5032,Z1412,Z1412⟩,⟨(R Z2159 u10 10),Z5652,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6594 u99 99),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R Z774 u77 77),Z3995,(R Z7578 u34 34),(R Z774 u77 77)⟩,⟨(R u32 Z1575 32),Z5153,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2275 112),Z5813,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3177,Z6773,Z3177,Z3177⟩⟩,⟨⟨Z1040,Z4619,Z7717,Z1040⟩,⟨Z1828,Z5265,Z1828,Z1828⟩,⟨(R u112 Z2433 112),Z6137,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3384,(R Z7058 u34 34),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z300,Z3647,Z7307,Z300⟩,⟨Z1322,Z4923,Z7820,Z1322⟩,⟨(R Z2025 u99 99),Z5484,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2796,(R Z6493 u34 34),Z2796,Z2796⟩⟩,⟨⟨Z541,Z3822,Z7495,Z541⟩,⟨(R u96 Z1451 96),Z5064,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z5691,Z2183,Z2183⟩,⟨(R u115 Z3034 115),Z6630,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4207,(R Z7597 u99 99),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1607 96),Z5186,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u13 Z2313 13),Z5855,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3225,Z6811,Z3225,Z3225⟩⟩,⟨⟨(R u70 Z1137 70),Z4734,(R Z7742 u34 34),(R u70 Z1137 70)⟩,⟨(R Z1869 u99 99),Z5289,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u48 Z2471 48),Z6160,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3433,Z7089,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z3674,Z7328,(R Z352 u67 67)⟩,⟨(R u74 Z1353 74),Z4941,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2058 112),Z5540,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2833,Z6528,Z2833,Z2833⟩⟩,⟨⟨Z600,Z3857,(R Z7525 u34 34),Z600⟩,⟨(R u13 Z1485 13),Z5091,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2210,Z5727,Z2210,Z2210⟩,⟨Z3080,Z6684,Z3080,Z3080⟩⟩,⟨⟨(R u115 Z971 115),Z4303,Z7616,(R u115 Z971 115)⟩,⟨(R u96 Z1644 96),Z5205,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2351 48),Z5942,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3261,(R Z6844 u34 34),Z3261,Z3261⟩⟩,⟨⟨(R u21 Z1164 21),Z4774,(R Z7762 u34 34),(R u21 Z1164 21)⟩,⟨Z1927,Z5330,Z1927,Z1927⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z6268,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3463,Z7122,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3495,Z7127,(R u65 Z28 65)⟩,⟨Z1193,Z4787,(R Z7767 u34 34),Z1193⟩,⟨(R (R Z1950 u6 6) u34 34),Z5337,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z6278,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨(R Z374 u6 6),Z3683,Z7345,(R Z374 u6 6)⟩,⟨Z1368,Z4948,Z1368,Z1368⟩,⟨(R u112 Z2070 112),Z5548,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2852,(R (R Z6536 u34 34) u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u13 Z628 13),Z3862,(R Z7531 u99 99),(R u13 Z628 13)⟩,⟨(R Z1514 u85 85),Z5108,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2218,Z5738,Z2218,Z2218⟩,⟨Z3103,Z6694,Z3103,Z3103⟩⟩,⟨⟨Z991,Z4351,(R Z7689 u34 34),Z991⟩,⟨(R u96 Z1649 96),Z5217,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2362 48),Z5966,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6850 u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3524,(R Z7143 u99 99),Z184⟩,⟨(R u32 Z1219 32),Z4854,(R Z7785 u99 99),(R u32 Z1219 32)⟩,⟨(R u70 Z1970 70),Z5374,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u115 Z2663 115),Z6370,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R u65 Z447 65),Z3721,(R Z7362 u99 99),(R u65 Z447 65)⟩,⟨Z1397,Z4996,Z1397,Z1397⟩,⟨Z2122,Z5576,Z2122,Z2122⟩,⟨Z2965,(R Z6568 u34 34),Z2965,Z2965⟩⟩,⟨⟨(R u13 Z740 13),Z3879,Z7547,(R u13 Z740 13)⟩,⟨(R u96 Z1547 96),Z5139,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),Z5762,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3153 u117 117) u121 121),Z6742,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z1019,Z4531,Z7706,Z1019⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5251,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2406 48),Z6114,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3327,Z6867,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3579,Z7159,(R u70 Z282 70)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4900,Z7806,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2000,Z5406,Z2000,Z2000⟩,⟨Z2774,Z6428,Z2774,Z2774⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3773,Z7379,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1420 32),Z5046,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z5659,Z2167,Z2167⟩,⟨Z3006,Z6604,Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4027,Z7584,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1580 32),Z5166,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2286 112),Z5824,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3184,Z6778,Z3184,Z3184⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4643,Z7728,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1856,Z5270,Z1856,Z1856⟩,⟨(R u48 Z2456 48),Z6142,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3392,Z7063,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3654,Z7313,(R (R Z321 u3 3) u5 5)⟩,⟨Z1335,Z4928,Z7825,Z1335⟩,⟨Z2030,Z5521,Z2030,Z2030⟩,⟨(R (R Z2810 u51 51) u53 53),Z6504,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z559 u67 67),Z3827,(R Z7512 u34 34),(R Z559 u67 67)⟩,⟨Z1466,Z5069,Z1466,Z1466⟩,⟨Z2197,Z5697,Z2197,Z2197⟩,⟨(R u115 Z3045 115),Z6650,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4227,(R Z7602 u99 99),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1630 32),Z5194,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2327,Z5862,Z2327,Z2327⟩,⟨Z3235,(R Z6830 u99 99),Z3235,Z3235⟩⟩,⟨⟨(R Z1143 u85 85),Z4751,(R Z7747 u34 34),(R Z1143 u85 85)⟩,⟨(R (R Z1894 u5 5) u53 53),Z5296,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨(R u112 Z2476 112),Z6242,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3443,(R Z7097 u34 34),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3501,(R Z7131 u34 34),Z141⟩,⟨(R Z1198 u85 85),Z4814,(R Z7771 u99 99),(R Z1198 u85 85)⟩,⟨Z1955,Z5353,Z1955,Z1955⟩,⟨Z2645,Z6286,Z2645,Z2645⟩⟩,⟨⟨(R Z379 u6 6),Z3699,Z7349,(R Z379 u6 6)⟩,⟨Z1374,Z4967,Z1374,Z1374⟩,⟨(R u112 Z2076 112),Z5561,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2866,(R Z6541 u34 34),Z2866,Z2866⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z3867,(R Z7535 u99 99),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R (R Z1518 u77 77) u85 85),Z5113,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2228,Z5742,Z2228,Z2228⟩,⟨Z3109,Z6704,Z3109,Z3109⟩⟩,⟨⟨Z996,Z4367,(R Z7693 u34 34),Z996⟩,⟨(R u96 Z1653 96),Z5227,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2376 112),(R Z5992 u34 34),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6854 u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3533,Z7147,(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z4863,(R Z7792 u99 99),(R u96 Z1235 96)⟩,⟨Z1980,Z5381,Z1980,Z1980⟩,⟨Z2673,Z6406,Z2673,Z2673⟩⟩,⟨⟨(R u74 Z489 74),Z3756,(R Z7367 u99 99),(R u74 Z489 74)⟩,⟨Z1402,Z5008,Z1402,Z1402⟩,⟨(R (R Z2134 u97 97) u121 121),Z5583,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6576 u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z744,Z3883,Z7551,Z744⟩,⟨(R u96 Z1558 96),Z5143,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2255 48),Z5784,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,Z6746,Z3158,Z3158⟩⟩,⟨⟨Z1025,Z4547,Z7710,Z1025⟩,⟨(R Z1787 u3 3),Z5258,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2410 48),Z6126,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3335,Z6873,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3616,Z7163,(R u70 Z289 70)⟩,⟨(R (R Z1302 u81 81) u121 121),Z4910,Z7811,(R (R Z1302 u81 81) u121 121)⟩,⟨Z2006,Z5414,Z2006,Z2006⟩,⟨(R (R Z2781 u114 114) u117 117),Z6437,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z522,Z3799,Z7384,Z522⟩,⟨(R u32 Z1431 32),Z5057,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2172 74),Z5679,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6614,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4079,(R Z7590 u34 34),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),Z5173,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u13 Z2304 13),Z5833,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3205,Z6798,Z3205,Z3205⟩⟩,⟨⟨(R u21 Z1099 21),Z4679,(R (R Z7735 u34 34) u99 99),(R u21 Z1099 21)⟩,⟨Z1860,Z5274,Z1860,Z1860⟩,⟨(R u48 Z2461 48),Z6146,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3397,Z7067,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z334,Z3661,Z7319,Z334⟩,⟨(R u74 Z1341 74),Z4932,Z7831,(R u74 Z1341 74)⟩,⟨(R u48 Z2039 48),Z5529,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u115 Z2820 115),Z6512,(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨(R Z564 u67 67),Z3831,Z7517,(R Z564 u67 67)⟩,⟨(R u13 Z1476 13),Z5076,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2202,Z5707,Z2202,Z2202⟩,⟨Z3055,Z6660,Z3055,Z3055⟩⟩,⟨⟨Z936,Z4243,Z7606,Z936⟩,⟨(R u32 Z1635 32),Z5198,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2335,Z5871,Z2335,Z2335⟩,⟨Z3250,Z6834,Z3250,Z3250⟩⟩,⟨⟨(R u21 Z1152 21),Z4762,(R Z7752 u34 34),(R u21 Z1152 21)⟩,⟨Z1906,Z5305,Z1906,Z1906⟩,⟨(R u112 Z2480 112),(R Z6254 u34 34),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3449,Z7101,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3509,(R Z7135 u34 34),Z155⟩,⟨(R u32 Z1203 32),Z4820,(R Z7776 u99 99),(R u32 Z1203 32)⟩,⟨(R u70 Z1959 70),Z5359,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6357,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u70 Z391 70),Z3706,(R (R Z7353 u34 34) u99 99),(R u70 Z391 70)⟩,⟨Z1379,Z4972,Z1379,Z1379⟩,⟨(R Z2104 u57 57),Z5565,(R Z2104 u57 57),(R Z2104 u57 57)⟩,⟨Z2879,(R Z6548 u34 34),Z2879,Z2879⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z3871,Z7539,(R u74 (R u70 Z714 70) 74)⟩,⟨(R u32 Z1523 32),Z5127,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2237 u99 99),Z5746,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6732,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z1005,Z4399,(R Z7697 u99 99),Z1005⟩,⟨(R u96 Z1657 96),Z5236,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2386 112),Z6012,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3319,Z6858,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3557,Z7151,(R Z192 u67 67)⟩,⟨(R u96 Z1242 96),Z4876,Z7798,(R u96 Z1242 96)⟩,⟨Z1990,Z5393,Z1990,Z1990⟩,⟨Z2748,(R Z6411 u34 34),Z2748,Z2748⟩⟩,⟨⟨(R u74 Z497 74),Z3761,Z7371,(R u74 Z497 74)⟩,⟨Z1409,Z5019,Z1409,Z1409⟩,⟨Z2142,Z5603,Z2142,Z2142⟩,⟨Z2991,(R Z6586 u99 99),Z2991,Z2991⟩⟩,⟨⟨(R Z771 u77 77),Z3975,Z7563,(R Z771 u77 77)⟩,⟨Z1572,Z5147,Z1572,Z1572⟩,⟨(R u112 Z2269 112),Z5801,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3167,(R Z6770 u99 99),Z3167,Z3167⟩⟩,⟨⟨Z1034,Z4575,Z7714,Z1034⟩,⟨Z1818,Z5262,Z1818,Z1818⟩,⟨(R u112 Z2430 112),(R Z6131 u34 34),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3341,Z6882,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3620,Z7169,(R u70 (R Z296 u66 66) 70)⟩,⟨Z1307,Z4920,Z7816,Z1307⟩,⟨Z2019,Z5453,Z2019,Z2019⟩,⟨(R Z2786 u114 114),Z6444,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3817,(R Z7492 u99 99),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5061,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2179,Z5686,Z2179,Z2179⟩,⟨Z3031,Z6623,Z3031,Z3031⟩⟩,⟨⟨Z895,Z4159,(R Z7594 u34 34),Z895⟩,⟨(R u96 Z1604 96),Z5183,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u13 Z2310 13),Z5848,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3211,(R Z6808 u34 34),Z3211,Z3211⟩⟩,⟨⟨(R Z1121 u6 6),Z4715,(R (R Z7739 u34 34) u99 99),(R Z1121 u6 6)⟩,⟨(R Z1866 u99 99),Z5286,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u48 Z2466 48),Z6154,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3428,(R Z7086 u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3668,Z7324,(R Z348 u67 67)⟩,⟨Z1348,Z4936,Z7847,Z1348⟩,⟨(R u48 Z2047 48),Z5537,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u115 Z2830 115),Z6519,(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R Z591 u10 10),Z3852,(R (R Z7522 u34 34) u99 99),(R Z591 u10 10)⟩,⟨(R u13 Z1482 13),Z5083,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2206,Z5720,Z2206,Z2206⟩,⟨Z3075,Z6672,Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4271,Z7613,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1640 32),Z5202,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R Z2345 u77 77),(R Z5914 u34 34),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3255,(R Z6840 u34 34),Z3255,Z3255⟩⟩,⟨⟨(R u21 Z1161 21),Z4768,(R Z7757 u34 34),(R u21 Z1161 21)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5312,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u112 Z2484 112),Z6262,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3456,(R Z7119 u99 99),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3517,(R Z7139 u99 99),Z160⟩,⟨(R u32 Z1212 32),Z4842,(R Z7780 u99 99),(R u32 Z1212 32)⟩,⟨(R u70 Z1966 70),Z5368,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u115 Z2659 115),(R Z6365 u99 99),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3713,(R Z7358 u34 34),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1385,Z4978,Z1385,Z1385⟩,⟨(R (R Z2109 u9 9) u57 57),Z5571,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2946,(R Z6558 u34 34),Z2946,Z2946⟩⟩,⟨⟨(R u13 Z736 13),Z3875,Z7543,(R u13 Z736 13)⟩,⟨(R u32 Z1533 32),Z5134,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2241 u99 99),Z5750,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3135,(R Z6738 u34 34),Z3135,Z3135⟩⟩,⟨⟨Z1015,Z4515,(R Z7701 u99 99),Z1015⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5242,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2402 48),Z6022,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3323,Z6863,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3564,Z7155,(R u70 Z275 70)⟩,⟨Z1254,Z4887,Z7802,Z1254⟩,⟨Z1996,Z5399,Z1996,Z1996⟩,⟨(R (R Z2755 u50 50) u53 53),Z6418,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3765,Z7375,(R u74 (R Z506 u66 66) 74)⟩,⟨Z1413,Z5034,Z1413,Z1413⟩,⟨(R (R Z2162 u10 10) u34 34),Z5653,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6596 u99 99),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z775,Z3999,(R Z7579 u99 99),Z775⟩,⟨(R u32 Z1576 32),Z5156,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2279 112),Z5815,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3179,Z6774,Z3179,Z3179⟩⟩,⟨⟨Z1041,Z4627,Z7718,Z1041⟩,⟨(R Z1839 u34 34),Z5266,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2434 112),Z6138,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3385,(R Z7059 u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z308,Z3649,Z7309,Z308⟩,⟨Z1325,Z4924,Z7821,Z1325⟩,⟨(R Z2026 u99 99),Z5494,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2797,(R Z6494 u34 34),Z2797,Z2797⟩⟩,⟨⟨Z542,Z3823,Z7497,Z542⟩,⟨(R u96 Z1452 96),Z5065,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z5692,Z2189,Z2189⟩,⟨Z3035,Z6632,Z3035,Z3035⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4211,(R Z7598 u99 99),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1608 96),Z5188,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u13 Z2314 13),Z5856,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3228,Z6813,Z3228,Z3228⟩⟩,⟨⟨(R u70 Z1138 70),Z4737,(R Z7743 u34 34),(R u70 Z1138 70)⟩,⟨Z1870,Z5291,Z1870,Z1870⟩,⟨(R u112 Z2472 112),Z6162,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3434,Z7091,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z353,Z3675,Z7329,Z353⟩,⟨Z1355,Z4942,Z1355,Z1355⟩,⟨(R u112 Z2061 112),Z5541,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2837 u117 117),Z6532,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u74 Z606 74),Z3858,(R Z7527 u34 34),(R u74 Z606 74)⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5097,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2211,Z5728,Z2211,Z2211⟩,⟨Z3081,Z6686,Z3081,Z3081⟩⟩,⟨⟨(R u115 Z980 115),Z4311,Z7619,(R u115 Z980 115)⟩,⟨(R u96 Z1645 96),Z5206,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),Z5943,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3262,(R Z6845 u34 34),Z3262,Z3262⟩⟩,⟨⟨Z1167,Z4776,(R Z7763 u34 34),Z1167⟩,⟨Z1932,Z5332,Z1932,Z1932⟩,⟨(R u115 (R u113 Z2602 113) 115),Z6270,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,⟨Z3465,Z7123,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3496,(R (R Z7128 u34 34) u99 99),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R Z1195 u85 85),Z4789,(R Z7768 u34 34),(R Z1195 u85 85)⟩,⟨Z1951,Z5338,Z1951,Z1951⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6280,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨(R Z375 u6 6),Z3684,Z7346,(R Z375 u6 6)⟩,⟨Z1369,Z4950,Z1369,Z1369⟩,⟨(R u112 Z2071 112),Z5549,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2853,(R Z6537 u34 34),Z2853,Z2853⟩⟩,⟨⟨(R u13 Z634 13),Z3863,(R Z7532 u99 99),(R u13 Z634 13)⟩,⟨(R Z1515 u77 77),Z5109,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2219,Z5739,Z2219,Z2219⟩,⟨Z3104,Z6696,Z3104,Z3104⟩⟩,⟨⟨Z992,Z4355,(R Z7690 u34 34),Z992⟩,⟨(R u96 Z1650 96),Z5223,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2363 48),Z5978,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6851 u99 99),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3525,(R Z7144 u99 99),Z185⟩,⟨(R u32 Z1221 32),Z4860,(R Z7786 u99 99),(R u32 Z1221 32)⟩,⟨Z1971,Z5376,Z1971,Z1971⟩,⟨(R u115 Z2664 115),Z6371,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R u65 Z452 65),Z3724,(R Z7363 u99 99),(R u65 Z452 65)⟩,⟨Z1398,Z5001,Z1398,Z1398⟩,⟨(R (R Z2130 u97 97) u121 121),Z5580,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6570 u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z741,Z3880,Z7548,Z741⟩,⟨(R u96 Z1549 96),Z5140,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2249 48),Z5764,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3155 u117 117),Z6743,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1021,Z4535,Z7707,Z1021⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5252,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2407 48),Z6116,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3328,Z6868,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3613,Z7160,(R u70 Z283 70)⟩,⟨Z1281,Z4903,Z7807,Z1281⟩,⟨Z2001,Z5407,Z2001,Z2001⟩,⟨Z2775,Z6432,Z2775,Z2775⟩⟩,⟨⟨Z512,Z3774,Z7380,Z512⟩,⟨(R u32 Z1425 32),Z5052,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2169 74),Z5660,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3009,Z6606,Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4043,Z7585,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),Z5167,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2287 112),Z5825,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3189,Z6793,Z3189,Z3189⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4647,Z7729,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1857,Z5271,Z1857,Z1857⟩,⟨(R u48 Z2457 48),Z6143,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3393,Z7064,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3656,Z7315,(R (R Z323 u3 3) u5 5)⟩,⟨(R u74 Z1336 74),Z4929,Z7826,(R u74 Z1336 74)⟩,⟨(R u48 Z2032 48),Z5524,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6506,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z560 u67 67),Z3828,(R Z7513 u99 99),(R Z560 u67 67)⟩,⟨(R u21 Z1471 21),Z5070,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2198,Z5701,Z2198,Z2198⟩,⟨(R Z3048 u121 121),Z6652,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4231,(R Z7603 u99 99),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1631 32),Z5195,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2329,Z5865,Z2329,Z2329⟩,⟨Z3236,Z6831,Z3236,Z3236⟩⟩,⟨⟨Z1148,Z4757,(R Z7748 u34 34),Z1148⟩,⟨(R (R Z1896 u5 5) u53 53),Z5298,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨(R u112 Z2477 112),Z6244,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3445,(R Z7098 u99 99),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3503,(R Z7132 u34 34),Z152⟩,⟨Z1199,Z4816,(R Z7772 u99 99),Z1199⟩,⟨Z1956,Z5356,Z1956,Z1956⟩,⟨Z2646,Z6288,Z2646,Z2646⟩⟩,⟨⟨(R u70 Z380 70),Z3701,Z7350,(R u70 Z380 70)⟩,⟨Z1375,Z4968,Z1375,Z1375⟩,⟨Z2079,Z5562,Z2079,Z2079⟩,⟨Z2867,(R Z6542 u34 34),Z2867,Z2867⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z3868,(R Z7536 u99 99),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u32 Z1520 32),Z5114,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2231,Z5743,Z2231,Z2231⟩,⟨Z3115,Z6708,Z3115,Z3115⟩⟩,⟨⟨Z997,Z4379,(R Z7694 u34 34),Z997⟩,⟨(R u96 Z1654 96),Z5229,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2377 112),Z5998,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6855 u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3536,Z7148,(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z4864,(R Z7793 u99 99),(R u96 Z1236 96)⟩,⟨Z1984,Z5389,Z1984,Z1984⟩,⟨Z2674,Z6408,Z2674,Z2674⟩⟩,⟨⟨(R u74 Z491 74),Z3758,(R Z7368 u99 99),(R u74 Z491 74)⟩,⟨Z1403,Z5013,Z1403,Z1403⟩,⟨(R (R Z2135 u97 97) u121 121),Z5585,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z2984,(R Z6580 u99 99),Z2984,Z2984⟩⟩,⟨⟨Z749,Z3884,Z7553,Z749⟩,⟨(R u96 Z1559 96),Z5144,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2259 48),Z5785,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3163,Z6747,Z3163,Z3163⟩⟩,⟨⟨Z1027,Z4551,Z7711,Z1027⟩,⟨(R (R Z1788 u3 3) u51 51),Z5259,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2411 48),Z6128,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3336,Z6874,Z3336,Z3336⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3617,Z7166,(R u70 Z293 70)⟩,⟨(R (R Z1304 u81 81) u121 121),Z4913,Z7812,(R (R Z1304 u81 81) u121 121)⟩,⟨Z2007,Z5417,Z2007,Z2007⟩,⟨(R (R Z2782 u114 114) u117 117),Z6439,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z531,Z3800,Z7386,Z531⟩,⟨(R u32 Z1432 32),Z5058,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2176,Z5680,Z2176,Z2176⟩,⟨(R (R Z3023 u51 51) u57 57),Z6616,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4091,(R Z7591 u34 34),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),Z5174,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u13 Z2305 13),Z5837,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3207,Z6799,Z3207,Z3207⟩⟩,⟨⟨(R u21 Z1100 21),Z4691,(R (R Z7736 u34 34) u99 99),(R u21 Z1100 21)⟩,⟨Z1863,Z5275,Z1863,Z1863⟩,⟨(R u48 Z2462 48),Z6148,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3399,Z7082,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z340,Z3663,Z7321,Z340⟩,⟨Z1342,Z4933,Z7832,Z1342⟩,⟨(R u48 Z2041 48),Z5531,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2821,Z6516,Z2821,Z2821⟩⟩,⟨⟨Z565,Z3832,Z7518,Z565⟩,⟨(R u21 Z1477 21),Z5077,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2203,Z5709,Z2203,Z2203⟩,⟨Z3060,Z6664,Z3060,Z3060⟩⟩,⟨⟨Z941,Z4247,Z7607,Z941⟩,⟨(R u32 Z1636 32),Z5199,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2338,Z5872,Z2338,Z2338⟩,⟨Z3251,Z6835,Z3251,Z3251⟩⟩,⟨⟨Z1155,Z4763,(R Z7753 u34 34),Z1155⟩,⟨(R (R Z1918 u97 97) u117 117),Z5306,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u112 Z2481 112),(R Z6256 u34 34),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3452,Z7103,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3510,(R Z7136 u34 34),Z157⟩,⟨(R u32 Z1206 32),Z4821,(R Z7777 u99 99),(R u32 Z1206 32)⟩,⟨(R u70 Z1960 70),Z5361,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6359,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u70 Z392 70),Z3708,(R Z7354 u34 34),(R u70 Z392 70)⟩,⟨Z1380,Z4973,Z1380,Z1380⟩,⟨(R Z2105 u9 9),Z5566,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2890,(R Z6550 u34 34),Z2890,Z2890⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z3872,Z7540,(R u74 (R u70 Z715 70) 74)⟩,⟨(R u32 Z1530 32),Z5128,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2238,Z5747,Z2238,Z2238⟩,⟨(R (R Z3130 u53 53) u57 57),Z6734,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z1009,Z4407,(R Z7698 u99 99),Z1009⟩,⟨(R u96 Z1658 96),Z5237,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2388 112),Z6014,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3320,Z6859,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3559,Z7152,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u96 Z1244 96),Z4878,Z7799,(R u96 Z1244 96)⟩,⟨Z1991,Z5395,Z1991,Z1991⟩,⟨Z2749,(R Z6414 u99 99),Z2749,Z2749⟩⟩,⟨⟨(R u74 Z498 74),Z3762,Z7372,(R u74 Z498 74)⟩,⟨Z1410,Z5028,Z1410,Z1410⟩,⟨(R Z2157 u34 34),Z5624,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6588 u99 99),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z772 u77 77),Z3983,Z7565,(R Z772 u77 77)⟩,⟨(R u32 Z1573 32),Z5151,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),Z5806,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3175,Z6771,Z3175,Z3175⟩⟩,⟨⟨Z1036,Z4579,Z7715,Z1036⟩,⟨Z1824,Z5263,Z1824,Z1824⟩,⟨(R u112 Z2431 112),(R Z6134 u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3351,Z7054,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3644,Z7171,(R u70 (R Z298 u66 66) 70)⟩,⟨Z1314,Z4921,Z7818,Z1314⟩,⟨Z2023,Z5459,Z2023,Z2023⟩,⟨Z2787,Z6446,Z2787,Z2787⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3820,Z7493,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5062,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2180 74),Z5687,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3032,Z6624,Z3032,Z3032⟩⟩,⟨⟨Z897,Z4171,(R Z7595 u34 34),Z897⟩,⟨(R u96 Z1605 96),Z5184,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u13 Z2311 13),Z5849,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3222,(R Z6809 u99 99),Z3222,Z3222⟩⟩,⟨⟨(R u70 Z1133 70),Z4719,(R (R Z7740 u34 34) u99 99),(R u70 Z1133 70)⟩,⟨(R Z1867 u99 99),Z5287,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u48 Z2468 48),Z6156,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3430,Z7087,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3670,Z7325,(R Z349 u67 67)⟩,⟨(R u74 Z1350 74),Z4938,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2048 48),Z5538,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u115 Z2831 115),Z6520,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R u74 Z593 74),Z3854,(R Z7523 u34 34),(R u74 Z593 74)⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5086,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2208,Z5723,Z2208,Z2208⟩,⟨Z3077,Z6676,Z3077,Z3077⟩⟩,⟨⟨Z967,Z4275,Z7614,Z967⟩,⟨(R u32 Z1642 32),Z5203,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),Z5930,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3258,(R Z6841 u34 34),Z3258,Z3258⟩⟩,⟨⟨(R u21 Z1162 21),Z4770,(R Z7758 u34 34),(R u21 Z1162 21)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5328,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u112 Z2485 112),Z6266,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3458,Z7120,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3519,(R Z7140 u99 99),Z161⟩,⟨(R u32 Z1215 32),Z4843,(R Z7781 u99 99),(R u32 Z1215 32)⟩,⟨Z1967,Z5369,Z1967,Z1967⟩,⟨(R u115 Z2660 115),(R Z6366 u99 99),(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3715,(R Z7359 u34 34),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1388,Z4983,Z1388,Z1388⟩,⟨Z2110,Z5573,Z2110,Z2110⟩,⟨Z2958,(R Z6560 u34 34),Z2958,Z2958⟩⟩,⟨⟨(R u13 Z737 13),Z3876,Z7544,(R u13 Z737 13)⟩,⟨(R u32 Z1534 32),Z5136,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2242,Z5751,Z2242,Z2242⟩,⟨Z3141,(R Z6739 u99 99),Z3141,Z3141⟩⟩,⟨⟨Z1016,Z4519,(R Z7703 u99 99),Z1016⟩,⟨Z1749,Z5247,Z1749,Z1749⟩,⟨(R u48 Z2403 48),Z6026,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3324,Z6864,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3566,Z7156,(R u70 Z276 70)⟩,⟨Z1255,Z4888,Z7803,Z1255⟩,⟨Z1997,Z5401,Z1997,Z1997⟩,⟨(R (R Z2756 u50 50) u53 53),Z6420,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3767,Z7376,(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1414 32),Z5035,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,Z5655,Z2164,Z2164⟩,⟨(R Z2998 u114 114),(R Z6598 u99 99),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z777,Z4007,Z7580,Z777⟩,⟨(R u32 Z1577 32),Z5160,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2280 112),Z5816,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3180,Z6775,Z3180,Z3180⟩⟩,⟨⟨(R u21 Z1044 21),Z4631,Z7719,(R u21 Z1044 21)⟩,⟨(R Z1840 u34 34),Z5267,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u112 Z2435 112),Z6139,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3386,Z7060,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z309,Z3651,(R Z7310 u34 34),Z309⟩,⟨(R Z1328 u10 10),Z4925,Z7822,(R Z1328 u10 10)⟩,⟨Z2027,Z5501,Z2027,Z2027⟩,⟨Z2807,(R Z6495 u34 34),Z2807,Z2807⟩⟩,⟨⟨Z545,Z3824,Z7498,Z545⟩,⟨(R u96 Z1456 96),Z5066,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2191,Z5693,Z2191,Z2191⟩,⟨(R u115 Z3042 115),Z6636,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4215,(R Z7599 u99 99),(R (R Z907 u17 17) u50 50)⟩,⟨Z1624,Z5189,Z1624,Z1624⟩,⟨(R u13 Z2315 13),Z5857,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3229,Z6814,Z3229,Z3229⟩⟩,⟨⟨Z1139,Z4739,(R Z7744 u34 34),Z1139⟩,⟨Z1871,Z5292,Z1871,Z1871⟩,⟨(R u112 Z2473 112),Z6164,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3436,Z7092,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z359,Z3677,Z7330,Z359⟩,⟨Z1360,Z4944,Z1360,Z1360⟩,⟨(R u112 Z2064 112),Z5543,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,(R (R Z6533 u34 34) u99 99),Z2840,Z2840⟩⟩,⟨⟨Z616,Z3859,(R Z7528 u34 34),Z616⟩,⟨Z1499,Z5100,Z1499,Z1499⟩,⟨Z2212,Z5730,Z2212,Z2212⟩,⟨Z3092,Z6688,Z3092,Z3092⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4315,Z7627,(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1646 96),Z5211,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),Z5951,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3264,(R Z6847 u34 34),Z3264,Z3264⟩⟩,⟨⟨Z1173,Z4777,(R Z7764 u34 34),Z1173⟩,⟨(R Z1945 u34 34),Z5333,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6272,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,⟨Z3467,Z7124,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39928 ok39928)
