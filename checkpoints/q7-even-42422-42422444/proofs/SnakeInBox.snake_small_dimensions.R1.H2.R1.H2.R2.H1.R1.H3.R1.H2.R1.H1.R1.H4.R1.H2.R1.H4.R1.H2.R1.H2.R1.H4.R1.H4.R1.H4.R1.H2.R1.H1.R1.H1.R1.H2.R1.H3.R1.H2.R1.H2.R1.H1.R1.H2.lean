import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s12664 : Store4 := (node (node (node (node (node (lf 90117) (lf 46734143692805) (lf 3391829) (lf 1125984577425801242)) (node (lf 32437673631771) (lf 52232641470535) (lf 738678858970333196) (lf 134148203790386)) (node (lf 128104447402149) (lf 136355549880488) (lf 9003056017858387312648) (lf 128104447402149)) (node (lf 30239992635415) (lf 3252619) (lf 78070829072398) (lf 30239992635415))) (node (node (lf 1812045835) (lf 99135754527527676485877768) (lf 3285391) (lf 9224470999834437779482)) (node (lf 12684861581) (lf 14564384921) (lf 17248337958) (lf 135247849734212)) (node (lf 26941055082509) (lf 1684412239320891446) (lf 6051225687487578062860) (lf 26941055082509)) (node (lf 16711622839) (lf 3195163) (lf 90163309215766) (lf 16711622839))) (node (node (lf 112161729937549) (lf 1486237360290627594) (lf 774698303698001936) (lf 1125990074983956516)) (node (lf 1319069) (lf 6241820701) (lf 17248993398) (lf 1126034055449444422)) (node (lf 11879702671) (lf 2056315) (lf 9395798028) (lf 11879702671)) (node (lf 4094124085) (lf 3457327) (lf 557078) (lf 4094124085))) (node (node (lf 12080873624) (lf 14027399313) (lf 7896107283534492270646) (lf 1107976775717666854)) (node (lf 10846928735012546469922) (lf 2105567) (lf 90169080578056) (lf 10846928735012546469922)) (node (lf 16174686353) (lf 2089087) (lf 9529638926) (lf 16174686353)) (node (lf 12819226783) (lf 3211591) (lf 90170288537626) (lf 12819226783)))) (node (node (node (lf 2483101701) (lf 1459212463588810756) (lf 3408225) (lf 1098962979258941466)) (node (lf 10404368998033204142090) (lf 65426780905495) (lf 10805673996) (lf 15570108466)) (node (lf 128105521160359) (lf 16913105068) (lf 6051171644292049518604) (lf 128105521160359)) (node (lf 135802102669479) (lf 3326211) (lf 1125977980356050958) (lf 135802102669479))) (node (node (lf 221195) (lf 127557846040777) (lf 3211639) (lf 91270471270436)) (node (lf 34636696870935) (lf 1794139) (lf 134149076582468) (lf 16509747268)) (node (lf 1450157) (lf 139654621749462) (lf 738667309400621068) (lf 1450157)) (node (lf 12416524441) (lf 3522845) (lf 1107975676205760534) (lf 12416524441))) (node (node (lf 9961593105864873598986) (lf 5436448837) (lf 117658348077086) (lf 127554355527716)) (node (lf 319523) (lf 14832738461) (lf 630578717978099720) (lf 16509747282)) (node (lf 105015105872015) (lf 69827243499579) (lf 1044912086343794700) (lf 105015105872015)) (node (lf 12685107357) (lf 3309875) (lf 134148203790358) (lf 12685107357))) (node (node (lf 116560313417880) (lf 185823237144659) (lf 9298122883533751631926) (lf 135251071254566)) (node (lf 100067236446375) (lf 2105565) (lf 74771354501128) (lf 100067236446375)) (node (lf 1378133375436873762) (lf 140204578693311) (lf 693632411296284686) (lf 1378133375436873762)) (node (lf 1564849) (lf 3424585) (lf 91269800181786) (lf 1564849)))) (node (node (node (lf 4630814725) (lf 179225630408775) (lf 3539297) (lf 1107970178647998490)) (node (lf 119857371906203) (lf 16510550231) (lf 17247551510) (lf 16778215474)) (node (lf 128104447385737) (lf 66528305913909) (lf 9002650696090946486284) (lf 128104447385737)) (node (lf 135252682408119) (lf 3178765) (lf 134149948997646) (lf 135252682408119))) (node (node (lf 42334217707533) (lf 5302231051) (lf 3187075) (lf 90164651655204)) (node (lf 122606218076303) (lf 8255135771) (lf 2105414) (lf 135247849734214)) (node (lf 12684992653) (lf 139654554370230) (lf 8560036924712169029644) (lf 12684992653)) (node (lf 33539064487963) (lf 3326245) (lf 4698030102) (lf 33539064487963))) (node (node (lf 9346855575561) (lf 5302181903) (lf 119858310889516) (lf 91264028917798)) (node (lf 29139809902597) (lf 14967070935) (lf 78074452492296) (lf 29139809902597)) (node (lf 11879702701) (lf 13946306040904549089338) (lf 1125976880844423180) (lf 11879702701)) (node (lf 4228309039) (lf 3350935) (lf 135247849734166) (lf 4228309039))) (node (node (lf 1252047979033116695) (lf 48933972369477) (lf 8043744299713359953998) (lf 127550328700978)) (node (lf 1384489) (lf 2105553) (lf 74772294172680) (lf 1384489)) (node (lf 11363716799950966136882) (lf 2105597) (lf 9076491716680959082510) (lf 11363716799950966136882)) (node (lf 2105533) (lf 3293515) (lf 10335174682) (lf 2105533)))) (node (node (node (lf 109961364504713) (lf 48933166964805) (lf 3260771) (lf 9224416956638909235226)) (node (lf 10478164998020239958028) (lf 5973385289) (lf 17248239642) (lf 573508)) (node (lf 1425580) (lf 138555110105268) (lf 76971317051404) (lf 1425580)) (node (lf 3825639465) (lf 3211543) (lf 84667093172246) (lf 3825639465))) (node (node (lf 95118293082253) (lf 7181393999) (lf 3342715) (lf 90165456977956)) (node (lf 270367) (lf 137453719216282) (lf 671777) (lf 1108013059601662022)) (node (lf 12684992653) (lf 136905775325369) (lf 1044912086343630860) (lf 12684992653)) (node (lf 12819325083) (lf 3326247) (lf 137447141163030) (lf 12819325083))) (node (node (lf 97316511015049) (lf 5436448841) (lf 139650191573046) (lf 1107976775717650470)) (node (lf 11544101029) (lf 14966972575) (lf 693629112761401352) (lf 11544101029)) (node (lf 11879686313) (lf 138555311210682) (lf 78069889155086) (lf 11879686313)) (node (lf 17114325179) (lf 3260741) (lf 738675004639838234) (lf 17114325179))) (node (node (lf 14564139161) (lf 12544308438262711230546) (lf 9371927891819419615318) (lf 137447141310514)) (node (lf 57727112224777) (lf 1908841) (lf 1098953083654291464) (lf 57727112224777)) (node (lf 12685058213) (lf 3187075) (lf 9529868302) (lf 12685058213)) (node (lf 1450145) (lf 3227987) (lf 1044919782925172762) (lf 1450145))))) (node (node (node (node (lf 286725) (lf 46734412128261) (lf 3424597) (lf 84667898839066)) (node (lf 32437673615371) (lf 65426781003847) (lf 1157515273583230988) (lf 135247849635890)) (node (lf 97318121824393) (lf 136355079848104) (lf 134149546344456) (lf 97318121824393)) (node (lf 65424633258023) (lf 3260675) (lf 9530032142) (lf 65424633258023))) (node (node (lf 106507) (lf 99135754527527676485861384) (lf 3482023) (lf 9224480007033692536858)) (node (lf 8117414157133615939724) (lf 14564368585) (lf 8657616946) (lf 137447141425220)) (node (lf 1351112876781576204) (lf 1684415537855774774) (lf 8559982881516640485388) (lf 1351112876781576204)) (node (lf 12416622761) (lf 3244315) (lf 90164517175318) (lf 12416622761))) (node (node (lf 112161730035853) (lf 1486246157188956170) (lf 918813493921341456) (lf 11006525476)) (node (lf 1319065) (lf 14832853205) (lf 17249026170) (lf 1126035154961088582)) (node (lf 12819226791) (lf 69827377979483) (lf 1107962482066489356) (lf 12819226791)) (node (lf 4094074925) (lf 3162419) (lf 135247849619478) (lf 4094074925))) (node (node (lf 14228357272) (lf 16174948497) (lf 7896125297933001785398) (lf 1125991174495584294)) (node (lf 1324083581899038754) (lf 1826977) (lf 747672309497905160) (lf 1324083581899038754)) (node (lf 32439284441139) (lf 14093889002893577273406) (lf 1107963581577740302) (lf 32439284441139)) (node (lf 17114325167) (lf 3260743) (lf 9002749782979330211866) (lf 17114325167)))) (node (node (node (lf 4630585349) (lf 1459212463857246212) (lf 3440993) (lf 1107970178647900186)) (node (lf 10404369013426366930954) (lf 103367511432038939215052822) (lf 738678859104550926) (lf 1099005860212703282)) (node (lf 128104447402121) (lf 16175145137) (lf 639588117598289932) (lf 128104447402121)) (node (lf 135802505322663) (lf 3350935) (lf 9530130446) (lf 135802505322663))) (node (node (lf 1155085) (lf 118761216090248) (lf 3252619) (lf 90164517290020)) (node (lf 52228882915351) (lf 8255135827) (lf 8657715270) (lf 16778215492)) (node (lf 12684992677) (lf 139654621749430) (lf 90169349013516) (lf 12684992677)) (node (lf 16711622825) (lf 3440927) (lf 91264028819478) (lf 16711622825))) (node (node (lf 96217938927759) (lf 5167947789) (lf 100066832859176) (lf 134151425392676)) (node (lf 417827) (lf 6376087639) (lf 630578719320277000) (lf 16778215506)) (node (lf 855780697969049742) (lf 13946306041455445885018) (lf 9395814412) (lf 855780697969049742)) (node (lf 12685058221) (lf 3326259) (lf 135247849635862) (lf 12685058221))) (node (node (lf 47832447049751) (lf 185823505580115) (lf 8043744288718243676218) (lf 137450094542886)) (node (lf 11678318759) (lf 1810593) (lf 74772294025224) (lf 11678318759)) (node (lf 1482805) (lf 1153061708849987774) (lf 8559982882616152113166) (lf 1482805)) (node (lf 1564833) (lf 3457353) (lf 84666959151130) (lf 1564833)))) (node (node (node (lf 40134926016521) (lf 179226167279687) (lf 3162467) (lf 127553684439066)) (node (lf 119859250954395) (lf 16510599383) (lf 17247649814) (lf 1126035154961088562)) (node (lf 128105521160329) (lf 1675405039931916340) (lf 76969169567756) (lf 128105521160329)) (node (lf 135252279746726) (lf 3244301) (lf 137448483930126) (lf 135252279746726))) (node (node (lf 42334217805837) (lf 7181393997) (lf 3219847) (lf 1044925280483311652)) (node (lf 855771900802187406) (lf 138003676356763) (lf 134151224066118) (lf 137447141425222)) (node (lf 1548461) (lf 2039929) (lf 91268860657676) (lf 1548461)) (node (lf 67623924949019) (lf 3162407) (lf 5503336470) (lf 67623924949019))) (node (node (lf 44531361898509) (lf 6375989263) (lf 119858847760436) (lf 11140481062)) (node (lf 10773096719422698307588) (lf 17114587355) (lf 738665108095549448) (lf 10773096719422698307588)) (node (lf 11879702697) (lf 139654890217690) (lf 1044912086343893004) (lf 11879702697)) (node (lf 12819325111) (lf 3522881) (lf 16375513110) (lf 12819325111))) (node (node (lf 1253401) (lf 51132995625029) (lf 9298122896727891165262) (lf 557106)) (node (lf 22542605918217) (lf 1712289) (lf 1044909887320522760) (lf 22542605918217)) (node (lf 11363716799950966136868) (lf 2105593) (lf 90169483231246) (lf 11363716799950966136868)) (node (lf 1515697) (lf 3342667) (lf 1107970178647736346) (lf 1515697)))) (node (node (node (lf 109962438246537) (lf 57729259987013) (lf 3309923) (lf 134150754304026)) (node (lf 10537361549) (lf 14564384981) (lf 90170758414372) (lf 134148203790404)) (node (lf 1523884) (lf 136355885252788) (lf 1044912086343401484) (lf 1523884)) (node (lf 12416639157) (lf 3277079) (lf 1098962979258581014) (lf 12416639157))) (node (node (lf 112711552966797) (lf 6107553803) (lf 3416479) (lf 11006427172)) (node (lf 270365) (lf 137453853434010) (lf 1056850) (lf 16375513158)) (node (lf 1433647) (lf 136905641238745) (lf 76970512121868) (lf 1433647)) (node (lf 16845889723) (lf 3408169) (lf 4698177558) (lf 16845889723))) (node (node (lf 114908697043081) (lf 14027432137) (lf 119861129461846) (lf 1044926379994955814)) (node (lf 12080971941) (lf 106390194915959185433296928) (lf 738665109035188232) (lf 12080971941)) (node (lf 11879686289) (lf 2072701) (lf 78070023372814) (lf 11879686289)) (node (lf 12819292335) (lf 3293509) (lf 738675005847797786) (lf 12819292335))) (node (node (lf 119309428007049) (lf 12544308438262711230532) (lf 725156514947497992) (lf 5503500338)) (node (lf 89464347826477860678565896) (lf 66527500509225) (lf 1125974681821167624) (lf 89464347826477860678565896)) (node (lf 16443154597) (lf 3195139) (lf 1107963581577969678) (lf 16443154597)) (node (lf 9445588753034933305504) (lf 3277139) (lf 10335322138) (lf 9445588753034933305504))))) (node (node (node (node (lf 141839281766404) (lf 1459212463857270853) (lf 3539287) (lf 1044919782925189146)) (node (lf 50029859659787) (lf 47834326425623) (lf 747686058225090572) (lf 671794)) (node (lf 128104984289447) (lf 1007723) (lf 137448081276936) (lf 128104984289447)) (node (lf 65424633258007) (lf 3293443) (lf 1098956382189174798) (lf 65424633258007))) (node (node (lf 1812062219) (lf 128107132035209) (lf 3178869) (lf 747687702660694052)) (node (lf 1302559) (lf 14564368537) (lf 2105394) (lf 15570108484)) (node (lf 11879686309) (lf 140204444672215) (lf 9224065668171392303116) (lf 11879686309)) (node (lf 12416622745) (lf 3277083) (lf 90164651393046) (lf 12416622745))) (node (node (lf 43433863667727) (lf 1486246157188972554) (lf 774704900767768604) (lf 1107975676206137380)) (node (lf 1319057) (lf 14832853197) (lf 5239505895649074839560) (lf 15570108498)) (node (lf 11745419407) (lf 69827377979451) (lf 1125976880844406796) (lf 11745419407)) (node (lf 12685107381) (lf 3195187) (lf 5503500310) (lf 12685107381))) (node (node (lf 14228553880) (lf 50033618231379) (lf 7896161326730020814902) (lf 11140743206)) (node (lf 1324087979945549858) (lf 1810649) (lf 747672309632122888) (lf 1324087979945549858)) (node (lf 1378131176279400482) (lf 140204578889951) (lf 1125977980355657742) (lf 1378131176279400482)) (node (lf 96718788214909369626001440) (lf 3293511) (lf 9076536759274302636058) (lf 96718788214909369626001440)))) (node (node (node (lf 2483134469) (lf 47834058006599) (lf 3473761) (lf 1125984577425817626)) (node (lf 10404369013426501148682) (lf 135254830153943) (lf 78073983189006) (lf 16375513138)) (node (lf 97318121808009) (lf 1153054011328954544) (lf 639588118403596300) (lf 97318121808009)) (node (lf 104465954168998) (lf 3449251) (lf 1107963581578231822) (lf 104465954168998))) (node (node (lf 24740957921293) (lf 6107553869) (lf 3277175) (lf 11006263332)) (node (lf 52228882915343) (lf 6107586587) (lf 17247649862) (lf 671814)) (node (lf 11611185293) (lf 136356019486902) (lf 747674508521160716) (lf 11611185293)) (node (lf 16711622809) (lf 3178789) (lf 11140382742) (lf 16711622809))) (node (node (lf 95668115996815) (lf 120960239378572) (lf 119858042454056) (lf 135250937036836)) (node (lf 1351717) (lf 6376054863) (lf 8559919828922833928200) (lf 1351717)) (node (lf 3288719405) (lf 13946306041455445753914) (lf 1098955282677547020) (lf 3288719405)) (node (lf 12684992669) (lf 3391797) (lf 137447141326870) (lf 12684992669))) (node (node (lf 1252030385236410391) (lf 185823505596499) (lf 9298122885732774887482) (lf 4698177586)) (node (lf 12215189671) (lf 1777873) (lf 9127215112) (lf 12215189671)) (node (lf 33538661834789) (lf 1056895) (lf 84671925010446) (lf 33538661834789)) (node (lf 2105535) (lf 3195211) (lf 84667093368858) (lf 2105535)))) (node (node (node (lf 92919001391241) (lf 179226167328839) (lf 3195235) (lf 9003056027753991962650)) (node (lf 119859250970779) (lf 5973401685) (lf 1318934) (lf 5503500356)) (node (lf 6789194545579406164104) (lf 1675407238955171892) (lf 76970377527308) (lf 6789194545579406164104)) (node (lf 135252682399910) (lf 3211535) (lf 738675003700232214) (lf 135252682399910))) (node (node (lf 81000834017446539126980612) (lf 6107537419) (lf 3244411) (lf 11006410788)) (node (lf 999903581619609754) (lf 137453853442267) (lf 135250735710278) (lf 15570108486)) (node (lf 1417357) (lf 136905775554793) (lf 76970377756684) (lf 1417357)) (node (lf 12685107355) (lf 3211559) (lf 409622) (lf 12685107355))) (node (node (lf 79724190736521) (lf 14899871951) (lf 117659958689846) (lf 1044926379994939430)) (node (lf 10773132748219717271556) (lf 14967070879) (lf 74771354271752) (lf 10773132748219717271556)) (node (lf 11879702673) (lf 139654890217658) (lf 693632409685639182) (lf 11879702673)) (node (lf 12819325103) (lf 3547567) (lf 16778215446) (lf 12819325103))) (node (node (lf 10330573028833030774792) (lf 64327135158341) (lf 9371909873022863589454) (lf 134148203774002)) (node (lf 57727112241189) (lf 9445732885817342951584) (lf 9127362568) (lf 57727112241189)) (node (lf 12416622757) (lf 2105585) (lf 78070023602190) (lf 12416622757)) (node (lf 1515681) (lf 3162451) (lf 1125984577425653786) (lf 1515681)))) (node (node (node (lf 109962438312073) (lf 40136939708425) (lf 3342691) (lf 137449289236506)) (node (lf 12684861595) (lf 14564384969) (lf 90170758578212) (lf 135247849635908)) (node (lf 1523886) (lf 138554908508340) (lf 1098955282677153804) (lf 1523886)) (node (lf 12416639145) (lf 3293463) (lf 1107970178647539734) (lf 12416639145))) (node (node (lf 94568470151309) (lf 7181295627) (lf 3473791) (lf 1098968476817080356)) (node (lf 270361) (lf 6241869909) (lf 2105426) (lf 16778215494)) (node (lf 1360121175547961358) (lf 136905641238713) (lf 76971317428236) (lf 1360121175547961358)) (node (lf 16845856923) (lf 3506473) (lf 5503483926) (lf 16845856923))) (node (node (lf 7674638256168252850316) (lf 16174948557) (lf 139654889193596) (lf 11140644902)) (node (lf 12081004709) (lf 1827037) (lf 738665110243147784) (lf 12081004709)) (node (lf 11879653521) (lf 16980599029) (lf 78070828679182) (lf 11879653521)) (node (lf 12819292319) (lf 3342661) (lf 738675006787321882) (lf 12819292319))) (node (node (lf 972878685320454280) (lf 134155184308437) (lf 88519813414920) (lf 127550328717362)) (node (lf 101716168335525) (lf 1621361843598065704) (lf 9127477256) (lf 101716168335525)) (node (lf 1499191) (lf 3219847) (lf 78070023749646) (lf 1499191)) (node (lf 46734412161093) (lf 3293523) (lf 1098962979258925082) (lf 46734412161093))))) (node (node (node (node (lf 872488965) (lf 1459208065542299652) (lf 3318163) (lf 10335338522)) (node (lf 50031738740763) (lf 65426781003799) (lf 88520081686540) (lf 135247849734194)) (node (lf 101716168335497) (lf 16913399980) (lf 639588114377064460) (lf 101716168335497)) (node (lf 65424633159703) (lf 3318163) (lf 1107963581578133518) (lf 65424633159703))) (node (node (lf 122891) (lf 128107668906121) (lf 3342709) (lf 747687702794911780)) (node (lf 17044242358287) (lf 16711884953) (lf 1318980) (lf 16375513156)) (node (lf 11879686285) (lf 140204444672183) (lf 6125057699778824273932) (lf 11879686285)) (node (lf 16711622837) (lf 3326235) (lf 11006148630) (lf 16711622837))) (node (node (lf 9961593105863934074890) (lf 1679437) (lf 918820090991108124) (lf 1125990074984054820)) (node (lf 303139) (lf 14832804045) (lf 6124949611188743929864) (lf 16375513170)) (node (lf 12819226767) (lf 68727731871803) (lf 76971317444620) (lf 12819226767)) (node (lf 12685107373) (lf 3277107) (lf 573462) (lf 12685107373))) (node (node (lf 14228553884) (lf 1522266157846528083) (lf 8043744286519220420662) (lf 134151559610406)) (node (lf 1324087980348203042) (lf 1810641) (lf 8560036922513145774088) (lf 1324087980348203042)) (node (lf 1378133375302656034) (lf 140204578889919) (lf 6051225688587089690638) (lf 1378133375302656034)) (node (lf 1564857) (lf 3342663) (lf 9224110711864247484442) (lf 1564857)))) (node (node (node (lf 4630618117) (lf 1468220762757857351) (lf 3514795) (lf 10335436826)) (node (lf 102265185861787) (lf 14899937495) (lf 17248141326) (lf 16509747250)) (node (lf 101716168319113) (lf 2007157) (lf 78074720927756) (lf 101716168319113)) (node (lf 1107989974287311014) (lf 3547567) (lf 127552879132686) (lf 1107989974287311014))) (node (node (lf 42333143965709) (lf 7181295693) (lf 3449251) (lf 1107975676205875236)) (node (lf 86441664369572614550798358) (lf 67626072694811) (lf 1056838) (lf 134148203888710)) (node (lf 1417381) (lf 1144050661371592886) (lf 747674508655378444) (lf 1417381)) (node (lf 1531963) (lf 3309861) (lf 4563812374) (lf 1531963))) (node (node (lf 113261375783055) (lf 1695823) (lf 918828887084204067) (lf 137449960325156)) (node (lf 29140078370853) (lf 6376054815) (lf 76974940848136) (lf 29140078370853)) (node (lf 3288719401) (lf 13946297033705294348346) (lf 1107962482066505740) (lf 3288719401)) (node (lf 16980091053) (lf 3424565) (lf 671766) (lf 16980091053))) (node (node (lf 1252047979033067543) (lf 1744981) (lf 9371909862027747311674) (lf 5503483954)) (node (lf 12215238823) (lf 2105561) (lf 1125974681821003784) (lf 12215238823)) (node (lf 64324987412517) (lf 2105599) (lf 9002704740385986658318) (lf 64324987412517)) (node (lf 1548449) (lf 3244363) (lf 1044919782925025306) (lf 1548449)))) (node (node (node (lf 92369178460297) (lf 1646665) (lf 3228003) (lf 9076843004048964386842)) (node (lf 1286173) (lf 5973401673) (lf 141303753916438) (lf 127550328717380)) (node (lf 12550791341) (lf 138555110105300) (lf 76970511745036) (lf 12550791341)) (node (lf 3825655861) (lf 3244303) (lf 84666958954518) (lf 3825655861))) (node (node (lf 81000834017453136196747268) (lf 7181279243) (lf 3277179) (lf 1125990074983940132)) (node (lf 999903581619609742) (lf 122060556427418) (lf 141303753916486) (lf 1099005860212703302)) (node (lf 11611185293) (lf 136905775456441) (lf 76970511974412) (lf 11611185293)) (node (lf 16845873339) (lf 3309863) (lf 135247849472022) (lf 16845873339))) (node (node (lf 97316511015053) (lf 5436465225) (lf 119858981978166) (lf 11140628518)) (node (lf 10773132750418740527108) (lf 17114587351) (lf 74771488489480) (lf 10773132750418740527108)) (node (lf 16174686383) (lf 1144052860663316666) (lf 78068681195534) (lf 16174686383)) (node (lf 12819325087) (lf 3178821) (lf 1126035154961088534) (lf 12819325087))) (node (node (lf 12416393353) (lf 64327672045637) (lf 9298140915524447191126) (lf 135247849619506)) (node (lf 57727112241161) (lf 23757406242) (lf 1125974681821151240) (lf 57727112241161)) (node (lf 16443187381) (lf 3162371) (lf 78070828908558) (lf 16443187381)) (node (lf 2105529) (lf 3195219) (lf 84667093516314) (lf 2105529)))) (node (node (node (lf 1006739467) (lf 57729259986953) (lf 3211625) (lf 9076897047244492931098)) (node (lf 14832345243) (lf 16711885015) (lf 1044926383820439590) (lf 671812)) (node (lf 1417261) (lf 66528440148023) (lf 1125976880844029964) (lf 1417261)) (node (lf 12416639129) (lf 3490073) (lf 1125984577425457174) (lf 12416639129))) (node (node (lf 112160656195725) (lf 7181393931) (lf 702640709056036880) (lf 1107975676206039076)) (node (lf 1319071) (lf 6241820749) (lf 141303753916498) (lf 1108019656671526982)) (node (lf 11879702695) (lf 9445854497302006923448) (lf 1044912086343778316) (lf 11879702695)) (node (lf 1126004373065261210) (lf 3440941) (lf 127550328700950) (lf 1126004373065261210))) (node (node (lf 7674638256168252850312) (lf 14027432081) (lf 7896026204447548293148) (lf 1098969576328708134)) (node (lf 1368103) (lf 1827033) (lf 738665110377365512) (lf 1368103)) (node (lf 16174686377) (lf 16980549821) (lf 1044913185855029262) (lf 16174686377)) (node (lf 17114325175) (lf 3162439) (lf 8560027925209495666714) (lf 17114325175))) (node (node (lf 1269787) (lf 1761367) (lf 725164211797442572) (lf 573490)) (node (lf 92919941079177) (lf 136355549880520) (lf 1125974681821265928) (lf 92919941079177)) (node (lf 34638307680295) (lf 3227907) (lf 9530015758) (lf 34638307680295)) (node (lf 42336097181701) (lf 3342675) (lf 1107970178647883802) (lf 42336097181701))))))
set_option maxRecDepth 524288 in
private def p12664 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7c1c3424f849e0842380c7010415006602a80188e1706f408d4701818e0f5a1dac0c907691be60c086cc8def0ab413546f38022081a374c6eb078e1b32373c13b02311b9604d8066874300941d046db83060e3236bc01104151b4e07a80e28b4703fc06c44c38dee059a260c1bd08dd12fe20d821487ab09a40b783d4897b06440764351886e0d4225bc025070d12c609a8118895b0f5c10444a581960bda250c2ab04d900d600f80348933004406943d3803e0f4a24bc6f70d990d161a280e4892303fc07543df87be0842238c4710d9910ae0be842a891f05f40764479830a05a223bc1cb02a207ea18ac275062911d60c186cc88e7044406d4421850e1082236c283042511ae08080ea886709bc154826a83cf0f1c1c141958db6034a0c9c19503ce064a218c1870306155a217c3ad07d1015e02b803c86f30de4103442b82d61b32212c00b06fd108e1b083228843061c03843e981e60fa220fc1870d9d10760b786cc87530ea417b441b8e0209a2208c00b070d10361c383c90d99102e0ce8190880f097c02f405182f2037201ac05100690fb6269800b0b450fa600480d287ab1bc436643d380a2001c1bf837500690f460b783cb8d9a1ba406a43c18136010a1d4c3fd04d10db6156826c86c7094410a40d786da0d8a069c0c701a5035606380d6817b031c06a4075817a01d21d3c3d5075100161e88004874b0f441e5439d87a20e9a1cbc40707390e4e21183c0871310bc1f4437b88420e921bac42b07250dce219841e86e310c421242f788360bda16dc41105b50dbe20682da86d7102c16d4005871200121abc37b000902be05c80ae868f032c37341678196059a072c0c901c9038606480e081c70324071434386de1c7a1a0c0c50e41017e062805e80bb031402e40a38182028a05bc0bf016d02d605f80b4861b0dd4186433f86de0daa164c373067d00ee0e6803a83cb079416d82c907a50cbe04d809285e307941ea83d283db0a0c0f642ef804a0e5a174c13b0239063e0c784b085c306bc12ac11f0235063e0c7837306de0bbc17086d283ef032c37941ed85561c120c7c18f03ee128426184c106e20dbc23584bd03da123c236870505520d5c24c41f7831e128418282f105c2095425280cb03da123c2368027083a11dc1a1821505520ba20f6c1f703da064414642e987da0912146c14501dd063e0c78347098507c60de811c831f037c197834105de0ba4170828d056a063c0f843478df206f41b8836f06a907c62488346831f037c0f881bd031d11c636a83c4865f0dcc1b782ef05c207dc0f6818d051e0cba1abc1bd06ad10b6144821487c7085419083e3084210b221bc421086d063e17082ef051a063c258446f826a046a236c251096111ae23c84b082d3032c0b44469818e1c6a1c6c70b0d9d0d0e1b8836f08e611d41a18470868f0dc41b7838d068e11bc1a1846c88b30c1401482b104890e361b8836f071a11aa200c0cb0dc90e16064840081cf039c1a2c005070a0eda0c7c1ed03ee063c1b884c30942130425284bd0192060c141845908d20d141a186f289270bdc00283850835124623b8491096d11de23c847686fb04ec1be4491892212b223cc2830512124a23bc4bf050a125a20ec27f0dad0f8610a800507c210cc1bd43b5876a03921c6c477068a11e21a4c41d05ed0d1e1a4834707191b8e064870e872f029c02480050dc60e5a390c15b00b91c7e169836a88bb01dc0324403828a04721c6c37106de117213cc38d080609e204cc0bb0131103e09680d8873f103c1cf471d878a10a6219842887070e0c00241658192059238dc20b0876035238cc14501d51c260bd80dc8827104c17b43eb88460faa1efc6dd07bd11661b7845888770ebc1edc40707b50f5e17b83d70862104a0f8c1f103da1be40df440984da0fee00283fb08420e0a200c3b501cd0ee61dc870904250e3e0c0837c84f70b6c200827a85930e3c208403b81820b2401d80a28803102421d8400873310cc1cc4647855a191a1e6c43b07990e8e21583a28907120c24081fa879f074c08e4175885e0f3a059c0bf016503f60ba80fd01b501f6061807c8e2f0fbc1fc471587f210d621584348e2704d401e4711825a00f2387c3b501c5105620a82f6873710841cd43e5880e0f921bfc37f00091c361d683b2870f00141c2c38707090e2e1c583b88e170ee410a870987160f9a1d0c0a7011a01241d0839588660e521bec0c906fa039a248c28709211c1e1418705842a1c0e136870187c210cc1fb43ef88560fba37cc37106de1be41a946ff84160de61eb837906ef0ddc00246fd825a0372376c0c90dd90ec61c583b08df71b741fa46d9800a1b6406b46f985d20b8415b46f78de209aa1fec40707f9106617b826b08321bd621083fa876b0bdc1da843308291bce13681690de30ff420383c88dcb0bdc372816886fb0ed41be83c502d11bbe36883c482cb05941e2837d076a0392376c18302d11bae20c82f68dd30f0c1d6c43107591b9e0b78166872310c41c846e588320f1e21083c68dc710ac1bf46e180aa013a1c0c38104890fc620383f08dbf090c1c0c38107dd0fb636a83ec8dbb10c41eb46db800a1b661d6843106ed1b5e17b8215082a1b5621983e08933126415684bc87030e0420bc41705ed1b4e14783288da310cc1da46cf8192039a366c0cb02c9) (ReplayFast.packedGroup 6 0xf1c0354525860a1492373c275083110f608f813b0e19107e07a86e68727060c364432382de1ba2042c085084104f6367816301a9035e15781b30157009405387b3070502a61438421083e061c39c83230152029c05580e501ae053c21e83930279168e1cd807089230a1c098847881ff00cc07f431b866a0c6a235c12d0e11110e19a832881ff110c24880ff0b4603b406d815103b61cec0fd412588d6040406d812501b107661a981d9067d111e223812d0de11dde01687768f7f0d6c0b5831c8f7b060407342e180220b841fe86e08193032437f47a7870e1e9a206c18108190df6258837d08dd079e0c081e68f7705f40f347b780221eda3dcc0270f590e3e237838f096108d600083db07fa08d410547b7818e124a3c5c13f02861e2a3dac3b701c901ae046806b02d11ece1bd808c8f6304641bec1af06f90216042826c8f0b00a43c24755805209443ad8754832b03d40ca4795850a124c17b83e507fa1e5411dc23b04d91ebe0dd811c8f5b032c3d64747847209b21b6c28506d90bbe12882ee8e0709d41d446f7855a086c38146e184ea1bda127c24f0dc10b6614280cb03020b643a283ff072e0e1c136808500e10b661c58746816b0b6405a47ad870e0b82386c0f50e1a1b4a3d5c2750e5d1ea6010800488370a1413a841b0f251e9e0c08745876e0f243a246ef8df21bbc3d0406d80e601b23b3c0c90ece0d22170c16f05c10f5e1eb81ee85c30ebc1e482e08f4b03d41d783b70dcf034c37386d28f4303d43d047a380aa00f21c7c13b071d1e860c080e48f3f06240774703850a1c0c3c9479d87620e94170479b828a12c221cc3a508711dee142877a8f330874108479784ea0fee156802907f51e5614282148f270a1410942dd85ba0b9414740638136018a0adc2e7058e056a203c03d080e010a378c0c1018a00f225ec09701150bee00882fa82631bc413440a1814204c401e410583d207cc08284bc8f23078c195478f828603ba3c6c1d303f51e2e0fd8189020e03b205bc1e1016d04e60aa805e824f04e409381fa8f130d84195478787620e94247431382de123a17dc3ad0dba0dc405e820905f60c4a3c2c2ad04851e0e1d783c9091f02f4078848f0d991e06063834900221dda3bfc0c706920ec407983e90dce1b8a3b4c0c90ed11df614183a88ef71ddc1ff836c8ef301dc00e4777805200123bac6f50ded11d60b7847487bf0f7c104477381e60fa407186e7823e1b9a3b1c7630d991dc61cc806e846b08d413546f982de1be23b7c13b09611db607a816f017908de3ac8348846708cc11b83fa895b086c256476b85560c1420c4769869206043b3c38b08021d9638d86ce8ec705f4196476182361c940df4735848e1b5a0dbc131036d07de0d982af03ed1cae0d982af09850fee1fd826a8dd3032c374440981961022380c0270e690b6e12b82da88db032c3ad403580221c02003c007006903a60a180e8818704fc061431f80661caa17ec31f05f90aee236828308350ae615d82dd05710bfe19a82fe864f0c9c19f475f850a09b23aec2d1051d0b6e14b82cd05b50a96152827c8eb700940024759819200123abc35d06b11d561f982448ea705ac3a8c26f00cd1d3e0a3814103f50b8606a82e102cd1d360d7811a8e97081c11782108e2b09ac38a834e8e93051c02a81fb00ee005a1a1c35d06b20d540f183428e8f0e943a2c6cf02d21c6e09d871a871f06bc1c74743842e03c4181470d8e1a034a389c0c501821c4a020c0c500811d060c086ce8e7f0cd418c41e783ce05a239ec19f01d91cee0d1819b01d91ce6157826c8e6f005c00e826106811cd612883e08e67007400b829d04c20bd2149c15302ae0c02148c29305be0a42398c2af04d51bee13486fb04111cbe14282688e5b026c047472b81fe11ac06d85a3024b03b40ed819b031d03f607e8124825715e4128867e824b046c08e812b024a050c0fd4705822e11aa223c12d088d126e0888483825e0362223c11902361c9422341ef8436081a028c275006100b60f7812f00a207bc01684830e0a0362223c12d081e111c24d80dc8e2f0aac135449b838a126a388c72503f51c1608d811903aa126e0a981fa890707bc227c0dd03460362223c12d081e068c06e405183de04ac028444381fe110a222c0a10085110e06c81cb01b511060d18064887f0aac21f41c7823a071c08c4263836a02740474161821603aa02ec26302c212c402e443f848a1c5c13643cf826606de0db811a808304d402041f583ea04720ebc1d7016d07e6098811a83eb04640acc159038e07ea0f7c0cb018e18b2074c3cf01d1030e092811880670314061803283d703040618062806703fc00b402f818a02fc017402d83ea031406081ef03f207ac063802d00661c4c2414033818a03040658711090d00b6016812f093500c6382820a805f0514026402d80560bcc175824d018a0304016844f088200bc222402d818a00c4019802d088500c606280c1088e00c421f47058df609aa217c2850e090ece07980e3085e0eca24dc0cb018e126a394c0c50186005a393c30704ba0c3218fc6d10daa084c18f80e4868b03240c083448e4b04640ea811a82b7010c01f815b00bd1c8e0338063034a01f223bc109031203b20c7c18f08ed0bd60c782f483f7063c0fd4721861a055c38fc12902311c6e0d7811c8e1f)) (q (ReplayFast.packedGroup 6 0x1ac236808107fe00bc1fd86e104de032c0128383078e0ddc1d686bd010a18ec38486ba810b1aec1ae81f50639020e1ae835280d700bc35b806a805f00bc03581af0052047408d813b00e204bc313407181961ef2017c02f00d606bc01480cb0236047c0ca865c80d70ab401480cb0f9a0dfc0358382805f000c3d3865a800f0514017879f0291000e0418007001e00440058085000601c414880070022003c0418285063e042c075803b03b601fc38c80b30892029c15d4071800e002c008800f010601c4042c4e10202103c06c847b0e0a03f2038c0070022003c0418003063e042c01d817d050a07dc07587190c9e0214053807107320fdc1b64085891614240db878a80eb01d416c40838006001c17c80750016004400786290936111c263407580160044142818104020edc1e486cf01ca05a4366814f0362066407d83bd07760e7c1e681730f56106c1fb821900e901ce0b5807300c9001e3e780038006002c008800701ce0c7c31d40818196035a01dc10b01d9000e070800700060be403f80cb096a00ec35f87c704de00a41568387075e02041ae8317063a0f3c1998105034e05ac0fd80bd01e203a2040c07f01961b0c0e381b30f9100ee001807f019609d43e340078006001c01d800f0022002c0408287030a07dc041872b010a06bc1a1408588f20f141e483990da210a41fe80a88103153c235863e8077000c003803b050e06140fb808101070614143830f0cc6108c1ae826f064102060c280cb010a0edc1e480db0d9d00ee00380030cc201fc088826f005210340f3816b03661ecc3614007800e09d4001819301060044007829100fe04941438185092209a423281af07ee0e6403880870102119c22f82c304fa0a8c230811b03fe00ec23141258c7e111c2a74083800e09d4001807f02220a1c248826907ee0e6432e80830841044606587c68107020c3e040e1850e1f3206dc71b08f1001e001819305221afc143818508a9000e00180db000e044400582ad01c1044600380db00060ab407083350052032c20887cd07f60f2413f826f065a10ac18d40e186ba1efc070826f02fa0fe4076810b01cd001e06d8007001e004400580df05f211dc25986e107fe0e94073831f0216127429480ed02fa062c0b481270e99039e23e812509bd001e06d80e7055a00a4065842507460fec1ba81af04ea11bc201854d0b0a092c12a800681cf036c00180cb079e039c3cb84f881cf042c07587290f15036e00180e70022002c06d81110302189c17084e482230ab41ae80e18f7e1cfc137816b092d036e073800b0022003c06d852f0c4e044427240db8302002c008800f0c7a1b841fb83ff0da20e94366816902d606bc08e811b0276038407880db026a14a2073c00301ce0cd406587cd07f609fc1378329065a0c6c1b3819b0319039e06587970052197c0c081e7035e0ba4065802901cd0b860bd847280070b841a6834f001613ec156830500050d3e1a682ad00521c3436086f104de0c6c398817b0c810d361568589001610e43958305069a09bc1a7472b8f26190221cc00f0e5609d437083ff074a10e40b486cd036605ac3b886fd0aa110e60c086630872189a395c00b001e18f631e854d022213e22c4c02901961e243cb872a869f06cc1a742e180520ab4008879b05c21b0419a80cb0b1209bc18d816b0f9a0e1c13f83c90ec516261a6826b0b120ffa360c0cb0d8206cc1d184f902161eec076479b802200a4170872b0f130ab401486f104de0c6c0b5840d0cc61cc60d98305069d1036065840c8e571b043e1865e83eb05ac24741498e3205140a481f487f30cd41ae87bf0e7e05ac1e5817d06560cb41b2829b051d0f2e00886cd07960f2408f83db0e6a0c221a6c33503660abc398872b07f20ffc0b58435074a1cfc0b4835b02fa1e241a644398366032c398872b07fe05ac1d286fd02d206043d4852e869f0c6c3df816b06b6059c21c834e89f7190418f84fa8ee3198c32086f90d811c761ae8308847b0a0c11e46fb86ba04d418442bb8ae61e6c295415984360aea084c02f028a100c38c8119037604240ac423d80221bea03ac0750ee108e61428239047a08fc217423981960f8411c8408846b0bdc11a84928847198432f8287030a12441ae8269035e0fdc1aa84290845000e00180010832080c36f4333896a18fc09286b886430c7418b816b06661b3438e83208fa704fc38f46b7835e100c2c14131850604c437641498316052407744b38d6e197c31e84b302491e4e0bd847309f508061f283fd0f26080439747d183fa0834120477b805a1dea3e7c2850f9b00a415684088e7300b439c458980fe00b43ad81c70b111ea600787a88f7f0cd418b4437878e10dc0b387bf069d1f262e580ab0b0d071e0a281c70f911f2e01683fa888b11bc258813503aa11140df47c988060a340e981be822304442074739855a00a420c87390dbd1f1e1fd860a883f1b441d6841e810b02141c347c5860a1872348c3050d211ec609981b502351d963d8811a82cb05ac0788164872f1d943764085850e0e5c1fe80848f4f032c01487a68f8706cc0f34343868604723e0c287030a032c1c1840907360f1c038808708f107661ae81d90ead1ece1ae831c8e1304bc38447398406124a386c2750de3032c1fd41e78196079a1d1c0cb084a0e0c204806b8746) (q (ReplayFast.packedGroup 6 0x71e18282ab038d0c56168835284bf09442b8420784de1f2a01bc16b006d04e612f8138835312f4033405f8012017a0c5c0110016134a07cc18b06ea06a407c865481ef16ac26a80f70b7d01060208206835303cc1ba4069834606a403441df85060d8a02cc1df0d19013606081eb00b20132186c35b06290c1e3bb8178847b0ff43a341ed84ea08f20a1c21b0207094401382ee81df009c0a440bb81da03bc0a18102817309440f64089817202ec04442ed84a203ee10e82ee80fb0994120405f81f60fa200ac0150352017c176807c853b0a7414742fd863a0c24137873485eb040c07542f183061d1216dc183072d0066150801885af06a439e42d38012135212dc18104b505060a082c980aa0282162c2ad07410af615581f2843f087c07b837305f90ac608e81b703d507a60bb845c831f07a415840e181c200820a0c141031d054e0148152826f002c09b4279860a0bd2080c02902010826008820884bb0cb416b832a84b7061432c422b82aa1c940a541f3866609b20efc5d30c361a9c00186c683b311040fd40a3852e028a0e9c683050a1a1a0e0c183030e07020e5c5d1030616ca032c2a300c9069e0a484a4818b0acc062415f83c607541aa412986b20b4c1aa40d7857a09e2010c7b300420d7418b81a7039604a406081bb06aa035c08e40fd84b608aa06bc1e30289020e17882da80430d7418b83070f66069c041802106b20d5416981df064d00860e281d30042057c07e408386ba0c5c06b8291053e1d74192808281af1c741ae830704ba0c5c06b830d0f7e0cec0ec82c50189035e38e835d060e097418b87b3034e035c16f81f306620b2206bc35d060e0c5c3d981a70616035c16983550642046206bc0830eae0da406b430d8e3a0d74183825d0e4107ce16f81f283170dd427980f509c506260c581890181082e01181fe812f026c01e403787221b7401b820b012e1d42027c2df009d07ce1b282c903e60c321bac4dd0c6603dc31241c78046071a1b8c09b00c1040605d80b90201079e18281e686db0c1412881e6862309d416c421585060f8c10a84bf062211c21abc00b09c107760e981dd011d0ac619081e1011d084610d82108407080c0fa40e7838a039a017c39b078e00ba0a9c3050562071a06ec12f0906046c08c80dd089e054c19042618e1610f40f841d7803a005c1308228812702440eb8092827f046c08c81b9036a04fa05ec0f5017904fe09f80c082bf057c0ce80c0822b06a408a4353853a03121a8c2d305690d2e0078023022106fe0df81d509610a9e0d682a700f90c860e281d501810bd615581c685e70d440b942eb830616820e0c5b1050616ca086c1c10219084619082108597053c36a82370462084206ac01101aa10ec10442798596099414a827906d5040e08181070181079e15581e6840b086c102424d804e09441a540d7838a0302010c02101ad036e01080da81cf0084073420f80421e2a0fdc0210e6507ae010874e831f00843a441458042063a062c02105e9030601081fa810b082c020c6dd02e100ce00283e7041d008617582f300421c4c1264021894e0084008800f00160104240847b090e04bc24a8033090a060404240bf850a0512010c0c5018200840f580bf06a507ae125802303d500fe08f871c804300fc010824b03d7044413781ea807f0314060803f09110d4e01f847e869f0a1c17b434d801e07fa1a5c305087d0d261d88178868705243d2434187721b3a199c6f502e50c8636a814e817b004405e42f785ee09b218fc00901e60be607d80bc85ef00141ff424582920f220ccc24507de0662177c21105c700141f340bf85c602fc06082eb0122023c0de82b481f705241d7402d805a03ea174c02d0e1d0b9e016877c85c300b43814235805a08d211bc02d046d0b66016876a85ab00b437342bb805a1d5215bc02d0f290a3601683d684ab00b436c4243805a0bba119c02d096d0866016875a840300b411941ff805a124a0fbc02d0e0107d6016841883cf00b41c041cd805a0ea20e3c02d0dbd06c60168356834300b41bb4199805a0dfa0cac02d070505e6016834882e700b43754171805a104a0b2c02d082d055e01682f6829f00b420a4149805a0e1a002c02d0009051601683e0815700b40554137843a0492093c02d07a504960168378822300b437f410f86e20c52086c19702c605c2082c1050d660ac43014105855a0aac30640a3841a088201cc1cd0072041417380a2820b00e41a04101855a022207ec0eb031903ee38787b481cf066c3c640e186ba1d5c1aa82d305860ada06dc2c305a60bd206cc2ad05621a8a05ac0b50bce0aac2ee40b58562191a027c2e50569013602680b5009d035e0ed815703f5031e00880c70959032e011824b048502ce1558305069502a60cd81a10631029e04782d5012501d600884688037015400d407386fa14aa037c2a9012900be03780730d99000e01786f7014e002c00780750152000c07f8447099901d601786f7014e002c00780a9005e000c03a849f0a62139c20786fd026e043c08681790e2102a601786f70006029c0088648814f1f3c017408581ba059406c402f810a00bc005800f014e03fc22384ca814f00bc008863a810f0a3438c8403000e074c2054085805e003c04284470a9502160178011001e189c1c7852880d706043b2402f8196) (ReplayFast.packedGroup 6 0x1b3c038804700920a5c0bf8053059e02ba04cc69b0132052a071c01f017f092c01b40bd86ba1cfa02fc70b023e017a055c02b00ea02f405540ad837a07c419780ad0e5902f60068011098214d2056c2b3016d02ae2bc867f0d0a009c12880bf0b69028e1ae81bd03e204a41aa833f01330d740af407f87160e9416d402b80fe00ac045c0110afd01fe03f802b00221a7a03fc02b00fe004412882ad085e170203fc02b005b004434c402b805a162c045802b005a02640148103042e1a1403f80e7011b1eb4363408b805a00a40ca83c700fe1b2434281830dda10740d780e10d8d00b601680290f9609bc01085790f5a1642016c02b004a08cc10c83af07e6022c1288103055a00b4120820104de07f401086730d4a1db4353408b8056009410c83f307ce07dc12881df02060ab40168281042e0904100825903fa0afc354807f01ce022c3d68672805b0ab415d402b80561604015808d0059026608486c4811b00a433d846d0f5a0f7435786fb0042091c13786d70d2900ae015802d055a15f42ba846f035e0dcc2c286fb0042091c1378030811706541bd8101055a19d425484090f960a5413d402b805a00940ca837b02920f2401582ad08de06bc055808b011a02b433f840902ce1bb43e5829502da0b041458405074e0262016c02d0d3e00b42a0802d0afe00b417483c90cda1f2c13780210d361be42dd408984de09d40108510806f00dc0d0408380420162016c0290292065400283af06f60fcc0f78089005a151c2c084ab04960444092824104de0a6412b825300421abc13b836b0712020c0b7867a81070c7c05e8220805b00a40ca86f5005a1b842a68045840e0082016c029032a0dec044800507e61bd40a483b7075e092c1a58125048209c41398257062e0b3405182f90932038c0e18121005a039424681d1032e020a016c089005a07440cb804503ca02340b184a281470b3412b80f501e6028c1f584af06dd07be014814907920ab42a3824b022219ec17f86af0df21712057c0af04460e241d540d18dd203441da41ed8a2a0604142838c8353060c3b34175879e03040f5871e82b309bc13281a8829b00842804037806e095208cc22b0231013602681eb0f5d050e0a482f0821300941a140c7801207fa03ac5fb018e17840088075010e0424013856c82131f140ff40c780ea031c2f086070246001c008856d0286184a063c60f0c0e05342fd801100ea031c0848623060a0aac043857104be009c0cc4109857a1872063c075002205642f980c704721672063c011018e185c0ff8027021215c2063c0c7040a09bc10a415980220a0c0ba81f704d2021c2b5821b02b207b40f74269821215a411c855483df09bc010856e82eb0a0c17382e1056e09bc010859a829b181c30780750bb617940a682bd0bcd0536195828302b209a42ef83f702121b540ef856682470f3c3e98477018206243c7410f82e605e41e383b1091d043601387b6816b03bc0ab40b385261c7a03ac5e90676183c05980b500ea176c2fc85eb0bfa1bbc2cb4075864e00441a98075060a05c40bc831b0dba1d64108823103dd01d607a85f50c42183413a816f06b201d205ac33b016602d42ed86010bf217ac182814f0da21e842cb40b5821e183c19d80b3016a0c8418282ab02e205cc1d686f5066603d405e8499094209fc0e180f5060a055c1f880cb029e1b4418786d3076a05340be812306620efc1b08175021a0bca199c3050556055c1f880cb02e6004409885ef0a4609bc199846e864317d430c80f50b3e00440c0834506420ed205ac5e7016a176418281f502e6055c13783f1086e032c0d7846f0a410c9e2f380b5064e178a059c33b0c1e043c1a685db0c020c142f580b30bfa05bc1b386e8816702cc300434d8676183c08785e106ea0db4155830500220d321bac61d01670c140ab816507fa10d416c84a104de09fc3df844306b60d84059437382de09d4261434d86e60b541a6437385aa18221b6c011046a18821b4c02706d90d9e0c0859686770cec2fd4365822605021b1c14f083e05c21acc21b00220d6411783de86b3031c18d4353846a185219dc60f06760044098826f04ea008430d434d856e166a1a4c113002d0cee2ed85d90676003c290837d0302165219dc131065709bc13a80210bc50c6e1a4831a821f17ec087860f0656179419d860a864b086c192433b8c460c1400882b70b390cce0d784368657043c307861d060a05cc37a82bd09420a1c2cc42bd860a0a0c15e4327860a0b52192c2cb05190c861be80230a4908fe011834c847b09d40088130846b09d4098410f821e17942ff80110c2204c41378275042b008430f4131846a0804088823f0061043e2f4860f0bc2043c2fb82830bd6060c09885fd08ea05bc10a83c9047a1ba2087c0110642043c14185f103060c9411c859b04ea0f52192c2e10c35043e30485ed04ea043a190c02101c206bc19081310be10c8613785ed0922166201fc247007d04c601080e104de06bc098431b8c0a18242f6816f01790c2e07a83b4821f060c0b7847507960f0c1ad810e85ff09bc010422d82d608b4397426b83460fda116c26f0635084e10e820883471b5436882130e860392073c35d066a0bfc070873f06060c2c07381c503460cac1b380c0840b055c1ed81730dea09d41358205045a084218bc74702ad)))) (q (q (ReplayFast.packedGroup 6 0x4e01381b1072a03bc1d782510e1607c408f813b01a6011c0568103002613f2056c02704a206c41ca81f10276011c0818053002613d2053c0a70b16029c2b0804d0005029e00187b9004e029a041c02704a20aac1828198806700cc04180ac8133026434240ad80ea02b40198578816f1dec2ab40ad8066000c10c83e704a213b43cc86728133077c3474033801201d40148003006602b410c83f3013100ce0198003015b13442bf821d026e031c11782ee8067000c0198251008b141407d86aa8067000c3d680a704320f741f3804509fa12e425d869f04a2087409b821300661d2c12480d70331029e35382ed0a0502661288458800702c433f80030b0502061af82fc8007000c04c86ad005a171c01380ef010200141d783c900ea0ffc247809b0ea61c5a04cc6ad0006009c2a580e50d31000e00186bc8057109c18683ca800719fc31d802b0d5a1a6404c800300ea02b42a540998022145c2ad80ad004e16643d680d10f9500c61e781088057008c00680310b8e026434a869d050e061405e87cd035e00ac03a403180621a6404cc023001a092c053809900e9029e00186ac8063156c2dd824b006201d40f8870b037a047c09384d7013b083c131809d014e02da018c24b001a171415680510062034617f85c8818b0044006853480df004403740b1801e18ea04fc00d0a9501fe00882b680e7003c31c406b81620ad2034c2d70e76041c00e845d0546075a024c055002d00ae14380c500920d3a007c6350c5a01fc314802b001e14ac09a806b0b4d00ae03486430c6a00ac09840698c8618d4327806900020342034c0730c9a190c316864f055601fc314863500d20b5432583250c920cd42d38285030209ac250407f80e6193431a807f0246027c00781210a55048e039864d00fe001c2b98251004e18d4177821b0246192203fc0730c9a190c32780070ae6093414285a680e718b431a81290c52060c03f800f00e501fe092864305061f342f081f100fe050c09d83ff04761b6a094c12904a2021c2b94129824a190c1418635005612fa092c643057a193a090c1b7041e04740dd82f482131f4c060410183460f141fb822d0d9900ae1378275005503d610f814e81e71dbc37140e780461eda063c029018d034615580d081cb092c13c40e3860a1b2a070c3930cc90346182820304f101460078050819300440078526818b168c0ca40bf8f3a05e205ec24508f10026008800909e902be2e180110b51027e1ab8634811f1894006852c811b0b4c1f640898c6e002427b40838106004400584da810718ac00484e880e3060c068406f801a150a034c3050c9d00fe1828592802b057400a401f819a007a01bc3050cd500ae010864a803f00ac008801f0d3d00ae01f801f00e21b1200fc06f003e0034008854100220e3c2e0401f80de00fc00f802b00e201342df402b80e2007c01f8696803f01c4037801f007e020c015804d026201d4137827503e21c2c09d811f07660534385811f03e206f401b851b01360ac40348140810700fc35a406f80de0044339406f80de01c61a18261005201d2037c03f0ce201c429c867d005601ba038c02304960324137827500421a2a02cc28303e500ae00882ad005200ac04482f6807f007c01f80710e16047c0f8813b00b20ecc27e405980b2007c01f80710e16047c0f8813b0766140c11e84f480b3007c02c803e80e307c40a381bd02ea044c03b8071002e089c112804b011e025404f80c480e3044c3bc405983e2051c1ae8175014605dc39f404d84720ada01fc01f00b200fc004800d002214f402684f0807f016434f80750052007c02c803f011a1a1201fc083004205ac1378255007e044202cc0590012004427a805900e2007a055c00d00221452038c00d002201342a0405980e2016403a408980521d641ee83f307ce0ab411b87d10e950166014814907920edc1d787cb04de008402c86a701120d1a02cc7cb04ea0162044c1af0236047408f813b0279020e1ae80e1063206ec19e817480e3007c0388011001a002429a804d09d101c603a8673055a00a4038802b04de09d4041404d836e01540268077069101c6044807080a3092c028407180e21a02044c2ad004209bc018824704961bec29b407184ea1f2a015c0310eb208040cc83ff07ba099c1068208803f00ac03a80ad00e2007c006850e80e301c400f800d002200ac057807480e300ac03a80ad015601c400f800d002200ac0448074815f130429e408983e2094409d81ec80e3007c0068011005601d4260853a806f008c05f401f803e15fc055802b00ea00dc26081f10276143401180710ab900de0158075026209bc01b809b0dca018c0d281f10e16063c0a24037815600ac03a80af026207c43858089027608dc3ac807107ce0f743a581fd023e00dc283408980460222057c4c10a16008c12580998e16047c01b407d84de04c200fc01f005601be260807480bf1b94219832e80930294037401f815600ac03a801f04c2012429f855300a61522024c1f10276012407783b70e821452024c0270e16047c0f8813b009201c428c805384a2009c0988005020607dc1f981fd00f9012601380ef0f5a09541db83c902d60b6c2a680bd0a9d007e00f80ab005601d40f8870b04c2017c08f8151003e1eb409d82e9076e06c41ca80df01c6026412881f70206) (ReplayFast.packedGroup 6 0xdc0e6401d806e05ca00dc03702c9006601b8322802f00dc05f4015806e05e2002c447000a0164001400f801e189a002c037000a006c0148015065a097416e828f00f607ec07880f2802b00140cd819f033a0074032801b000a0064014819f033a007410b801700b605f401382290602005413f83410276017200ac005033e067400b805b00360064014819b009a02c4194845d06e2018406d8075007200540524027800a006c02680270336067c0ce801d00ca0064013819f033a005c02d801d033600a405880430652005c02d845d06e2018406d8030808702c416e831506e20184018c10500720292013c027005306ac0d68339066e075a013c32d04ba0b7414782a10536076200cc02701160cb412e828f053a0062013c1ab035a012200dc0590522064c00d8043003601640c9802703961dbc0514027806e0a4401385b10b4a060c00f84010dd217340b981af036605ac37a805f00e9009e141804508aa007c175401b806e006c2d480af003e019c183805500e201d200dc03700b2064c14880050036009c341863f03020c2c00f84550d72025408980770091009e01b828508aa0604317807f0ced006e01b86b10d0e1a8432281810f6e006c013858c800b00a4018800480e304d404b4045850611540c182bd0b71010e01b818708aa0a2414381a90cf50016002804d00b2064c14880b1008a1154038804301060a24143867a8107155c04185b280e300dc04a80710152173c14181ff004e156a054c03700e20a2414380b50b01025601b8067012a163408686a0812b00dc142869d021a161a033c5cb0ac6175c1b485d0808b01140338183030203842e58563049a175a033c067030e10c40e580838b6202e42dc40678d0e1a0c34983690af501160e08043030203842e585630bae02bc0414029800a013402c8193052201d415c80b10052019c22b845b0382010c0c080e100fa170a021c1d30b6d00f615a835105a20cc2002c005096100560148066800b016401e804d002a00140218119012d010e0a881170182076c0f081e3008900f616481ea802b04d403a802902361d840e481c5008600f412380b10572005403a4067806e1edc06c401580c2019c00a826f014a03640088110808b01141988095053e1d72053c0370f010296229844d019e1142051c0370709028601b83068117067c0ce804880fb00dc39c405981fe0022020c0370081011e01b8156800f026400380230a0d001e01b8047009a037c0008173078e053c1cc80070aca156c155823500b201f42c885630116157a023c001008e0282003c1810d9a05a40b58006808f00dc06e80b1026209bc02386e4814300dc06e80b1029e1b440b883ad00461dcc262409d806e1dfa04cc0370ed1023e01b82b6811b00dc0ff403b81ba18b201bc0dd0012023401b803b0d21000e0018628811b0374058801f0005014e06e80b0807700ec026c0dd003e02c201dc3050d7a038c18286ab01ba0c14327801104721752003c1af0075000e029804d000e000a026c04d0ca5022e19a80b308de04d4258872502961e8c0e483650181020623781350232028404b81be809b197432b80110cca01342d6407d842208c4146406d826a0f02018c1350061014e06680090ca6033400480530cba16b4332823900d3004432b4053819a002433480cd0012199406680090cba195c17382bd0e7209d433580750146199a023c16b017d006e0a783b50daa1b4407886cf003604ec10b824e808b076c3c8403f8ce219dc07a84e880771cb41b880a500d900ce12581c68063015404b402b82f20e2c06f86e30e8203da012c00f0c8100860c5808c802703240474003819a000a004c087000500160da81f88007000c007800901160012004c00500060024008869f04a200040f380110d550026004800500260484002801300221a7c001800500220944258846f098204ec0d78075058a0ab438385c2802700340088540800b00142bc8013000a0024010858b007e00940158161041e06d404e402b82f20ec4034813f023e034c07880eb022e0272012c03f004a042c01d817d01d205cc08784010dea05ac0d7811b00be1cdc16b8190804b00fc0bc83b100d204fc08f80d301e203b40748190804300142c580330006002400280130e16047c01280a30b2205bc13a83d101aa05f410d803b0b1d004e0028003002615a405b857680270014010801300e9008601980050012000c03a858b0056008401d816103b60d740548030804300ac010826f0b1e086c104877507b100ae022803b02fa16440b782750f0e00aa022c5910b1e09d40b782fb07ea1b82019c0050afd00963d88032800b0014001802500121ec43e98047004e0b8c04c4025800a000c0048075004a04ac339804502c204ec12185b4808b0bbc10d868880671f4c0234005806600240018027029200141d783c90f060f74189816b00fa011400283e704a2014c364842d0b9d01f602986c6808b1f4c0238133010100ce00180090066009c0a480450f0605ac3e9804702660d7c184873f0e4d011e0c480ba808b00141f3869f03be1aa2019c02702920ebc1e483130d4d004e01f83068013002401980130af100ce00980a7000600cc268858b007e055c1ed83e5009a07fc2ac821d0f3208c437940338afe162c03e80208027000c0198013004e09440ff83050089)) (q (ReplayFast.packedGroup 5 0xc4136400b8036003a004c003000e002433780990b79002600580090036000c02980070302006435340098036000c008801300120cd40058181050a0402005c0070b810026009800b00a6001c00d8017004216fc05580088037014c0038003003e19e400982ab008e0ff43af85ae8023037405880070022006c2f58003004203140038535003e19e4337802305560d3c2d7401b80060174008c0070bfe0084037800700be150a007c0070d3d002e2fd80078016000c0038011001e13ac01984c9004201f426c40118d0a004c01d8011006e00140478512800f002c06e80b10006001c00f801b008e0fc4010801d004a037401c8074804b183c0a984fe803b001c0108003003e091c222401b800a001a00bc00300360072003c007000602642e740078006011c00880dd01de004c03e805b011e0184098823500ea09bc26780070006007c28f851d0556005a005c013043a002c00180550081006e1428025030209bc01740138036004c01086068027004c05380528037004c01b85370036000c04c85c48037009c001802b00360fbc0238011055603bc16c8059008609bc285854d002e02742654017803a07a400b804502d606bc18e811d0236073c0f54027800600ac00f80268057000c06e802b009a1902015c0dd006614a2013c0370aa1004e06e8631002617dc010809f00be14ea009c0dd0c6200b4050400f81ba136c00f84ee80130194001c0dd0012003c3848002801f199401a800f0cce004c22385e9055a14cc02886568027009c01180dd00260232013c0350cce009c015870b062219aa01ac0690b5a023c32e403182d60562015c135025e149a013c0210a59004e0108012804b0a140134021898200840318025058e01b2012c02100c600ac01281b9036a0dc404d8135012e015c06084b102ee012c13e804f012100ae010837101360014031815b00e209f40bd800901010086002813500410096197872d058601aa010c2a7088e01ec033809b012e0f04385824700fe12c423787b10276075409c8155035e03040258115034a01e404886e500ee03f401e82a904de0c0c18c835b0042009401880f90056112a012c073006a0092015c25b0ca200fc3364021804216b4024802b0b5d01fe17282c70e4501ee04d8009010e030c0968005080d01de37282a506e101c617282df056a024a033c09b03ba06340cf819b06e100de01b823e80cb00dc1b14061806e039a01fc037007d017e01b820a80bb00dc0d4402b806e00aa02dc037034d016601b80ca80ab00dc1654049806e0212022c037086d010e01b82d4807300dc3c24035806e1c52018c037006900a601b81f4804f) (q (ReplayFast.packedGroup 1 0x7c007800b0012001c06e800500220222002c00d0006007c0038013000a1512009c001001e002c0048011855e06cc00a804700520e741d283fd02ce) (ReplayFast.packedGroup 0 0xdd0162002405080010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12664 : (runProg 5 (evenMask 217) (s12664,get4 s12664 0) p12664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h55 h57 h69 h74 h75 h85 h89 h97 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u33 := (R u97 Z1659 97)
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u97 Z2509 97) 113)
  have u115 := (R u113 (R u97 Z2513 97) 113)
  have u121 := (R u113 (R u97 Z2518 97) 113)
  have u81 := (R u113 (R u97 Z2520 97) 113)
  have u54 := (R u118 Z2734 118)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have good : Claims4 f s12664 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1727,Z3708,(R Z7452 u98 98)⟩,⟨Z621,Z2200,Z6046,(R (R Z7702 u89 89) u99 99)⟩,⟨Z1019,(R (R Z2676 u114 114) u115 115),Z6871,Z1019⟩,⟨Z1374,Z3322,(R (R Z7138 u99 99) u105 105),Z1374⟩⟩,⟨⟨(R u1 Z199 1),Z1843,Z3823,Z7487⟩,⟨(R u74 Z714 74),(R u112 Z2275 112),(R (R Z6436 u55 55) u119 119),(R (R Z7752 u98 98) u105 105)⟩,⟨Z1107,(R (R Z3023 u51 51) u57 57),Z6932,Z1107⟩,⟨(R u96 Z1446 96),Z3443,(R (R Z7309 u75 75) u89 89),(R u96 Z1446 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u37 (R Z1893 u33 33) 37),Z3989,(R Z7538 u99 99)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u48 Z2361 48),(R (R Z6696 u55 55) u119 119),(R Z7795 u99 99)⟩,⟨(R u85 Z1177 85),Z3105,(R (R (R Z6997 u55 55) u98 98) u119 119),(R u85 Z1177 85)⟩,⟨(R u32 Z1520 32),Z3540,(R (R (R (R Z7358 u55 55) u75 75) u98 98) u119 119),(R u32 Z1520 32)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u112 Z2074 112),Z5666,(R Z7603 u99 99)⟩,⟨(R Z958 u51 51),(R u112 Z2475 112),(R (R Z6802 u55 55) u119 119),(R Z958 u51 51)⟩,⟨(R u96 Z1247 96),Z3211,(R (R (R Z7064 u55 55) u75 75) u119 119),(R u96 Z1247 96)⟩,⟨(R u96 Z1606 96),Z3644,(R (R Z7407 u55 55) u119 119),(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1736 u33 33) u50 50),Z3759,(R Z7458 u99 99)⟩,⟨(R Z640 u9 9),Z2209,(R (R Z6086 u55 55) u119 119),(R (R (R Z7719 u55 55) u89 89) u119 119)⟩,⟨Z1024,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6887,Z1024⟩,⟨Z1395,Z3327,(R Z7144 u99 99),Z1395⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z1865 u98 98) u99 99),Z3852,(R (R Z7497 u55 55) u119 119)⟩,⟨Z736,Z2295,(R Z6559 u98 98),(R (R (R Z7764 u55 55) u98 98) u119 119)⟩,⟨(R u118 (R u85 Z1125 85) 118),(R (R Z3046 u115 115) u121 121),(R Z6950 u99 99),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u96 Z1456 96),Z3458,(R Z7318 u75 75),(R u96 Z1456 96)⟩⟩,⟨⟨(R Z326 u3 3),(R u37 Z1925 37),(R u97 Z4232 97),(R (R Z7553 u55 55) u119 119)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u112 Z2389 112),(R Z6720 u89 89),(R (R (R Z7828 u55 55) u105 105) u119 119)⟩,⟨Z1191,Z3121,(R Z7003 u99 99),Z1191⟩,⟨(R u96 Z1548 96),Z3560,(R (R Z7367 u75 75) u99 99),(R u96 Z1548 96)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R (R Z2107 u9 9) u33 33) u57 57),Z5696,(R (R Z7628 u55 55) u119 119)⟩,⟨(R (R Z983 u67 67) u81 81),(R u112 Z2479 112),(R (R Z6829 u89 89) u98 98),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1280 u9 9) u57 57),Z3253,(R Z7071 u89 89),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u96 Z1645 96),Z3654,(R (R Z7419 u55 55) u119 119),(R u96 Z1645 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3764,(R Z7472 u105 105)⟩,⟨(R (R Z666 u69 69) u73 73),(R (R (R Z2239 u75 75) u99 99) u105 105),(R (R Z6260 u75 75) u99 99),(R (R (R Z7729 u55 55) u89 89) u119 119)⟩,⟨Z1031,Z2962,Z6898,Z1031⟩,⟨(R (R Z1409 u75 75) u89 89),Z3372,(R (R Z7167 u55 55) u119 119),(R (R Z1409 u75 75) u89 89)⟩⟩,⟨⟨Z263,(R u37 Z1875 37),Z3866,(R (R Z7522 u98 98) u99 99)⟩,⟨Z765,(R u37 Z2315 37),(R (R (R Z6588 u55 55) u99 99) u119 119),(R (R Z7780 u99 99) u105 105)⟩,⟨(R u85 Z1129 85),(R (R Z3051 u115 115) u121 121),Z6965,(R u85 Z1129 85)⟩,⟨Z1472,Z3496,(R (R (R Z7344 u75 75) u89 89) u99 99),Z1472⟩⟩,⟨⟨Z354,(R u37 Z1990 37),(R u97 Z4352 97),(R (R Z7578 u89 89) u98 98)⟩,⟨Z897,(R u112 Z2428 112),(R (R Z6744 u55 55) u119 119),Z897⟩,⟨(R u96 Z1229 96),(R Z3131 u57 57),(R Z7008 u99 99),(R u96 Z1229 96)⟩,⟨(R u32 Z1577 32),Z3613,(R (R Z7381 u75 75) u105 105),(R u32 Z1577 32)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z2138,Z5823,(R (R Z7691 u89 89) u98 98)⟩,⟨Z989,(R u112 Z2484 112),(R (R Z6841 u98 98) u105 105),Z989⟩,⟨(R Z1330 u10 10),(R u112 (R u96 Z3306 96) 112),Z7080,(R Z1330 u10 10)⟩,⟨(R u96 Z1651 96),Z3668,(R (R (R Z7440 u55 55) u89 89) u119 119),(R u96 Z1651 96)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1820,Z3771,Z7478⟩,⟨(R Z697 u10 10),(R u48 Z2253 48),(R (R Z6336 u55 55) u119 119),(R (R (R (R Z7737 u55 55) u98 98) u99 99) u119 119)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z2994 u114 114) u121 121),(R (R Z6925 u75 75) u105 105),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 Z1424 32),Z3424,(R (R Z7298 u75 75) u99 99),(R u32 Z1424 32)⟩⟩,⟨⟨Z287,(R u37 Z1885 37),Z3872,(R (R Z7532 u99 99) u105 105)⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z2346 u101 101) u105 105),(R (R (R Z6637 u55 55) u105 105) u119 119),(R Z7785 u99 99)⟩,⟨(R u118 Z1141 118),Z3088,(R Z6986 u89 89),(R u118 Z1141 118)⟩,⟨(R u85 Z1506 85),Z3506,(R (R Z7352 u75 75) u89 89),(R u85 Z1506 85)⟩⟩,⟨⟨Z385,(R u48 Z2041 48),(R u97 Z4512 97),(R Z7595 u98 98)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u112 Z2436 112),(R Z6782 u89 89),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1238 96),(R (R Z3156 u117 117) u121 121),(R (R Z7058 u75 75) u98 98),(R u96 Z1238 96)⟩,⟨(R u96 Z1602 96),Z3637,(R Z7400 u89 89),(R u96 Z1602 96)⟩⟩,⟨⟨(R u74 Z607 74),(R Z2159 u10 10),Z5856,(R (R Z7696 u89 89) u98 98)⟩,⟨Z1005,Z2628,(R Z6853 u99 99),Z1005⟩,⟨(R u74 Z1350 74),Z3318,(R (R (R Z7124 u55 55) u89 89) u119 119),(R u74 Z1350 74)⟩,⟨(R u96 Z1655 96),Z3701,(R Z7447 u98 98),(R u96 Z1655 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1730,Z3710,(R (R Z7454 u99 99) u105 105)⟩,⟨Z632,Z2203,Z6048,(R (R Z7703 u89 89) u99 99)⟩,⟨Z1021,(R (R Z2678 u114 114) u115 115),(R (R Z6878 u55 55) u119 119),Z1021⟩,⟨Z1375,Z3323,(R (R (R Z7141 u55 55) u99 99) u119 119),Z1375⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z1844,Z3830,Z7488⟩,⟨Z721,(R u112 Z2279 112),(R (R Z6499 u89 89) u99 99),(R (R Z7753 u98 98) u105 105)⟩,⟨(R (R Z1119 u21 21) u54 54),(R (R Z3025 u51 51) u57 57),Z6940,(R (R Z1119 u21 21) u54 54)⟩,⟨(R u96 Z1450 96),Z3445,(R (R Z7310 u75 75) u98 98),(R u96 Z1450 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u37 (R Z1896 u33 33) 37),Z4013,(R (R (R Z7548 u55 55) u105 105) u119 119)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2375 112),(R (R Z6700 u55 55) u119 119),(R Z7796 u99 99)⟩,⟨(R u85 Z1185 85),Z3108,(R Z6999 u98 98),(R u85 Z1185 85)⟩,⟨(R u32 Z1530 32),Z3553,(R (R Z7360 u75 75) u98 98),(R u32 Z1530 32)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u112 Z2076 112),Z5674,(R Z7604 u99 99)⟩,⟨(R (R Z959 u3 3) u51 51),(R u112 Z2476 112),(R Z6808 u98 98),(R (R Z959 u3 3) u51 51)⟩,⟨Z1255,(R Z3235 u55 55),(R Z7066 u75 75),Z1255⟩,⟨(R u96 Z1607 96),Z3647,Z7408,(R u96 Z1607 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1737 u33 33) u50 50),Z3760,(R Z7459 u99 99)⟩,⟨(R Z643 u9 9),Z2214,Z6114,(R Z7720 u89 89)⟩,⟨Z1025,(R u118 Z2879 118),(R Z6892 u99 99),Z1025⟩,⟨Z1404,Z3328,(R (R (R Z7154 u55 55) u105 105) u119 119),Z1404⟩⟩,⟨⟨Z247,(R (R Z1866 u98 98) u99 99),Z3854,(R (R Z7512 u89 89) u98 98)⟩,⟨Z737,(R u37 Z2312 37),(R (R Z6575 u99 99) u105 105),(R (R (R Z7765 u55 55) u98 98) u119 119)⟩,⟨(R u85 Z1126 85),(R (R Z3047 u115 115) u121 121),(R (R Z6955 u55 55) u119 119),(R u85 Z1126 85)⟩,⟨(R u96 Z1457 96),Z3463,(R (R Z7322 u75 75) u98 98),(R u96 Z1457 96)⟩⟩,⟨⟨Z334,(R u37 Z1931 37),(R u97 Z4268 97),(R (R Z7561 u55 55) u119 119)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u48 Z2402 48),(R Z6722 u99 99),(R (R (R Z7829 u55 55) u105 105) u119 119)⟩,⟨(R Z1199 u119 119),(R Z3126 u57 57),(R (R (R Z7005 u55 55) u99 99) u119 119),(R Z1199 u119 119)⟩,⟨(R u96 Z1556 96),Z3561,(R (R Z7368 u75 75) u99 99),(R u96 Z1556 96)⟩⟩,⟨⟨Z531,(R (R (R Z2108 u9 9) u33 33) u57 57),Z5738,(R (R Z7629 u55 55) u119 119)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2480 112),(R (R Z6832 u89 89) u105 105),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1307,(R Z3262 u119 119),Z7076,Z1307⟩,⟨(R u96 Z1646 96),Z3656,(R (R Z7434 u89 89) u98 98),(R u96 Z1646 96)⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3765,(R (R Z7475 u55 55) u119 119)⟩,⟨(R (R Z669 u69 69) u73 73),(R (R (R Z2241 u75 75) u99 99) u105 105),(R (R Z6268 u75 75) u105 105),(R Z7732 u89 89)⟩,⟨Z1035,(R (R Z2970 u50 50) u57 57),(R (R Z6921 u75 75) u89 89),Z1035⟩,⟨(R (R Z1410 u75 75) u89 89),Z3375,(R (R Z7169 u55 55) u119 119),(R (R Z1410 u75 75) u89 89)⟩⟩,⟨⟨Z267,(R u37 Z1879 37),Z3868,(R Z7525 u98 98)⟩,⟨(R Z771 u75 75),Z2337,(R Z6590 u99 99),(R (R Z7781 u99 99) u105 105)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z3052,(R (R Z6967 u55 55) u119 119),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1485,Z3498,(R (R (R Z7346 u75 75) u89 89) u105 105),Z1485⟩⟩,⟨⟨Z357,(R u37 Z1992 37),(R u97 Z4452 97),(R (R (R Z7584 u55 55) u89 89) u119 119)⟩,⟨(R Z906 u50 50),(R u112 Z2430 112),(R Z6765 u75 75),(R Z906 u50 50)⟩,⟨(R u96 Z1232 96),(R (R Z3152 u117 117) u121 121),(R Z7016 u105 105),(R u96 Z1232 96)⟩,⟨(R u96 Z1599 96),Z3619,(R (R (R Z7392 u55 55) u75 75) u119 119),(R u96 Z1599 96)⟩⟩,⟨⟨Z565,Z2141,Z5826,(R (R (R (R Z7693 u55 55) u89 89) u98 98) u119 119)⟩,⟨Z992,(R u112 Z2485 112),(R Z6842 u98 98),Z992⟩,⟨(R Z1333 u10 10),(R u112 (R u96 Z3309 96) 112),(R (R Z7091 u55 55) u119 119),(R Z1333 u10 10)⟩,⟨(R u96 Z1652 96),Z3670,(R Z7442 u89 89),(R u96 Z1652 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1821,Z3773,(R (R Z7483 u55 55) u119 119)⟩,⟨(R u74 Z702 74),(R u112 Z2269 112),(R Z6358 u89 89),(R (R Z7738 u98 98) u99 99)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z2996 u114 114) u121 121),(R Z6926 u75 75),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1440 96),Z3427,(R Z7304 u75 75),(R u96 Z1440 96)⟩⟩,⟨⟨Z293,(R u37 Z1886 37),Z3875,(R (R (R Z7535 u55 55) u99 99) u119 119)⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z2347 u101 101) u105 105),(R (R (R Z6639 u55 55) u105 105) u119 119),(R (R (R Z7791 u55 55) u99 99) u119 119)⟩,⟨Z1148,Z3092,(R (R Z6992 u98 98) u99 99),Z1148⟩,⟨(R u85 Z1507 85),Z3509,(R (R (R Z7353 u75 75) u98 98) u99 99),(R u85 Z1507 85)⟩⟩,⟨⟨Z392,(R u112 Z2067 112),(R u97 Z4676 97),(R Z7599 u99 99)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u48 Z2471 48),(R Z6795 u89 89),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1241 96),Z3158,(R (R Z7059 u75 75) u99 99),(R u96 Z1241 96)⟩,⟨(R u96 Z1603 96),Z3639,(R Z7401 u98 98),(R u96 Z1603 96)⟩⟩,⟨⟨Z611,(R Z2162 u10 10),Z5954,(R (R (R Z7698 u89 89) u99 99) u105 105)⟩,⟨Z1015,Z2648,(R Z6855 u99 99),Z1015⟩,⟨(R u74 Z1353 74),Z3319,(R Z7126 u89 89),(R u74 Z1353 74)⟩,⟨(R u96 Z1658 96),Z3703,(R (R (R Z7449 u55 55) u98 98) u119 119),(R u96 Z1658 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R Z1733 u33 33) u50 50),Z3724,(R Z7455 u99 99)⟩,⟨Z633,Z2204,Z6050,(R (R (R (R Z7714 u55 55) u89 89) u105 105) u119 119)⟩,⟨Z1022,(R u49 (R u37 Z2698 37) 49),(R (R Z6880 u55 55) u119 119),Z1022⟩,⟨Z1376,Z3325,(R Z7142 u99 99),Z1376⟩⟩,⟨⟨(R u1 Z205 1),Z1863,Z3842,(R Z7491 u98 98)⟩,⟨Z724,(R u112 Z2281 112),(R (R (R Z6520 u55 55) u89 89) u119 119),(R (R (R Z7755 u55 55) u98 98) u119 119)⟩,⟨(R u85 Z1122 85),Z3031,Z6945,(R u85 Z1122 85)⟩,⟨(R u96 Z1451 96),Z3446,(R (R Z7311 u75 75) u99 99),(R u96 Z1451 96)⟩⟩,⟨⟨Z320,(R u37 (R Z1897 u33 33) 37),Z4129,(R Z7550 u105 105)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2376 112),Z6713,(R (R (R Z7819 u55 55) u105 105) u119 119)⟩,⟨(R u85 Z1186 85),Z3109,(R Z7000 u98 98),(R u85 Z1186 85)⟩,⟨(R u96 Z1546 96),Z3555,(R (R (R Z7363 u75 75) u99 99) u105 105),(R u96 Z1546 96)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z2084,Z5687,(R (R (R Z7614 u55 55) u105 105) u119 119)⟩,⟨(R (R Z960 u3 3) u51 51),(R u112 Z2477 112),(R Z6809 u99 99),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z1278 u9 9) u57 57),Z3249,(R Z7067 u75 75),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u32 Z1642 32),Z3649,Z7409,(R u32 Z1642 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1770,Z3761,(R Z7460 u99 99)⟩,⟨(R Z644 u9 9),(R (R Z2236 u99 99) u105 105),(R Z6135 u99 99),(R (R (R Z7727 u55 55) u89 89) u119 119)⟩,⟨Z1027,(R Z2891 u119 119),(R Z6894 u105 105),Z1027⟩,⟨(R (R Z1407 u75 75) u89 89),Z3333,(R Z7156 u105 105),(R (R Z1407 u75 75) u89 89)⟩⟩,⟨⟨Z261,(R u37 Z1873 37),Z3855,(R (R (R Z7518 u55 55) u89 89) u119 119)⟩,⟨Z739,(R u37 Z2313 37),(R (R Z6576 u99 99) u105 105),(R (R (R (R Z7778 u55 55) u99 99) u105 105) u119 119)⟩,⟨(R u85 Z1127 85),(R (R Z3049 u115 115) u121 121),(R Z6961 u98 98),(R u85 Z1127 85)⟩,⟨(R u96 Z1458 96),Z3488,(R (R (R Z7328 u55 55) u75 75) u119 119),(R u96 Z1458 96)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1972 u98 98) u101 101),(R u97 Z4296 97),(R (R Z7562 u55 55) u119 119)⟩,⟨Z883,(R u48 Z2406 48),Z6725,Z883⟩,⟨(R u32 Z1203 32),(R Z3128 u57 57),(R Z7006 u99 99),(R u32 Z1203 32)⟩,⟨(R u96 Z1559 96),Z3564,(R (R Z7369 u75 75) u99 99),(R u96 Z1559 96)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R (R Z2109 u9 9) u33 33) u57 57),Z5741,(R (R (R Z7688 u89 89) u98 98) u99 99)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2481 112),(R (R (R Z6835 u55 55) u89 89) u119 119),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1312,(R u48 (R u32 Z3274 32) 48),(R (R Z7078 u55 55) u119 119),Z1312⟩,⟨(R u96 Z1647 96),Z3663,(R (R Z7435 u89 89) u99 99),(R u96 Z1647 96)⟩⟩⟩,⟨⟨⟨Z184,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3767,Z7476⟩,⟨(R (R Z670 u69 69) u73 73),(R u48 Z2243 48),(R (R (R Z6278 u55 55) u75 75) u119 119),(R (R (R Z7734 u98 98) u99 99) u105 105)⟩,⟨Z1036,(R (R Z2971 u50 50) u57 57),(R (R Z6922 u75 75) u98 98),Z1036⟩,⟨(R (R Z1412 u75 75) u89 89),Z3384,(R Z7293 u75 75),(R (R Z1412 u75 75) u89 89)⟩⟩,⟨⟨Z270,(R u37 Z1880 37),Z3869,(R (R (R Z7527 u55 55) u98 98) u119 119)⟩,⟨(R Z773 u75 75),(R (R Z2342 u101 101) u105 105),(R Z6594 u99 99),(R (R (R Z7783 u55 55) u99 99) u119 119)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z3080,(R (R Z6982 u89 89) u98 98),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u85 Z1500 85),Z3500,(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),(R u85 Z1500 85)⟩⟩,⟨⟨Z380,(R (R (R Z2024 u99 99) u101 101) u119 119),(R u97 Z4492 97),(R Z7591 u98 98)⟩,⟨(R Z907 u50 50),(R u112 Z2431 112),(R (R Z6769 u75 75) u98 98),(R Z907 u50 50)⟩,⟨(R u96 Z1235 96),(R (R Z3153 u117 117) u121 121),(R Z7053 u75 75),(R u96 Z1235 96)⟩,⟨(R u96 Z1600 96),Z3620,(R (R (R Z7394 u55 55) u75 75) u119 119),(R u96 Z1600 96)⟩⟩,⟨⟨(R Z591 u10 10),Z2144,Z5827,(R (R Z7694 u89 89) u98 98)⟩,⟨Z993,(R u112 Z2487 112),(R (R (R Z6844 u55 55) u98 98) u119 119),Z993⟩,⟨(R u74 Z1347 74),(R u112 (R u96 Z3310 96) 112),(R (R Z7119 u89 89) u99 99),(R u74 Z1347 74)⟩,⟨(R u96 Z1653 96),Z3697,(R Z7443 u89 89),(R u96 Z1653 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1822,Z3774,(R (R Z7485 u55 55) u119 119)⟩,⟨(R u74 Z703 74),(R u112 Z2273 112),(R Z6366 u99 99),(R (R Z7739 u98 98) u99 99)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z2997 u114 114) u121 121),(R Z6929 u75 75),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1444 96),Z3428,(R Z7305 u75 75),(R u96 Z1444 96)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u37 Z1887 37),Z3884,(R Z7536 u99 99)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2349 48),(R (R (R Z6640 u55 55) u105 105) u119 119),(R (R (R Z7793 u55 55) u99 99) u119 119)⟩,⟨(R (R Z1172 u21 21) u55 55),Z3093,(R (R Z6994 u98 98) u105 105),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u85 Z1512 85),Z3514,(R (R (R Z7355 u75 75) u98 98) u105 105),(R u85 Z1512 85)⟩⟩,⟨⟨Z403,(R u112 Z2070 112),(R u97 Z4732 97),(R (R (R Z7601 u55 55) u99 99) u119 119)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u112 Z2472 112),(R Z6796 u98 98),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1244 96),(R u118 Z3189 118),(R (R Z7061 u75 75) u105 105),(R u96 Z1244 96)⟩,⟨(R u96 Z1604 96),Z3641,(R Z7404 u105 105),(R u96 Z1604 96)⟩⟩,⟨⟨(R Z616 u75 75),(R (R Z2183 u98 98) u105 105),(R Z5994 u99 99),(R (R Z7699 u89 89) u99 99)⟩,⟨Z1017,(R (R Z2652 u50 50) u51 51),(R (R (R Z6865 u55 55) u105 105) u119 119),Z1017⟩,⟨Z1360,Z3320,(R (R Z7128 u98 98) u99 99),Z1360⟩,⟨Z1723,Z3704,(R Z7450 u98 98),Z1723⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z1735 u33 33) u50 50),Z3756,(R (R (R Z7457 u55 55) u99 99) u119 119)⟩,⟨Z634,Z2205,(R Z6058 u89 89),(R (R Z7716 u89 89) u105 105)⟩,⟨Z1023,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6885 u75 75),Z1023⟩,⟨Z1380,Z3326,(R Z7143 u99 99),Z1380⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z1864,Z3849,(R Z7492 u99 99)⟩,⟨Z735,(R u112 Z2287 112),(R (R (R Z6554 u55 55) u98 98) u119 119),(R (R (R Z7763 u55 55) u98 98) u119 119)⟩,⟨(R u85 Z1124 85),Z3032,Z6946,(R u85 Z1124 85)⟩,⟨(R u96 Z1452 96),Z3449,(R (R (R Z7316 u55 55) u75 75) u119 119),(R u96 Z1452 96)⟩⟩,⟨⟨(R Z323 u3 3),Z1924,Z4153,(R Z7551 u105 105)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u112 Z2385 112),Z6718,(R (R (R Z7827 u55 55) u105 105) u119 119)⟩,⟨(R u85 Z1188 85),Z3115,(R (R Z7002 u99 99) u105 105),(R u85 Z1188 85)⟩,⟨(R u96 Z1547 96),Z3559,(R (R (R (R Z7366 u55 55) u75 75) u99 99) u119 119),(R u96 Z1547 96)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R Z2105 u9 9) u33 33),Z5693,(R (R Z7627 u55 55) u119 119)⟩,⟨(R (R Z962 u3 3) u51 51),(R u112 Z2478 112),Z6812,(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1279 u9 9) u57 57),Z3250,Z7068,(R (R Z1279 u9 9) u57 57)⟩,⟨(R u96 Z1644 96),Z3651,Z7410,(R u96 Z1644 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1787 u3 3) u33 33),Z3763,(R (R (R Z7470 u55 55) u105 105) u119 119)⟩,⟨(R (R Z665 u69 69) u73 73),(R (R (R Z2237 u75 75) u99 99) u105 105),(R (R Z6156 u55 55) u119 119),(R (R (R Z7728 u55 55) u89 89) u119 119)⟩,⟨Z1029,Z2946,(R (R Z6897 u55 55) u119 119),Z1029⟩,⟨(R Z1408 u89 89),Z3339,(R (R Z7159 u55 55) u119 119),(R Z1408 u89 89)⟩⟩,⟨⟨Z262,(R u37 Z1874 37),Z3861,(R Z7520 u89 89)⟩,⟨Z747,Z2314,(R (R (R Z6587 u55 55) u99 99) u119 119),(R (R Z7779 u99 99) u105 105)⟩,⟨(R u118 (R u85 Z1128 85) 118),(R Z3050 u115 115),(R Z6962 u99 99),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1466,Z3495,(R (R (R Z7343 u75 75) u89 89) u98 98),Z1466⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1977,Z4333,(R (R Z7563 u55 55) u119 119)⟩,⟨Z894,(R u48 Z2408 48),(R (R Z6727 u55 55) u119 119),Z894⟩,⟨(R u32 Z1206 32),(R Z3130 u57 57),(R Z7007 u99 99),(R u32 Z1206 32)⟩,⟨(R u96 Z1560 96),Z3566,(R (R (R (R Z7379 u55 55) u75 75) u105 105) u119 119),(R u96 Z1560 96)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z2136,Z5742,(R (R (R Z7690 u89 89) u98 98) u105 105)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2482 112),(R Z6838 u89 89),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1316,(R u112 (R u96 Z3300 96) 112),Z7079,Z1316⟩,⟨(R u96 Z1650 96),Z3665,(R Z7438 u89 89),(R u96 Z1650 96)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1818,Z3769,Z7477⟩,⟨Z671,(R u48 Z2247 48),(R Z6288 u75 75),(R (R Z7735 u98 98) u99 99)⟩,⟨(R u85 Z1070 85),(R (R Z2993 u114 114) u121 121),(R (R Z6923 u75 75) u99 99),(R u85 Z1070 85)⟩,⟨(R u32 Z1414 32),Z3385,(R (R Z7297 u75 75) u98 98),(R u32 Z1414 32)⟩⟩,⟨⟨Z272,(R u37 Z1881 37),Z3870,(R Z7530 u98 98)⟩,⟨(R Z775 u75 75),(R (R Z2343 u101 101) u105 105),(R Z6596 u99 99),(R Z7784 u99 99)⟩,⟨(R u118 Z1140 118),Z3087,(R (R Z6983 u89 89) u99 99),(R u118 Z1140 118)⟩,⟨(R u85 Z1501 85),Z3505,(R (R Z7351 u75 75) u89 89),(R u85 Z1501 85)⟩⟩,⟨⟨Z382,(R u48 Z2035 48),(R u97 Z4496 97),(R (R (R Z7593 u55 55) u98 98) u119 119)⟩,⟨(R Z908 u50 50),(R u112 Z2433 112),(R (R Z6770 u75 75) u99 99),(R Z908 u50 50)⟩,⟨(R u96 Z1236 96),(R Z3155 u117 117),(R (R Z7057 u75 75) u89 89),(R u96 Z1236 96)⟩,⟨(R u96 Z1601 96),Z3632,(R Z7397 u75 75),(R u96 Z1601 96)⟩⟩,⟨⟨(R u74 Z605 74),Z2153,Z5855,(R (R Z7695 u89 89) u98 98)⟩,⟨Z999,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z6847 u98 98),Z999⟩,⟨(R u74 Z1349 74),Z3317,(R (R Z7121 u89 89) u105 105),(R u74 Z1349 74)⟩,⟨(R u96 Z1654 96),Z3699,(R (R Z7444 u98 98) u99 99),(R u96 Z1654 96)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1828,Z3794,Z7486⟩,⟨(R u74 Z704 74),(R u112 Z2274 112),Z6426,(R (R (R (R Z7750 u55 55) u98 98) u105 105) u119 119)⟩,⟨Z1095,Z3009,(R Z6931 u75 75),Z1095⟩,⟨(R u96 Z1445 96),Z3437,(R Z7306 u75 75),(R u96 Z1445 96)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u37 Z1891 37),Z3977,(R Z7537 u99 99)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2359 48),(R Z6648 u105 105),(R Z7794 u99 99)⟩,⟨(R u85 Z1175 85),Z3103,(R Z6995 u98 98),(R u85 Z1175 85)⟩,⟨(R Z1515 u89 89),Z3530,(R (R Z7356 u75 75) u98 98),(R Z1515 u89 89)⟩⟩,⟨⟨Z404,(R u112 Z2071 112),Z5132,(R Z7602 u99 99)⟩,⟨Z936,(R u112 Z2473 112),(R Z6797 u99 99),Z936⟩,⟨(R u96 Z1245 96),(R u118 Z3202 118),(R Z7062 u75 75),(R u96 Z1245 96)⟩,⟨(R u96 Z1605 96),Z3642,Z7405,(R u96 Z1605 96)⟩⟩,⟨⟨Z618,Z2189,Z6042,(R (R (R (R Z7701 u55 55) u89 89) u99 99) u119 119)⟩,⟨Z1018,(R (R Z2675 u114 114) u115 115),(R Z6868 u105 105),Z1018⟩,⟨Z1371,Z3321,(R (R (R Z7133 u55 55) u98 98) u119 119),Z1371⟩,⟨Z1725,Z3706,(R Z7451 u98 98),Z1725⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12664 ok12664)
