import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s16696 : Store4 := (node (node (node (node (node (lf 1589410) (lf 1564861) (lf 3457325) (lf 882782497342373900)) (node (lf 47832447000599) (lf 48933972369477) (lf 756694357796782104) (lf 1125981278890704916)) (node (lf 26941055131685) (lf 7986798631) (lf 1135002774548742190) (lf 8707773014585280905242)) (node (lf 3825639465) (lf 136905775456441) (lf 1056818) (lf 945863679390810154))) (node (node (lf 42334217805837) (lf 116561655931074) (lf 3359055) (lf 8707809035685718540300)) (node (lf 120409073901723) (lf 14430126278) (lf 819744752848519196) (lf 9224281845351552991252)) (node (lf 25841409253391) (lf 8255266891) (lf 981884785264377910) (lf 129749620178980)) (node (lf 1531963) (lf 14020102025499227619388) (lf 74770146476040) (lf 1062957271447273522))) (node (node (lf 1187857) (lf 1053962173398212802) (lf 3457393) (lf 693635709025861652)) (node (lf 1302559) (lf 67626072629275) (lf 981874339568369694) (lf 909811792090529818)) (node (lf 11879686313) (lf 1135037413930401964) (lf 927853684363739212) (lf 1126010965704917028)) (node (lf 4094124085) (lf 1056889) (lf 8707529812508821061644) (lf 1126034055449444402))) (node (node (lf 679963) (lf 1695823) (lf 3539325) (lf 1098959680723779604)) (node (lf 56628540203047) (lf 1679517) (lf 900814494413422636) (lf 1062934181702877210)) (node (lf 134153036562613) (lf 136905641074869) (lf 1117012565295038554) (lf 1098986069003108390)) (node (lf 16980091053) (lf 3375389) (lf 945832893064970252) (lf 9003074068540780544074)))) (node (node (node (lf 40134926082057) (lf 1548465) (lf 3473729) (lf 1062926485121548300)) (node (lf 84628054252200188107194376) (lf 64327135043605) (lf 878304192119652376) (lf 1044916484390141972)) (node (lf 26941055082509) (lf 57731273269289) (lf 918833290969448500) (lf 9002956948562189631514)) (node (lf 8120639529) (lf 136905574121656) (lf 1098986069003108385) (lf 1062960569982205994))) (node (node (lf 112160656195725) (lf 1035941177416278210) (lf 3391835) (lf 666610813532012558)) (node (lf 1286173) (lf 5973385289) (lf 927831143905607708) (lf 9003056024455457079316)) (node (lf 1450033) (lf 1941613) (lf 963872585778118714) (lf 111055640870948)) (node (lf 67624193450027) (lf 16980599029) (lf 1098953083654127624) (lf 945866977925742642))) (node (node (lf 79724190736521) (lf 42336231399437) (lf 3408249) (lf 7453178241490100633620)) (node (lf 104464276209806) (lf 14698569883) (lf 810740302842593320) (lf 1125984577425539098)) (node (lf 16174686377) (lf 132507057856689) (lf 1080976071694614604) (lf 15838576676)) (node (lf 4094074909) (lf 3449251) (lf 693631310845132812) (lf 9224281871739832057924))) (node (node (lf 3557007381) (lf 5436465229) (lf 734172510832263184) (lf 909808493555662868)) (node (lf 22542605918217) (lf 6376087631) (lf 963864889196724268) (lf 945840589646479386)) (node (lf 34638307680295) (lf 2023543) (lf 1135043456478969976) (lf 1062964968028782630)) (node (lf 4228341791) (lf 3490077) (lf 76969169698828) (lf 9224471044914414518380)))) (node (node (node (lf 110512261177481) (lf 1630403) (lf 3227973) (lf 8707745985290935238668)) (node (lf 101165338624136) (lf 16443416787) (lf 981874339165716504) (lf 1125981278890770452)) (node (lf 130304007577741) (lf 136905372803241) (lf 981883685752750132) (lf 9224470999834437779482)) (node (lf 12416639129) (lf 68727731871803) (lf 7748263089678137262088) (lf 1062964968028782634))) (node (node (lf 25840603766799) (lf 127556839325892) (lf 3490145) (lf 9529753614)) (node (lf 10478020867438799962124) (lf 5973286937) (lf 1080953531236483100) (lf 2818883606)) (node (lf 3288703017) (lf 68726792233005) (lf 1135009371618508858) (lf 137447141163044)) (node (lf 67623924883483) (lf 16980484285) (lf 78074720927756) (lf 1126010965704917042))) (node (node (lf 96766755192968) (lf 12249124497688531337228) (lf 3187075) (lf 9224065672569438814228)) (node (lf 270365) (lf 1794261) (lf 954855490918711336) (lf 945840589646381082)) (node (lf 29140480991253) (lf 7852679251) (lf 1135020366734786638) (lf 3355787302)) (node (lf 8389107741) (lf 3211529) (lf 7453178237092054122508) (lf 9224434994127162933316))) (node (node (lf 46732801155093) (lf 5436448785) (lf 837759150552727568) (lf 1098959680723795988)) (node (lf 127555698294953) (lf 8523603999) (lf 1135001675037114412) (lf 7453367395972985421850)) (node (lf 65424633258007) (lf 136905775308983) (lf 945837291111456788) (lf 107756703334442)) (node (lf 12819325103) (lf 3195173) (lf 76969169731596) (lf 12819325103)))) (node (node (node (lf 1155085) (lf 46734412161093) (lf 3293515) (lf 8707773006888699510796)) (node (lf 6107144219) (lf 16443416725) (lf 756694358065217564) (lf 9224254823753788719124)) (node (lf 129754184654988) (lf 1080992019110232232) (lf 1144013272338382900) (lf 3355787300)) (node (lf 16711622837) (lf 1144052860663447738) (lf 9002677715489687502856) (lf 1126029657402867754))) (node (node (lf 113810124972175) (lf 50033081294923) (lf 3228003) (lf 8707745986390446866446)) (node (lf 10537361549) (lf 52232909840411) (lf 774708756708950046) (lf 14093533206)) (node (lf 11879702701) (lf 132507057627309) (lf 954873083104755784) (lf 1098986069003108388)) (node (lf 137451705696443) (lf 17114808510) (lf 666609713483513868) (lf 1126015363751493682))) (node (node (lf 679957) (lf 13758980237) (lf 3416479) (lf 882786895388770324)) (node (lf 160531650773029) (lf 1745101) (lf 783720904101576748) (lf 84665751126042)) (node (lf 64325524299813) (lf 68727597867061) (lf 1135023665269669972) (lf 129749620244518)) (node (lf 12685058221) (lf 3490065) (lf 76968632811532) (lf 9224281872839343685702))) (node (node (lf 98966516727957) (lf 63228026200147) (lf 981874338628845584) (lf 945837291111530516)) (node (lf 1342130966160048171) (lf 1892515) (lf 918829992434565166) (lf 9224254827052323602458)) (node (lf 135252682408119) (lf 113643749955258445950812216) (lf 1125984577425514522) (lf 409642)) (node (lf 17114325175) (lf 3457321) (lf 1044912086343565324) (lf 17114325175))))) (node (node (node (node (lf 1122313) (lf 1564857) (lf 3359023) (lf 909804095509250060)) (node (lf 47832447049751) (lf 64327135158341) (lf 774708756306296856) (lf 882786895388885012)) (node (lf 24741897609229) (lf 6912794663) (lf 819754099167117364) (lf 9002920919765170602010)) (node (lf 3825639449) (lf 136905641238713) (lf 134148203626529) (lf 1062957271447273514))) (node (node (lf 95118293082253) (lf 116561924366530) (lf 3424597) (lf 9003074034455920082956)) (node (lf 102265185861787) (lf 16510542034) (lf 837759151358033948) (lf 8560235087493820203028)) (node (lf 11142112670088899674126) (lf 8255266859) (lf 1135007172595253302) (lf 134148203560996)) (node (lf 34638576115755) (lf 14020102025499227553852) (lf 945830694041763848) (lf 13153894450))) (node (node (lf 82208726765350394861289480) (lf 1679437) (lf 3482023) (lf 693635709294297108)) (node (lf 86441664369572614550798358) (lf 12765696389844702937114) (lf 1134996726899245086) (lf 945840589646364698)) (node (lf 11879686289) (lf 13577380161132188794928) (lf 954875282128011340) (lf 1062964968028782628)) (node (lf 4094124077) (lf 1056881) (lf 9002677717688710758412) (lf 7748542345840383574084))) (node (node (lf 679987) (lf 12322848423588720623686) (lf 3359103) (lf 1125981278890655764)) (node (lf 1384489) (lf 2072733) (lf 918828892922937388) (lf 1098962979258712090)) (node (lf 134152768102548) (lf 138555110105300) (lf 1135026963804553306) (lf 945866977925742630)) (node (lf 1564735) (lf 3391773) (lf 1062926485121433612) (lf 9224434997425697816650)))) (node (node (node (lf 1188989886728896521) (lf 1515697) (lf 3506497) (lf 1098955282677383180)) (node (lf 101715094446217) (lf 12544308436063486623764) (lf 900809545872900120) (lf 1062930883168059412)) (node (lf 59926672416805) (lf 66528037642281) (lf 927840490224205876) (lf 9224317877447106904090)) (node (lf 8120639513) (lf 2056315) (lf 1098993765584617505) (lf 13556596778))) (node (node (lf 112161729937549) (lf 1646665) (lf 3318163) (lf 9002677718788222386190)) (node (lf 15944730714125) (lf 8120901717) (lf 954852741669879836) (lf 9003074038853966594068)) (node (lf 3288719405) (lf 68727060930637) (lf 981886984287633466) (lf 115454224252964)) (node (lf 32439015923739) (lf 16980599021) (lf 8707809033486695284744) (lf 1062960569982206002))) (node (node (lf 97316511015053) (lf 59928551710733) (lf 3424633) (lf 7748326146669990330388)) (node (lf 10671571086) (lf 16846119115) (lf 837761900606865448) (lf 84665751093274)) (node (lf 16174686353) (lf 16175169712) (lf 1117004868713644108) (lf 1099008059235991588)) (node (lf 8389107765) (lf 3482023) (lf 693631311247785996) (lf 8707809066472044118084))) (node (node (lf 5704491029) (lf 5436465225) (lf 756694357259911184) (lf 945837291111497748)) (node (lf 57727112241189) (lf 6376087583) (lf 981879287706239020) (lf 1062934181702942746)) (node (lf 65425170161715) (lf 66528440148023) (lf 1144052854756982908) (lf 1098993765584617510)) (node (lf 8523341883) (lf 3522845) (lf 945832893064986636) (lf 8523341883)))) (node (node (node (lf 110512261243017) (lf 1663171) (lf 3293509) (lf 107761535320076)) (node (lf 1269787) (lf 14295916693) (lf 1116982327987077144) (lf 7453367392674450538516)) (node (lf 130304812884109) (lf 132506789159081) (lf 1080962877555081268) (lf 3355754532)) (node (lf 16711622839) (lf 69827243499579) (lf 8559919828922833928200) (lf 1098993765584617514))) (node (node (lf 43433863553039) (lf 110514207752328) (lf 3514795) (lf 1125977980355788814)) (node (lf 10478020867438799912972) (lf 8120901657) (lf 1116982328255512604) (lf 3355754518)) (node (lf 3288702993) (lf 13429734148749316948012) (lf 1144016570873266234) (lf 909834881834975268)) (node (lf 138001394393243) (lf 1139548161054703804) (lf 5682263784414951669772) (lf 1062964968028782642))) (node (node (lf 96766755176584) (lf 13758980293) (lf 3219847) (lf 81366410887188)) (node (lf 270361) (lf 1794253) (lf 981877088682983464) (lf 1062934181702844442)) (node (lf 64324987412517) (lf 7718199347) (lf 981901277938794580) (lf 107756703334438)) (node (lf 12685107381) (lf 3293455) (lf 7748326142271943819276) (lf 134153572876356))) (node (node (lf 46732801187861) (lf 5436416017) (lf 900809545336029200) (lf 81367216242708)) (node (lf 127555161366664) (lf 729169) (lf 1144008874291871788) (lf 7748515301152875118618)) (node (lf 65425170161703) (lf 140204310192311) (lf 1098959680723755028) (lf 111055640870954)) (node (lf 12819325087) (lf 3227941) (lf 882782497342308364) (lf 12819325087)))) (node (node (node (lf 24740957921293) (lf 178126521434181) (lf 3391821) (lf 9002920912068589207564)) (node (lf 50031738724379) (lf 134704470204565) (lf 774708756574732316) (lf 7748542319452104507412)) (node (lf 129754989961356) (lf 8255283307) (lf 837769597188259894) (lf 107756703268900)) (node (lf 12416524441) (lf 1135045110511911098) (lf 74770146426888) (lf 1126034055449444394))) (node (node (lf 113811198713999) (lf 1486246156383649867) (lf 3309923) (lf 8707809036785230168078)) (node (lf 10537312397) (lf 67626072694859) (lf 837759151492251678) (lf 84665214205978)) (node (lf 11879702697) (lf 1135039063399416012) (lf 981894680869027912) (lf 945866977925742628)) (node (lf 137451571470490) (lf 17114775742) (lf 666609714020384780) (lf 1099005860212703282))) (node (node (lf 417815) (lf 15906480325) (lf 3441021) (lf 909808493555646484)) (node (lf 160532187643941) (lf 2072789) (lf 810742501865848876) (lf 882790193923702810)) (node (lf 64324987297813) (lf 66528305913909) (lf 981902377450422358) (lf 134148203626534)) (node (lf 12685058205) (lf 3408153) (lf 76969169682444) (lf 9224317901636362715206))) (node (node (lf 116558702772373) (lf 6107603027) (lf 1116982327450206224) (lf 1044916484390076436)) (node (lf 1342130966965354539) (lf 1925283) (lf 954858789453594670) (lf 7453376403172240179226)) (node (lf 1515577) (lf 113643749955258445145505848) (lf 1125984577896005658) (lf 134148203626538)) (node (lf 12819226783) (lf 3162411) (lf 1062926485121482764) (lf 12819226783))))) (node (node (node (node (lf 22541666230281) (lf 1564849) (lf 3408193) (lf 945832893065084940)) (node (lf 84628054252200188107210772) (lf 46734814781461) (lf 810737553325326360) (lf 909808493555761172)) (node (lf 59926403964965) (lf 16577798375) (lf 837768497676632116) (lf 9224281848650087874586)) (node (lf 8120639541) (lf 136905708437688) (lf 137447141163041) (lf 1098986069003108394))) (node (node (lf 112711552868493) (lf 1468229559387750471) (lf 3359063) (lf 9224434963340837355532)) (node (lf 119857371906203) (lf 5973401685) (lf 900809546141335580) (lf 8707809040083765051412)) (node (lf 104465417232526) (lf 7181262891) (lf 918836589504331834) (lf 137447141097508)) (node (lf 67624193450035) (lf 14020102025498824900668) (lf 1098953083654062088) (lf 1098986069003108402))) (node (node (lf 82209907429036952849072140) (lf 44535388921925) (lf 3506545) (lf 693635709831168020)) (node (lf 86441664369572614550798350) (lf 14698569931) (lf 774711505823563816) (lf 1062934181702828058)) (node (lf 16174686381) (lf 13577380161131920359472) (lf 963882481382768716) (lf 1098993765584617508)) (node (lf 4094124061) (lf 3252619) (lf 9224038646573628030988) (lf 8707773037675025088580))) (node (node (lf 1220629) (lf 113813078204559) (lf 3383707) (lf 81367216209940)) (node (lf 26940786663461) (lf 1135026967093543068) (lf 927836092177694764) (lf 1125984577425588250)) (node (lf 134153036538004) (lf 138555110105268) (lf 1144034163059310682) (lf 1098989367538040870)) (node (lf 4228341815) (lf 3440925) (lf 1098955282677268492) (lf 9003074072938827055186)))) (node (node (node (lf 92919001391241) (lf 104466222612656) (lf 3522881) (lf 1125976880844259340)) (node (lf 12349284500) (lf 12544308436063486509076) (lf 918823944382414872) (lf 9932521492)) (node (lf 59926403915789) (lf 62129453998121) (lf 954862087988478004) (lf 9003074042152501477402)) (node (lf 12416639157) (lf 69827377979483) (lf 5682227753418909384712) (lf 1098989367538040874))) (node (node (lf 112161730035853) (lf 99135754527527676485861384) (lf 3408225) (lf 78068681310222)) (node (lf 85835946946058649289785356) (lf 5973385241) (lf 963859940924637212) (lf 9224434967738883866644)) (node (lf 3288719401) (lf 68727060930605) (lf 1080966176089964602) (lf 129749620244516)) (node (lf 67623924949035) (lf 16980549869) (lf 8707908112678497615880) (lf 13556596786))) (node (node (lf 97316510998665) (lf 59928551661581) (lf 3449251) (lf 8707556838504631844884)) (node (lf 12751986842) (lf 14698504347) (lf 918826693899681832) (lf 882790193923670042)) (node (lf 1482805) (lf 16175136944) (lf 1135019267223158860) (lf 1126029657402867748)) (node (lf 4094009373) (lf 3514795) (lf 693631311784656908) (lf 9224317900536851087428))) (node (node (lf 29139004497941) (lf 5436448841) (lf 774708755769425936) (lf 1044916484390043668)) (node (lf 89464347826477860678565896) (lf 6376054863) (lf 1080958479508570156) (lf 1098962979258777626)) (node (lf 30239992635415) (lf 140204444672215) (lf 7527109346167288709164) (lf 1126015363751493670)) (node (lf 8523341855) (lf 3359007) (lf 1062926485121449996) (lf 8523341855)))) (node (node (node (lf 92369178460297) (lf 1728707) (lf 3211591) (lf 9002893890470824935436)) (node (lf 32437673631771) (lf 16443416773) (lf 1134996726496591896) (lf 8707745989688981749780)) (node (lf 103365905588364) (lf 136904835670185) (lf 1116991674574110772) (lf 115454224154660)) (node (lf 12416622761) (lf 140204578660539) (lf 666607514057605128) (lf 1126015363751493674))) (node (node (lf 1216014783430770703) (lf 127556839309448) (lf 3539297) (lf 9529868302)) (node (lf 86322065875085) (lf 1794139) (lf 1134996726765027356) (lf 134148203528214)) (node (lf 7583703085) (lf 13429788191944845393964) (lf 918844286085726280) (lf 945863679390810148)) (node (lf 138001528610971) (lf 14093889002893577273406) (lf 666609713080860684) (lf 14093533234))) (node (node (lf 221205) (lf 112713566560397) (lf 3375485) (lf 81366679322644)) (node (lf 270353) (lf 2072795) (lf 1080956280485314600) (lf 1098962979258679322)) (node (lf 64324987412501) (lf 2007157) (lf 1080980469741125716) (lf 111055640870950)) (node (lf 12685107373) (lf 3408145) (lf 8707556834106585333772) (lf 9224471022924181962820))) (node (node (lf 99516339658901) (lf 7583965201) (lf 918823943845543952) (lf 882786895388819476)) (node (lf 127555698237576) (lf 12987084340326780502048) (lf 810743601377476654) (lf 8707745992987516633114)) (node (lf 65424633159703) (lf 113643749955258445950943320) (lf 1098959681596850196) (lf 115454224252970)) (node (lf 17114325179) (lf 3309861) (lf 909804095509184524) (lf 17114325179)))) (node (node (node (lf 42333143965709) (lf 178126521466949) (lf 3440973) (lf 9224281840953506480140)) (node (lf 50031738740763) (lf 103367511432038939215151126) (lf 783715955829489692) (lf 8707773011286746021908)) (node (lf 26941189349415) (lf 7315742795) (lf 918834390481076278) (lf 111055640805412)) (node (lf 16711622825) (lf 68727732084845) (lf 1098953083654012936) (lf 909834881834975282))) (node (node (lf 113260302041231) (lf 1486246157188956235) (lf 3244397) (lf 129751902421006)) (node (lf 12684861589) (lf 50033349713947) (lf 878304192522305566) (lf 84665751076890)) (node (lf 11879702673) (lf 1135039063399415980) (lf 1117002669690388552) (lf 1062960569982205988)) (node (lf 137451705688218) (lf 1056895) (lf 7231790286609372577804) (lf 1099008059235991602))) (node (node (lf 679959) (lf 13758931085) (lf 3473789) (lf 945837291111481364)) (node (lf 160532187676709) (lf 1745053) (lf 819749701120606252) (lf 909811792090578970)) (node (lf 134702591025301) (lf 68727329169461) (lf 1135024764781297750) (lf 945863679390810150)) (node (lf 16980091061) (lf 3424537) (lf 882782497342259212) (lf 8707809069770579001418))) (node (node (lf 116560313417877) (lf 119860996235458) (lf 1134996725959720976) (lf 1062930883167993876)) (node (lf 1342130966965370923) (lf 128658297077922) (lf 981880387217866798) (lf 7748524308352129875994)) (node (lf 3825655849) (lf 113643749955257345633878072) (lf 137447141097505) (lf 137447141163050)) (node (lf 17114325151) (lf 3244331) (lf 1098955282677317644) (lf 17114325151))))) (node (node (node (node (lf 40134926016521) (lf 1548473) (lf 3440961) (lf 1044912086343630860)) (node (lf 84628054252200188107210760) (lf 64327135158293) (lf 837759151089598488) (lf 945837291111596052)) (node (lf 59926403964941) (lf 1908841) (lf 900818892459933748) (lf 8707809043382299934746)) (node (lf 3825541145) (lf 136905708339384) (lf 945863679390810145) (lf 1126007667169984554))) (node (node (lf 94568470151309) (lf 118211393167559) (lf 3359067) (lf 9224470992137856385036)) (node (lf 119859250954395) (lf 5973401673) (lf 918823944650850332) (lf 9002956945263654748180)) (node (lf 12752126127) (lf 16846266603) (lf 954865386523361338) (lf 107756703334436)) (node (lf 34638576050203) (lf 139105067245805) (lf 1062924286098292744) (lf 1126007667169984562))) (node (node (lf 82209907429036952849055752) (lf 59928551710789) (lf 3252619) (lf 7231817312605183361044)) (node (lf 105014032031887) (lf 16846119123) (lf 783718705078321192) (lf 1098962979258662938)) (node (lf 11879653521) (lf 111225898279994892218925104) (lf 981896879892283468) (lf 1126015363751493668)) (node (lf 8389107771) (lf 3318163) (lf 1062926485121318924) (lf 9002920942854914785348))) (node (node (lf 1946361877) (lf 13893189774) (lf 734170311808974864) (lf 882786895388786708)) (node (lf 31338833174565) (lf 6376087639) (lf 954857689941966892) (lf 909811792090644506)) (node (lf 31339772796967) (lf 138554908508340) (lf 1135039058432458864) (lf 1126010965704917030)) (node (lf 4228341807) (lf 3473693) (lf 1125976880844144652) (lf 137454792163436)))) (node (node (node (lf 110511187435657) (lf 1614019) (lf 3547567) (lf 7453367388276404027404)) (node (lf 12349284488) (lf 14295916741) (lf 954852741401444376) (lf 1098959680723894292)) (node (lf 90673421238059478307602444) (lf 136905372803273) (lf 963869287243235380) (lf 9224434971037418749978)) (node (lf 12416639145) (lf 69827377979451) (lf 630578717441228808) (lf 1126010965704917034))) (node (node (lf 1171471) (lf 128106595131529) (lf 3440993) (lf 945833992576598030)) (node (lf 10478020867438799962132) (lf 8120901705) (lf 981874339434151964) (lf 9224470996535902896148)) (node (lf 7583703087) (lf 62129722466349) (lf 1116994973108994106) (lf 134148203626532)) (node (lf 67623924949019) (lf 16980549821) (lf 8707502790911056789516) (lf 1098989367538040882))) (node (node (lf 96766755192972) (lf 12249124497688531386380) (lf 3506553) (lf 9002704743684521541652)) (node (lf 270367) (lf 16846119067) (lf 927833893154439208) (lf 909811792090546202)) (node (lf 33538661834789) (lf 132506990739632) (lf 1144026466477916236) (lf 1126034055449444388)) (node (lf 8389107757) (lf 3547567) (lf 7231817308207136849932) (lf 9003074065242245660740))) (node (node (lf 46731190542357) (lf 7583965261) (lf 810737552788455440) (lf 1062930883167961108)) (node (lf 101166882300040) (lf 6376054815) (lf 1116987276527599660) (lf 1125984577425653786)) (node (lf 65424633258023) (lf 140204444672183) (lf 882786895388745748) (lf 1099008059235991590)) (node (lf 12819325111) (lf 3178789) (lf 1098955282677284876) (lf 12819325111)))) (node (node (node (lf 109962438246537) (lf 1613893) (lf 3424585) (lf 7748542315054057996300)) (node (lf 50029859676187) (lf 14295802005) (lf 734173611149213724) (lf 9002893894868871446548)) (node (lf 129754989985965) (lf 1117024664621465768) (lf 1135006073083625524) (lf 134148203528228)) (node (lf 12416622745) (lf 1144052860663447770) (lf 666607514997129224) (lf 1099008059235991594))) (node (node (lf 96217938927759) (lf 1663051) (lf 3162467) (lf 1098956382189010958)) (node (lf 10537361557) (lf 52232909905995) (lf 1144003926019784732) (lf 409622)) (node (lf 7583703057) (lf 139104396091565) (lf 918844288233209928) (lf 1062957271447273508)) (node (lf 104466222637210) (lf 140204511772862) (lf 666609713215078412) (lf 1098993765584617522))) (node (node (lf 417813) (lf 15906480331) (lf 3391869) (lf 81367216193556)) (node (lf 29140078370853) (lf 1794205) (lf 1134999476013858856) (lf 1125984577425555482)) (node (lf 64325255864357) (lf 68727597867093) (lf 1117009266760155220) (lf 115454224252966)) (node (lf 16980091067) (lf 3457297) (lf 9224065668171392303116) (lf 7748542346939895201862))) (node (node (lf 117110136316053) (lf 50033618231379) (lf 954852740864573456) (lf 909808493555695636)) (node (lf 32438747504683) (lf 194621209395302) (lf 837765199141748782) (lf 9002893898167406329882)) (node (lf 12752191671) (lf 113643749955258445950943288) (lf 84671052791834) (lf 129749620244522)) (node (lf 12819292319) (lf 3424553) (lf 945832893065019404) (lf 12819292319)))) (node (node (node (lf 42334217707533) (lf 112163609419970) (lf 3457357) (lf 8560235083095773691916)) (node (lf 6107389979) (lf 135254360342726) (lf 810737553593761820) (lf 9002920916466635718676)) (node (lf 34637770743847) (lf 7315742763) (lf 954863187500105782) (lf 115454224187428)) (node (lf 16711622809) (lf 14020102025499227619436) (lf 1044909887320277000) (lf 945863679390810162))) (node (node (lf 113261375783055) (lf 1053962173263995074) (lf 3408241) (lf 693635708891643924)) (node (lf 12684861581) (lf 67626072694811) (lf 918823944785068062) (lf 882790193923653658)) (node (lf 16174686383) (lf 1080994218401956012) (lf 1135017068199903304) (lf 1098989367538040868)) (node (lf 1548349) (lf 1056893) (lf 7453151215494289850380) (lf 1126029657402867762))) (node (node (lf 417819) (lf 15906480269) (lf 3506557) (lf 1062930883167944724)) (node (lf 30239724216359) (lf 2072781) (lf 837764099630121004) (lf 945840589646413850)) (node (lf 103366442524820) (lf 139104933028021) (lf 1080983768276009050) (lf 1062957271447273510)) (node (lf 12684992669) (lf 3490073) (lf 909804095509135372) (lf 129755928952906))) (node (node (lf 30238650343447) (lf 1744981) (lf 734172511369134104) (lf 1098959680723828756)) (node (lf 1417261) (lf 7047274535) (lf 1080959579020197934) (lf 9224263834251578359834)) (node (lf 8120639543) (lf 136905775554793) (lf 409633) (lf 909834881834975274)) (node (lf 96718788214909369626001440) (lf 3309867) (lf 1125976880844193804) (lf 96718788214909369626001440))))))
set_option maxRecDepth 524288 in
private def p16696 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x51c07843a7872e0e6c0fa81b6864f0e9c42b832686431f7c19087e690bf0c8c19287e290bb095c11f485b8492040c1144767857a1d9a1e7c14310850f1e18e83c685030a041e7485985320d9a42bc39703ea0eea42ac1ab035e1c9240ac2890cf11e2e18e878a843b205421a40fd81fa0872429c049005121461d0881507791e2e18f878a909f108c145484d82b61ef2213c42707452126142884890970a1414186aa8cff054c0a8867e884f115421382c290930a0c33f484782a219f2422c2890fc903f607e8410805705140a5802a9087076408b442f832e01ea1f9c0bb00f50cd606e8335085e0fca417c25f0c6f02ec016462b817601f2184c3090c56054431b46298fda0f14208411182260444106430982a6056c314421b8612086a414c2d105b208fa3fec1ad08a304142288828888f03fc016418b81a6062a09bc0d5026d0a9e06987fc84d709ac153444583a2111a18bc1cf105d0c161df844481eb0c1418b40f381ea082c0794837856620da181c1910119089618182248fff06743ff484183fa0eda41fc19f011920f6102820b02ed109609c8124880f082c104815e83170acc0c58406826f04dc13a842487f310241fc80ec868711041a1431786fe0c5a3fec18b05661ff21dac2f107691ace359837c85eb0b4c22c42ed85da1984142873885db0a0c1438658854f0a9c17682f490530c7c414483b83b2057a193c327074e0e6a20cc107049608a2132c11909c500f6132803c845308a4192841883db02bc06183ed07c1031617881ed018920e60e883a08237079c0ff41198232082408d483783160de241ac1fd019100ee09e803b009d20ce09f833c90631804301419386e2064a18ac19d062920be0108331105b02c440a83a286e706141ac837883f307e41b983b68877052c02941bd85a60b641204051805a00a40a18050837706b40d8864482cb06ec10081bc82c70594103816287c70f8c10d43d3816201141e583e686670bfc21c40fd885e0cca01ac0fd07a600d21dac1ed07690f6621d80fa84fb09f41ec80449057004c0cd8090904b115c202482383a606da10ac2150001180612582470c01206614186708d73016c35c419383260e1240bc2910481204611182d30481202e02b85b4900f0a4c120480580da022235bc0630bb5017602e86b687a70f4c1ff422f845e08823f8c0e901b117a603185e88d6b054c06e43c7848e0af41e341b5836606d410646b38892115c1d0465784ba088a303c0630c0d119602c8656887710ec06c445987520e6a229c05d0d65113602e86b4816b02d403e443181a210c2056c0d10159112e1df8810888f034440c4433855a10ca222c0d1102d110e06887f0830f0ab40c3443d8786209221ac3bf10450f5e1e083d6881f0f0c40543bd81a220121bec3c106f90dee1e0837a86ef0f041bb437587820dd2058c0d1016102be06880ae8167034405943b5877a0ed2021c0d500850de61e08378808f0354023434787860d1a044c0d3011102160698084810f034c04343a1877e0e821d2c3bf07490e7e1df839e87470efc1d1434387860d0a1f5c40f07d5107e221841e8803110c2004423889a108a20bc44d082d10a622c84288837116420d442788ca109a217c44708790f4622983d085eb10d417a442d885e0bd2205c42d05e907fe20581fe881310240ff40c3819e030a062c0cf018910360e58444808b0354022427d8786201a107c20f089508f60ca87f6843f083c10f4229864a08f2108c2110451090610a827c8427084c120423f842608fa1fac20f07e90fde22683f6879f07fc17a83cf08191c5638a80630e2510de0ff840f081910ae031874286370c84191831b0f11100e232840285ef10dc17b43d388560f4a414c10501f508ee192823a830f034403781870111209e0a1804e904b04bc1a1482383a20e8a410c21904da094240fc0d1038a026c057481d81aa0074059481b81a2073400d80b2888b0efc1ae83a4868b047c1a2443380de20221ecc44508660f62022c13704ea011240cc805102a0e9240bc1d1074a02bc40ac45f07d310cc1f44425884a0d1a1edc0d107b5204e15580d1031601bc1edc08907b602ba408c1d10742200c1bc480f830a0344159806d01090fe622183f89013034c404440783fe021c20383dd889a0f72406c44f07bf10cc1ef480b825e0d1a402c1d101650f5e1ac880487970f2c1eb43ed88ca0fb2111c20f0445202604483db01650fd6117821e87c70fd406d43db87c611641ed444187961102403c13704ea0d1a402c1cb0749200e224845788b2115a1fac3f5082710ac20948018fde11223ffc31107111ff60ff837b0792101a218c4310165112e16882d30445101620281fe8443083c11043cf879e10d21e4c3c9089510c617a83e308b210b2056c7f501590f361e6843105e9118e23284628e831d1c15e87408ff706bc2f84315862a0e223fcc14103b204523fbc1d902c11fd61f481ff079a102a3f9c1ef036d08ee11d8419883203ea3f8c1d1077e07fc05984050fdf11641f1434587860d14212c1ff0882110c204442188ca10921fec46508410f161e283fc84ab084c12a822288a3037421dc3fb07df11441f743c7878e08f220cc3ff085610621e3c41905ee0f1c21d47ed848e087220ac45308290ff61fe80fa8fd7111c1fe443988720bda118c2270461) (q (ReplayFast.packedGroup 6 0x162408a8329040a04a4105814502c20d541d6833b05c20b4c0b581730abe158c23c81d104ea01dc1d2417383b200643fc858902320ca408a8205025204e40a2820b02c20d541d682fb06760b84169825702d6034401d8407037a0d8c0328099060a135c2ac847d0a02159c13a83c3107a148c06f8173014e06e41cb823d0d62157211ec2e704ee0a94427842c82e706f417d81b705ea1b3a0b5c4af096a11a4258861d04ea0e7c03bc34308b900ee17d82d905b605ac03b8019007604640ec807f8676051408a407782e60b442cd82dd05b60b6417d88290c2e01dc1a0833b06aa0a641b0883b03b20514101817b032a065c0c68115005201fc25784b508fe12cc250861d073e116c1e4883706d20dac15184ac80ff0d540e2823d0ad2019c03f423d86aa019c22241c5892212540e883a508be0fa40588093013606dc000417385ba0b64194817301030f3c08c407782c601dc03282d10b3605ac16e82db05b20bec414861706820cec0ec87f7047a0514101817b0332063408a80290102021403f8491092a0ef41f4845f086a0e2c1c881b9000102162b08569077a0fa422f843507160e440dc852e80ff034417d83c1056601fc2a6856309ae02141c5839b036e024c05282c304ce1542042c5630372029c29886c10d9e0714074880880ff07441de880907ca0fa41ee845f010a10d41c581b9014e0334069852100fe1302069c38b07221b0436780e90995020625784b5094e11fc24c84b309420efc06982b30c3a020422d83a3038e128c0db8093014a0b0c25482678072099a161c2e904d20b0a040c2b307920f7404480850006002404084a5095a08d4151830706d20dea30ec38b072206e4251461785ba0b6430b83cf80520f3c016461785a21bcc2cdc807102e058a0b5c295052e058a01dc16b05ba126c16c84e3003a11b40b982d109d60bec16d8341005a166c12482390ebe1e0c272803b09b2048431c80390972029404b86f48b370bec41482db05b20d040b987ab0b36058c14980630fb9166e17d82db05b20d0441481730f560a642cd417382d60b6c27882d909c60bec1a0832b09da05cc309c4070695114617d85f50c061ff4228861d03420e6a0b9c2dd02d60b6c27882d105b2138c01682fb1052053414c8297052605cc30b82470c25185e30b80630c0505ce17d824d04961ccc3e3877f08a20e740d0839b0f9105ae16e82d9005a0b4416d82fb105205ac0b18297052605cc35b8107021a1f0e38f80630e311ade3e186b70bc11f0e08285f70edb018c2f8417385f60d040168173094e1d9e37987638dfe040c39bc78904921e0a37fc73704921cf20b9c16300ca0bec1a0802d039a05cc37980210a8e1bfc3a1873d0e830af415d821d015d1bfe08186fd8f221676031877682e7153401086f282d70bec16d82d906820b7401682d110520a64148859d02d6074c22c80a702e61bf42a685630a62008404d85d48dfb1bcc01085470a4a174636083910617040c3cc4173814e12bc25a84a307221ab402a870e82d716741b0829906aa0bec16d82d906820b740af817b032a065c0c6830b096a12cc24c847f09420efc0e783a50262034c22d8461086e0f2441b817302d61d62185c29902be065c0ca859d080e0a441b0835505f60b6c16c834105ba00b416881cd0ba21bcc01085470a961bf4266830706160d3c2a445d18a9a125401080670b81167614c840706c216741aa82fb05b60b641a082dd005a1bec0e686ff0a9a15a4010832f0ace0d3c18385d103a6057c101817b032e06dc24a8093056602c4400837c8ba30b4416d856305b2153414882dd05f620a422c80a70a621b0c04d82470ba11bfe16c82db05ba1bec0e68299080e0a441b0835505f60d0401682d110520cc419685470a9615241a783070dfa074c22c80a70a4a1b041c8809b021a175a37ec15f040605ec0cb848d05661acc1c583910372149237dc4b50662129a379c6210b53018c304459d852a088c16f8362825f207c05784df012607cc411411b825e046a2cdc0570d39165e3f081530e7916562cb859b0b3a05542ca45978de616a40ad85968de7054c0a8859886430eb41b3428185020c6c190831d0f1d162e38581ad0dd100d609080348a6f018438f42fd8a6a14dc17e40f9864a03e22b6c71f00c21aea1d9c3b305aa205a244c14700a5121e0d881ad0d7910a60e681c50ad9102e20586fb0fb21f5a205c40b0fb60b0437e440b857a0aec37f42c38472102c21482c28003121c24480008b13050c08a458783be045225ec4bb097a00022b8c80306f915be2b785870ae20a242c5456f8de615bc14385888de70a0c14285728da30644047443d888210f231bc2590c6d1b0e36186d1057a0afc3e446d18f9a0b043e146c38df21bcc15d86f08d831b4436486c305761b02368c74105820afc39d46cf8d9e1db436882c10ec51b3e3b382bf05761b3a3b3c7670dad21ae362839d0d8d1d7640c875d0ec20a1c333481990d62064335486b85120a143b540cb8072032a434c14b009d219e14284e690cb07cc0dc486381760b923a8c165037207cc05246b186da0a8a02dc75100b61ac227fc4ff09b20cb428048158506205242fc1210ef104de1e18136888b0efc2224281863e217a122c2450501218622b83a490af0af43c747d9857e1f621ddc1fd07751f9e41483668fbf) (ReplayFast.packedGroup 6 0xbec0b081d300020ad41cd803b0482001c09484f10a62026c07a80db04ee0e4c2ae836d0ad504a60cb838505f605840e98001056a0e6c01d8241000e04a426f809901b60e344358533002e0db41ce852904ee1c1a094c2b50482026c13d80f481a70ad405382fb0736126c25a84a3072202a406d40818076058c03d819702c2074c15a80a700ca000404080d3096612d41ab84aa81a700ec00081d3013a0bec15a839b048206fc1048201000e034404d881f07ca0fa41e480d309e215a42ac83c10556036c1c9856b076e0da407a82770aba07e4291817f03ca07fc1bd8135060e0d3c2b340f58b161b7a06dc70f0d92041437240d387221c3c36486e5020a139c1ab84ee813b14c429783570a4d020601d816300f6065c0b081d3056a029c17d800107360b9410080070102096406980d509be14c41dc8533071a027206ac09b0e221b8c0d686ec81a70bec15a839b093612d42518391013b1fa43a7810d0c4d020615a80a705f60e6c12086c1008a019c24d84b509460e443f481050f35019e04b809b019a12f2022c7030e120aec38840178e1a0414371400180760774171800102c610bc0b0400185aa0bec16f823f0076090417181dd000e05341aa835f075a0ea4000815f00ca01ec00b8067008a02940f980a6808b0814140802d0446059436086cf0d86020403b80450946032404e84a5092e004c0fb81fb011f126425080df093901160e6809b0a4a14bc29380210556086402280b28103138c24d84e709de137c10c808080cf00ec00381dd05aa0b7c171835506be0ea41d6800102be019403d8017005a0bec11f8223048208340dc80a70d821b3c361808f0192019c271821909cd03262558219094d023e01d82d504820b7c11183a9000e0774171835506be0eb4000815f00ca01ec00b82fb047e06e405386c30d9e1b041068281005a0534047849b094601dc054c09d019a125a047c06709ce13bc26f80818556207c022c04507c9019e033809b00ef01dc08681030dc101de2ea81050b95011621183c9008a0f8c06d828b07de09e417b830105fe0dd2033c1cd0a4a14bc2938021055602cc1f283e7079201142658147029204ec238852d09ee09c4197843c808b0624075837c802f13ac2b085530a8e12bc0e682ab0042034405983e507ce0fa41e4842308820a3410c853b008a06e400b852a808b0f040f182050026134c098818903fd004e00980ee802f083409480170312134c0a38013029204ec23c80f30abe13f41388307065e103a00bc3c103fe0de40f2836902f21482000c02d05f608fc11182410406082c0bd8195032e06340ae81b9014e000427584910aa6151c257806f004216fc2e08005848e16f2000c02d0d821b3c000849b0966126423f84a109460f0409880e901d607940e182a702ea062a000c2230d86001402980030002005400b854b091a10a4292809b1025005e0108249049a120c037869c802b139c01085428003005c0008067091d000603782850002026c2e940058d9e1b0400a800508da11d423b846708d6073401080e90865001611186c30d9e1b040198017008a149c24784d1013600142c6404580de0a1424080e90b2100ce00d801d09c5005e2df85c5058216ca003c017000e0b7c17183ad0101005e0ec803b02c61fdc105819707e60452003c1d900760d8c0cc815f008a0ad4003886300fd001e0ec80071086097c08a4007819200ec0ec83630332057c170807b008a01941aa8077040a050c0a08033000e005c047403388fa0ef41f4845f10720e2c1c881b908e1001e01d807703b20d8c0cc815f00ca011405480c9028604e40a0816b04be001c12c8129040a03441708243056a09041aa80ff00660ef41f383e90796117c41c838b072206e429680a704ea034c02340338076195c15a824106aa05342ac8567078609d411e855d006608c411380f5053d00ce2808551007e1e2c01983350c61001e32b80d1056a09041aa84450ab2159c23e8501078609d411e855d000e03542a8803f006618f2003c4d708fa159c17c853f002e0c64003830d0b5905ae0a081390286034415a824106aa0be408c832904b611142ac856708fa140426b83c304ea08f42ae816b01aa14fc00b8319000e0c342c940d581aa08c20b5c50108fa154401f80330b6103562b3830701ea09f414f8033044e1542064c0a905c2011415a835503b20324194825f0b120454102812902d5032617080a9096212d41df803b095607641b1819902be01ec02282b5048201941aa81191086195c012820502720504234861d093a126406a8275047a12b406484a502e603d41514173893a11a417d838704620dc41b684a9007e12841cb803301be18ca064c49908d212c417c822b000e0c3400b83190b3e1b4406f84a08153051419c8842808b011405482e105a612ba054c1d900760d8c0cc815f00ca0d5403b82fb044601fc05d83cf005201ec25584a706520cec0648173094901160ec803b06c606640af806506aa01dc17d80a900f601142b1855905a6083c2a6807f079e00a4194833b019214fc0b9c2a904322084146842308390326007830f046901fe17d807f02310116054807703b211141de832907ce0fa408c88430796117c1e78205028604e40a2883905a611e427e855f071601140dc802f0062029c06484c080ef076417d80190232))) (q (q (ReplayFast.packedGroup 6 0xc6040830b0e99007e17d800700020d0400b802d00760b9411181d3003e05940dc82c9059a02840f181f503de07c40298031096a12ac25384b70942125c24e86fb077e073c17880cf02561d8c30886090bda18643108167048900c602981d3003e06e40f881f5040a000401d801705ca05940508093001e0d8c0cc815f00ca001c0168355039a02bc1f083ed00ce01d42b584c30a0203140178031009e11f203ac3310609019e2a784bf09f203140178031009e11d2029c1d3003e06e40f781f5040a078c000803b002e0b940b280a10592024c00783630332057c03282fb000e0d041aa84e309e2126c26e84f30972074418282f1065607b42768083069e13a41bf82a2803f074c00380010076005c172800f06aa0e2c1ca82cf036e07cc00f84f1093613cc25c883908aa118c1da401f83a6000401d801705ca0b3c0db81f1040a078c3f982cb058e0e2c00783630332057c03d82fb000e0d040168223003e019c3b184a70a9a147427c80d1039a10d401983bf0256118423a843700a605f400684cc80cf1bec086810700421c7c02d871d0e321c6c35d851d09f20d4c07083c6803f074c000803b002e0b9416781b7040a0b1c1c5800f06c606640af806505f6001c1a0802d06aa1bcc37d81cd01660fa422f801f1072153200fc32f0662007a00bc0010076003c1b1819906aa001c0a682fb03b60b8416b815f00ca02dc05d8075002e06dc0b281f5072d005e17d823f0682088c1cd80170a56137c29281d9007a1d8c30c82c10c49005e12082fb0682088c00b84f101a602a200bc2fb068208fc1208223002e02a403387630ba2151a00bc1c705f608fc120822309c613ac24184e70d9e1b043618391055a08641d080dd09c2115422d83f107fa108c20a828b04ee13a4112840b044e139417482690472098a007c001000e00ec0a682fb02c6019400781db05c20b5c05b80bb00ea05841a08241047e080c0bd8199032a06dc1cd801709e213ac24184e709be13bc26286cf0d820e4415681c706ae03ac359401785f60e6c11f82410446027405480d3002e019c22d876307ba150c2a3848d099a1b3c36082ad01d20222069c2fb047e15342b18763021a1b02054c2fb047e02040bc80a90a9a158c36086c3048e1142054c33101510276111852503b202743b18622802f0bec11f81c3002e019c3b183a301530e442a3406785f608fc08683310d82151a00bc1c3010205d41ce8178801f058c000800700760bec03d819702c208240e9800f07360b4c0168341002e13c42ac854d01520cbc00fc34b0acd005e00382fb0076058c03d819702c2074c000800f07360b4c167801f037e0804032801708be0fa41de80af00ce00840ae852480cf137c04a80cd0971005e17d8007000200ec0b1807b032e05840e9800f07360b4c1a0838b003e082421a801701a6138a00bc331065a0d2c2a4400f803e019c01d816300f6065c0b081d3037e082410080650002001c007820f0cae088c12d8563014e13ac29583bf02e611e400d881b01020fa40bc845f02fd003e00f80670076058c03d819702c2074c0df820904020004003800f037a0b4c2b180a709d6154c295817704be0334260809501ea036c435801705060e7437a4177877e01940b984790036206c1f4845f02ea05dc04a80cd098105de2e782830ba505ce068806500a600340bb80cd09a61484260813103ca05f404a81ff07d202ba007c01f0076058c03d819702c2074c0df80650002001c172802d001e05cc0ec81a500420434083854d0e460e7439241a5816605e41f4845f0349076629883310a4906960bf854d0316063608281ad0bb5062e2f985f1048e06bc2fa82cd0b9506260d481a50be105fe1ce817482f3179c08285fe82eb0e842fe81ad0c1505ce00782fb000e00041a0803b02c601ec0cb81610412138c27880d386560d2c276400f85f6001c0008341005a007c01d816300f6065c0b081d30412034c27184e709be020400e846d00a6003c270821902d71f443c181ad0f41034e17d800700020d04016803b05ca007c0b1807b032e05840e981bf041208040698525004218242f681770b8e05b428d40d380ca020400d802108ea15340278053001e0efc069809302bb025406684be81a70be417d82fd01a202bc01e83eb01460b2401c82110a820a8413585448103189430481ad0bf5007e033803b02c601ec0cb816103a606fc10482010002001c17d849b095e12d425584a305a6083c1df802d0682129c37d80a9003e00f416482cd0101007e049801e8153083c16382cb01031d8c31186110506188201ec0770d89007e253807b007a0324252801f0ec618940d78608807b1f440d787a0803f08dc2538013093204c40668497019e07a401e800f02ee11a42508271003e05f4127841f081100f624b8053046611a401e801f024a16bc018849c80cf00ec0b1807b032e05840e982010002001c17d82b504820b941cd80a7010220bc42e825b0d821b0c033849b0956128c054815c80cf00ec15a824105f6065c0b081d300020e6c42e86c1000e058c417832904020194069812909be019c0aec04505061b7c08185d28253026c06a828301e9034e2ac8527103e0e4410e40818076058c03d819702c2074c15a80a705f600041cd8201000e0204069812909ce1564293809b0722036a094c197070a) (ReplayFast.packedGroup 6 0x1f0c00d801f05f6003c01882f503a6000401d836303320b4c1cb81f5041a06f400b8007009e01dc2f0825f004e012c3a1814b027a01d4317407780c6013c00d801f05f6003c01882f503a6000401d836303320b4c1cb81f5041a005c00385db04be009c025872d029604f43168075824213fa027c01f037a1c5200dc03b002e000400783630332007c17d803105ea074c0af82d3072e07d410681b7005e06f4003804f020e040c38a809300ca006c215872c809f01941b1804f0f85019e031871e809f016c049810d0dfa006e17d839706aa0cf40a5813f02920c9c1b7808f00360c1423e4031805e007c1698017009e019c03a8031018a020c04f8391095e01dc04a80d3098101de00f82d3007601d4041809f0722154c00b84af00ce013c053802f037a003c1aa80f500ee0ca412d8305050a1b6c08186be80ef006403b409f8106005c00f82d3005e013c03380750062031400c80a7037a14ac251809f0186095c03bc03d00ee041c35d40c38d82040c07b409f8a56025c25e81fd0199020e00b801f05a600bc027806700ea00c406280a7037a0bec04180c30a56128c00d809708e212f441a809f0072040c10986c0818700bc00b801f05a6013c05380670106030c02f877c818b029c25b85650a66026c1c88082806301d400b801f05a6013c018838f071a14aa018c02f00ea073c1df8067002e007c169804f014e06f4000803b001e0d8c0cc8355000e0e842308083006214ac251801b012e11c425e809f020e040c36082570e99027e17d8795057a032c109878e806300641b182fb03d6030c02d857d0e4a0424086809f086e00c425780e7067a006c269847906221f7a061c10303561cc203ac067002e007c169804f014e00bc00084b50a62158c04d80750ad60e4c041c6e502061b2203ac0010076156400f82d30ac6005c02780a7037a14c425a809b01ea09dc2ae800f0d620d8a033c017003e0b4c02780a7037a000401d800f06c6019c25a85590a62158c04d80f500ea09dc1c9855d0d6215aa033c017003e0b4c027803b0106019c293855301360e4403a4083802e007c169804f014e00bc0de84a3095e0e4403a80c504be0964360808310ae1e52041c1ab020a1efa03ac017003e0b4c02780a7005e036c12f85d680cf00bc0e7801f05a6000401d800f06c6066403380dd00ea057c10080e107220e3c260856503d202541db80b106da0dbc1f0855b0a420fb4177808301850386000803b001e0d8c0cc806701ba01d40af8201005e073c00b801f05a6013c29584bb071a0bac04b853301620edc1f0836906da0dbc21085290a3609dc04182a5053901d600b801f05a6013c053802f037a003c1aa800700ca1114194832d01c214ac25d809700ea18dc360810501ef1b7415d86de81c30e442af84c1012a01d4067c0cf004d0376033801f05a603741c8838f01a6159206ec017003e0b4c027852b071a14cc069c1fd0771028e05187fa80cf00bc0e7800f06aa20e422f83e900cd031605485fe805f007c16981bd002e0004003803b09e2139c0178007000213c400b849b03a2007c16984eb0076003c1b1819906aa0bec1c582f5072e20e40e981f508be057c0db83e900ca04bc052402f805e137c027c1d30ea100be275849b0342026c1c880a704f61c2a00fc0170002001c01d82fb04460b941a0801f005e138c278849b09be013c00e846d018a0cac27680cf82960d2a062c0c502d6092406787770f321e240d782cd0dc1033e06787bf0f5606c416686ea819f06b40d5870f059a1f8a062c2cb059e0314063873703561bd41248700818f1e8412487aa818b0934125877f0f3a06ac378404f800e000401784f1002e126c0e8801f09be00ec27384e305f60d0401682e50446003c1b18355009e0e2c41c845f07d202cc032806f107e120a027c1d10102013c0548093059a02c41f4845f074206b441840a9814618340d585d6814706c40d685cc809f062c2ff402f803e0bec00380010682005c016803b05ca088c01784b50a9a14c4010804f01420b34165807502f206c40c540a180f604142f982470be901ee2ee82470bbd01d603b85c8809f020403d82cf007900be00f82fb000e00041a08017005a00ec007835500ea129c2a18525005e013c0408031014206b4081872c81431ddc0d7806b0609013e017801f00ea149400b84a7007600040078355000e00b417d8341009e073c1df8363065a15240508033021a041c23a87190e4a052c43481af069e1aec1bf80a3018e0eda050c52502f2063429281790312129c068805b0bb217c408581af00ee02c405183e9108207fc1b781670a3900be00f80750a4a005c253803b0002003c1aa8007005a0bec1a082e5009e073c1c582c7059e20e422a845f08060fa4017832d0a92027405980650c25027608681070ad900be01e8095097e20d4017807b006611d401b84f901ee04ac0f3812280f718240d585fa80eb0bec00380010682005c016803b05ca088c1988075058e0b2c3b34075801e0d540e78331074a117c1f4803b0002005c003802d05f60d04172801f0446014c03a80810ec60b3401e81af03621dda027c1cf05f60e640278331074a117c1f4805300f612dc2998021010101ee0e7838f00eb128c293802100cf01ac05940538062189401084a2809f14942a7838f006205e408681070e49)) (q (ReplayFast.packedGroup 6 0x161441283a480eb0efc00080d103a2101422b87ef074a10d4058815b03621412017c0a70002145c25a85310ac607240a880d1013615dc3fa80b08057029c17d839b000200ac28b84b50a62158c0e4809b015a15ec0d685768057029c00083bf0886127c25184af03960e441d18461086e16140d58578803f000403e801f005600bc286805582a61a32025c1e3088500ee3f981b70a3e07c406f84fa805f00ac00f800100fa00bc34580310d060a0c343824105920b1c0b28691037614c41ae85048063096c111402f8056007c000807d06ce003c0a98517093e13240e8835701ce03a428a802f0a06064c28782a500be00041ed8303090900be07380e501a207441df816903fe0fa402f80ae8057007c000815b093e01ac286401f801e000400f802b0992126403984d08057000407280e7005600bc28b80730ab100be0688001077e07441d28461086e078c08f802f00ae0d9c17d87bd024e009c419402f89ea01cc27d402b81ce03940008367093e12d425580d7039605441df840d0936160c230843703c6047c24e80278272049a00fc00100fa0d9c00785730d561a3c2ba801701ca039c0748599003e127c25a84ab01ae053c206849b08c210dc0f1811f0346127425184250272075408a825f10a5007e000836701d2039c07285750d1e1aac2b9801f0a2e156406b814f09e2009c05783e507d20f740ff818703c605a408f81a3092a148c2808531032204e40ea81110229009e04981ab0a6207540db87f303e2148c06f8500803f017c182401789ae126403b8445012606ac00c8103099613140ea81b7040a0452007c001002e132426b8499001e1344039835d0061003e00080170992135c0e5849905f620a416c82d1099a134c00783a508be0fa400f81510eb61d5414a82910ea61d5c12482bd0161007e00080170992135c0e5800f074a117c1f482d109a6126403b805f103e00bc332400f85a20b640ad802b02a6007c365800f004d005e00080170076056c28b849f00ea0154025407580ca0004286835700de145441f84848097000428b82fb05b20b44288808300ea0b4416c8001093e075403f801900960294027886481070bec016834109b6040c2f6404f8002142428b81d1071606cc18b843509b6117c03f83e9003202c201dc01700020bec01d804f05b20b4404181510eb61b2c3ac8365014e02941a0833b03aa07cc0a2820d07060d32041c00105f6145c24f851103a20e9422f83e90162006408184db00fe075403ac39b0a0a029c1c886d6809f019400083670ede1b543ad81510a1a01340de825b0eb90136000836704460b94164875c8077005c0328001012600ec0a881ab093e1414055816500960d9c286876f0bde097c32b82e5058e1d72025c16505f60b64168839703ea06dc0ea802d068217b201dc06500020bec3ad836706ca0a4441482d10eae1d5415e84af0a2201b441f8490802f000400b802b0062017c3ad82990cc900c61b3807d0ce100be16882fb105200ac14c829705261d843b58765057a12bc2b1885b088900ae000802b0eb219bc03e829300c61da2015c00105f600ac1a0801b0cca01f4332829300c21d5a00dc0ff000206ac0a9801b0a0a0064003401780020bec00b801f004e0464015807f03aa00bc168839b014e1b5c36581ad02a61412017c355000201f411182e50c82199433382c902a62064286402b86aa000416c81bd04b601f43ae866502a61432013c00105f6009c08184db09e2054c1ae875909ce0b641a0402780020bec2f685b706820b6403e401f8002006400f86d30eb219bc05a801b05b2111a00fc0190002097c01680ff00361b2c33280b50526114c3ab401b8002054c28b849f03a202cc1f4845f086a06b419180fb07f60fbc35a401785f6006c00b825f005a03fc089801f00560cea00fc00105f6007c33886410cca0d9c1b28295052209fc41482d10cce19ac33480a5014e0d4c19281f3034203ec10683ff0fd60e0c2098439043619b200fc00100fa0a64149844d0ed5006e000866f0ede0a6403e401780020bec00d86710c820d9c16c82d1002d006e00082fb00fa0a6416c82d10daa005e1a0800f814e001e0ea807e80030bec01d80070002003c1aa83630332005c00f81bd05a600bc01882f5072e074c0fa815f036e083403280930036013c03a8105004e0cf412f8349029201dc02585e90bd5012e07586070c3d009e027802f00ea041400d8017003e0b4c17d800f00620bd40e98001072e07d401d8363033208340de8007009616a40038017003e06f417d800f00620bd40e9800100760d8c0cc82d3072e07d4106801b009e01d40178105009606dc049815f00ca0d540138147009a01dc04180630eb1020e07480630b4d01de26b83050931012e3b48621004e012c09e8147009a18ec2d5812101d2131a03ac04f0036007c17d800f00620bd40e9800100760d8c0cc82d3072e07d4106802f037a005c003805b00ee17dc12f80270f22052c0a3804d00ea03a42d1407785f60004003807701060cf42ce40838036007c17d800f00620bd40e9800100760d8c0cc82d3072e07d41068017000e052c013876c80ef006c3b6805b009e00ec00b8001001e0d8c0cc801f05f600c417a81d305a60e5c0fa820d005e001c013814b028e013403a80e900c6168203ac4d7065a1352027c01f037a) (ReplayFast.packedGroup 6 0xabc0154041800e002c04a807105a212bc16c8001093e12d40e5804102920bec07880f3069e080c0bd818f033a066c00183410c3a1284259836500f211fc03f83a306b20acc014804908b6049418483c907ba12741b98087024205c43ad4071896a0524000849f06ce12ac3ff840d0966116c0c282ab07ba00ac18380f101e6066c001847f00e2022204ac00700160104000849f05aa0b6c16f809900fa00b424d809502061d4405380a9094501060a48001093e081c078830706220c4c25984a5055e00ac25a82db07620ebc020402b830a0f5c1ac85708017000424f800705f6002c25a802b06760cf416c81bd05a6095c12f814106ce12ac257811506ba07541cd80a7094601141c881ab0f8100ae000849f001612d40e584b1000e0bec021882905b20b44253802b095e09bc1008209040e03bc07883f5060e027c21f845707460e941c881530946031c0ea8036813f103c093849c80870d9c020c07d011d00ae000849f001612d40e584b1000e00ac03c807d0532066c16884af00821d4425183910f7e054c3f44041894e09bc25a82fb07160e6c1cb83a303ea010422e402b8962129c1378001093e002c25a81cb000e0bec047835506ce0d941d282d1033a1174015839b072e07d4020c20d027610f424e402b85a20bec4148751014e00bc00f400b8002127c00382fb05aa0b6c16f8241047e12bc03e84ab04460254005808f075e1d4405386c3003e054414287b280170b6c16f8223000201f416a84af05f608fc120849f01c60ec41d6833f0ea203fc0a080a7022a1b0c01480c901b2010425283f100220f440058594800f000417d800705aa0b6c16f8241047e01f4111800f093e12ac24c84a7095e025406b8181093607843a880a709461b3c0e080e501d600ac04c84b1078604dc02184690882050c2048117075a15ba04cc1e1066e01d60a28116808709bc1a3402b834601d2007c2db05be088c000807d05aa0904021850d001e0824105802b07520eac04b806f011a121204bc69510961a92015c2d50002144416d850d05be088c03e82fb047e09043a880a70a0a1b0c04d802a8087000416d807d05aa025402181d70ea1010e00082db00fa025416a80a7008502561d483ab011f023c0a8884c811f1a2c0a986aa80870b6c16f822305f60b5411f824100860eb4027808303760204293852b008a191c141864a81071a440a986ae810306ec29582c1057e1a6a027c15102b601cc3d787c10dda0b042a94043803e054403987bf0dd600d60d88526803f193434e86ad058206ec295400f85b60b7c111800100fa0bec16a823f04821434288800f014e141404d801f0d8600ae2c58129050a0eb4326401f87520eac38686f505121932007c00105b6143403e82d504820b7c0eb875107520eac08b802d09b6040c2e08623050e1882003c00105f6003c00f882905b20b4401581a1000e145c24f84c90a1214440e880d101ca039c074804f010205943a88093014a07540608341005a136c14081030c3202c411c83e7006a142c1e580430b5e00e423740818002145c1df82fb07160e5c1d181f508c210dc08f812709e9013e000849f040a08243a88017836e024c02740078056007c16882d905f6003c00380e501ce03ac06b8017068213c424d84e3077e072c068808303ea02041048751036e0e2c04983a308be11841f484370162047c00e84d9027a11b2041c4eb09e20bec2798397071a05943df809302a2054c1824081839607d41a5812709da13641378344802f0bec0ea807f0ea20064014838b072e050c0fa8117041a06dc19d8093014a005c0a88153029e0204058844507ca0f241a683bb06d20e041bb856881030bec19d84b50746116c1e4834d07760da41c083770965005e00b84b5077e072c1d18457024e127408f857f0809005e06881c901620fa43f7845f086a049c280811f0b021012003c2fb09ae12640e58017000e00dc0ea875107160e5c1d181f508be06dc1f48093016100de17d8341005a1822003c0190206001c262402b803e0b44007800105f60e6c053802b0992135c24c84cb09a6026c1c886ef002f05440a9801680570b4405382fb07360b6400080e501ce00ac1a0802d006e035c278849b09be13ac04a809b0722054437740378a0a136c08180808057039c07282d1000200ac01b8517093e14140e8808f0346020a01bc02b05b20b4407280e7014e0bec1cd8829012a14c4251852b0a4a072c01b8153012e191437386ef05260aec37440978132128a01bc0d1077e0e94222830508c2006400e8097086e11c425e811f104e00dc27b409585a2029c17d839b0382020c0a981ab035a1c4414c86508107029c17d839b00ea020c1df808f095e0e441d185851049023e1df80d1080a115c3f78435036202ba041c4b50ac6034404d881f0aee1fd2015c2d905a20394073802b014e0bec1cd88290002020c28b84b50a62158c0a8815b01361b9c37780d505760a44374408381ce039416880a700020efc01780d103a2020c282851101360e4421a86ef08c2068c21b4083877e039c072815102b60e942308437023e01d401384f680eb069c0d486ee805f0b4405382fb1052000424f84a3095e05440ad83910f621bbc3e082bd05221ee2015c2fb073600040f1820100fe0064015802f077e01d424f84a3095e072c0a8815b0722)))) (q (q (ReplayFast.packedGroup 6 0x127c006801709b60d0401680210bf50036288849f0a2e0bec282839b014e026c1c886e480171e5c0058793037a003c12082dd0019003e3bd8001058e0b240b2879b0dc606bc282400d8002127c17d82db05a20d0428880170a0a0e6c05380d480171e5c00082fb001620a416c82db05ba0b443c68341093e144415d801707361e6a005c0010a1a00c44248784800f000417d800705ba0b8416b82e306ce088c120823f00160cec1a081450b0e006405d8023017200342868511001e004c00d82850d3e0af4327401b8f8e0af437b40138f6e015c353400f800e0b8400082dd05ae0b8c1b382fb00160d0419d81450b0e006405d802301720034284846f04e2088c120850d0eba145c1ab85150ffe132407280e901d6011c1ea841b10420944283828305120c3c351400d85f608fc1208223001a056c0a986870d061a1432282bd0506154a006c2fb047e09040078011001a1edc0a886a6801b0af400640118c9e0544376400f8d3e05443d7400d8ac6154c2a3847903960e94138845d083e094414280630d1d002e00382e105f60b5c11f82dd0482088c00082e306ce002c04780b70176046400d81530b2e1f94311870d02060af4275400b800e0b8417d82d7047e0b74120822300020b8c1b3850d0a22002c006809710962112006c00705ae0b7412080010176046426d81030de5002e3e587cf0f8a0a1c15e8695016e1bd2003c001000e002c0078013001a00dc03e850d0086050408c81170cae081c0ea80ef00820b4c2848029008a0044242850700de086434a40438002004c01b850d00fa002c0078367001a145c00384db0206010c0de804f0fca188c35582850cae1f3a027c50d06ae145418a8221012e0a2414387ca8087088c01686110c460a242e04037801a002c00780010026145c0e882d905a21444020801709b6040c01b804307d2117c21a838b071a1d4428c82010771010e02f80b08083144428b82fb0a0a0e6c053809b07221c3a006c0130016003c17d800d05b20b441a08041002f0bec0ea8751072e07d400b40418002004c005800f05f6003416885110a2e0744282839b014e026c1c883a30dde117c1f48057015d0036005800f0002004c28b800705f60d9c018850d001a050402181150082081c078804f067614243ff83130a2a141c1ab82190fa5013e00081bd05a6095c00f4043800214341b3851705f6006412f833b008a1ffc021400d8002004c286800b001e0d9c28b800705f60cf426d800d0ffe040c021c4850a2a01bc1ab844480830504015400d8002004c003807d1056141c0cd8091001a11bc13980030a1a002c00783670a2e074417d833d09b61ffc08181010a2a011c1ab886107a900ae0ea8114803f144417d85050736029c09486c28027002c007800700020bec009801f06760cf416c82d304be095c0a0811506ce0754020839b014e013a00fc001005601e4005800f000e0bec021808f10520b64168829500aa00b40a0811703aa11640538069003d015600d815100a900ae009800b001e001c00082fb005601b41b38299052a20a416c833b008a015634a869d00aa1702036c02b0026002c007800700020bec0208043011e20a416c8297008a006c0a985970f9e188c02ac10304920992022c19b005a00a40a0800d01dd010600082fb06760cf416c81bd05a6097c12b8141022a01f40ea839b014e020c0dd80810a62149c295835d008900ae003819b00ca023200dc6090206031c13240138016003c0038001029200ac00d819b002603bc078853f001a0c1c188847d0ad20d9413982af008205440ad80730ab20b642a68029003a182a020c18508fa0724020837d08921fbc059881d103600642a684f106720462020c3c108fa072417d815306b6156441482d905a215340148563003a16ec301843105260adc302401b8016003c0158007029207240008079092a060c036804101de03c40018307062215a41b282b3011e0f6c044880907be040c22784f106fa0ce400d868c8083002c015800f092a01b40c1800100f2001c0c7819d0a4615a41b282b300821a3c338816d02de203c4068378808301b402a402b800e0524005800f00020bec015830701e20d3c1018207033a066c1b2807900e2021c1ac835d0aae0b64168834100820212043c445060a1a3c00c8103012606ac08a81b709bd01c617d815b00da01cc24782d905a20d040e28041803201fa015c0070292002c0078001005603c40ce819b06ca01e4020815102b61eea020c6a902a61a22015c3bf000e052400581c9001e0004188831306ca00ac29e804100e2116c22e845f07ba107c1f480870a960b640218557067201cc27781030165021e1f481c901a209b41e68087049e02c441082b90aae0b442b040878032007423d8489000600342498183100901c60e482fb081a10d41d285570716054c41482d905a2087c2a58561072214bc3a881d50682031c01b404180160724007800701c60bcc15482b10aae124c16882d9033615842a580ef0006003423d801d008210d41d2838b0722054c2978037009307543a84041803a117422f83cb083e0fa4023824f016204cc192809b07b100ae0e483d706b200ac22f82af05660aac1f4848b0a72066c16c80ef0a6a00340148473003a20740a8860a8017001c000849f0016025425a8041060e0c4418984b3094a) (q (ReplayFast.packedGroup 6 0x1a7c11f82c5006f018c3534035800218aa002c007020a004c0a881530652000417d811904ca0014278832b09da00dc01a822306ce00fc12687c700721a5a01fc00105f6186c2e18039847e0b5c03e40358652099417d88290072085c12680350532186a01cc32902320b7424d82fb1052099401c803308da052c21d834f07ea00d414c87c68073186c307829b0b7d00de003832902320414132801302a20014278814f02a600040178247006e0b4416e84eb093602cc1f4845f10720e2c0d6838d09be13cc0fa83b8806f088c1b38614800b001c00082fb05aa0b6c171823f044601f401a802f000900d62df824d0d25004e003832900020bec0098039006a0b7c16a82db05c6008c11f807d02321dcc3428105006d00e600980070652000401c82df05c20b6402483670a1a01f408284db0232096412e879d0d0a0a243d740398026001c194800105f600e416a8023047e04643b9810509b500e600085090026001c194851706560cc428984db028a046408b81df03aa127c02082d1041e0d9c286807d00d61a14341868f00720b141ce82830f71004e00383290002004c01f80490a12011c12584db0be20cc40118516809300040de82df05c20b643ba83670a1a01f43bd82870ce500fe00980070652000408284db0232011c12182d3037a0b7c17082d9004a097402083670a1a01f40d081d50eba08ec08b8261027200fc27a885f0c69011e19481190002142401182470a2e0cac2898145022e077c0ea804105a2083c1b3850d00fa1a0c3d28287073a1e7c16387a68083141424f851705f61444053839b01360e443774013800e0ca40208013005e17c408282650c02088c14a82970c16056c2dd402f8652043412582648027010400383290046004c02382dd005a00a40a1811703aa01a4017404585820112017c2fb05a20e6c16e802f0969008e171802d0052078401140478082088c003800100260d9c0ad87a5048e150c14280730f6e129c16b8240808300040de82df05b2004c1b3815b00b21eda01bc4e700e6126a01ac01302b6001c1948001006a0b640de83670f6e1dec3d7810504a609643d2811910cd00d6009815b000e0ca400082fb006e0104014802d0286045c0ea803506ce0a443f382d10f521dcc1cd80a70f621b9c15f8045836214aa01ac15b00ca0bec3bd87af1052095401c823f0f4a1f0416282cd0f6e004414280348083000417d82dd05ae0d9c11f87ae806f004c0ad80070652000417d803706ce0a543f387730f3a180c082824d04c900de003832905f61dec3d7860b020a20a41328223049a1e92009c00700020bec0098367006e01f405d80bd05c20b5c03f8223047e0104300879d049a180a020c54d0a86138c1ae81050ef500de000801306ce001c19486730d1e041401b839d06ba020c27381190cae1a0c01c86850082091c169854280730bec12c82cb047d00de00083670d1e0ca42ac84f10232195c34182830d0e06f4120854d058a091c3424013800e0ca417d827f10520b641688013063600dc339868500861a0c14780390d0e0e7415d85628087041412387ed0a9a151c2088391078900de1c582d105ba0b6417d8829000e0a6414b8293006e0e742a6856300861dcc3d48105057e13c43738049014d010e12382bb0f3d00de3d287af0f6e091c15d854680270bec4148013006e1ebc14c8684806f00e4168827f000e0bec18e804105321dec3d280370f81010618e82fb0ce61a443418037820a00da01cc295052e1a3a009c2d105b20bec414827f000e0d540ac81570ef2041418f80130cca1a14041839b034203ec1ff83fb0fd6104c1f787f10b2a1fb4341828f07ea1a1c34483510665004e0038779063e041416882dd05b20bec414827f052e0a4c00987b90f521e7c01bc39b034218a2009c0130f5900ae01480238286045a009c7a3063e041412380610fda03f425384110786034405787eb07d203ec08d80f8800f000417d800700b6002c009882905b20b6c16e82d10046019414c8297052601e401b81530eee1dcc3b8877506760d040a28041057a0aec36c877d014e02940da802b0336022c01480510b4200e407484cf04721332020c2fb06820cec0a2815702a6016c25785630a8e0d6412485610be21ffc0cf811309a60834072804a806f01943c687850f2600dc3cd82bb0a8e0924021403785f61e5c1a0833b028a019402d839b072e075401581f5008a08340db808b0126169407480768047004c16882dd05b60b6417d8829000e002c02d800100460cec1a08145006e05440a9867f0cee0d941488679008201fc00c8043057a0aec3218681014e06d40ce838300ee03ac33d4043895e11142b1404183aa029c0308642806f004c003800b0ce6056c3bd829100b21dd2009c0070016004c01180310cfe1dec0ad8672806300041904023908e1dda009c0070016000417d807d017602f417082e300fe0d9c1a0877702a61e5a005c00105f6004c005807d017602f417082d705c601fc2848223047e0d0439b85fa80170004009850d0046002c1b383ad07520b7c1d7867d0766088c3c882850f05008e00080130a1a008c1208811058e0b240b2850500620a243218681035e19ca018c7710f0e06bc36d40238002004c286801b00621e44143867c803720543c082870ce9004e00082fb05b20b6c16e82d10a12) (ReplayFast.packedGroup 6 0x72c1df8019001a0bec0ea800f06761ffc26881810076024c16780b103720fa40f181f103fe047427d40278016001438981550ca50076006800b000a090416482c702ca00ac298835d0a4d0056000801100fa00fc1b3800b000a0bec01782d3041e007c2ac84ab0a86005401a83bf03960d64068801d00fe0cec2ab84770402081c0ea87ff08760e2429384d100060c1c0c0802709f6079c09683f8805f0034000801100fa0d9c005800505ca004c01785590956072c01a832904ae00dc32e87410cb500de034800a806b0004008807d007e003400580050232139c01b810702aa1cb2017c00b000a0d7400f84b504b601cc08c803709e1004e2b1835d0aa50046006800106ce002c00282fb05c20b5c111823f0482004439a87270e721ccc0aa8659006a02dc05e85dd0d7e01fc0d582bd0682151c20c86fe80230b5c12082e1044600041b380050022004c01c801f0a86154c124802f008300fc2f2402f85f60b5c170823f000a02fc05c802e807f002c00285b502aa176a01cc01105ae090417d82e1000a00d405b80bd00fe0d043a180610d89004e17d82d705c208fc000836700160014394873f0e7a055419d83410cb6051401a858680230b5c12082fb05c208fc111800106ce002c00280110e521cfc39d81550506196c2a18035049a01ea008c2d704820b84111800106ce002c00282470a9a151c2a1835d003e1d1405b82bd0d8d003600083670016001438c872302aa195403e80b705ae1aec12085368017001400082fb0072004c005800d05c20b5c16e8509044608fc38d82470e39003601c80130002001400683670a1a01f43918655050e00fc38f88110e35003601c801300020b44008800c807f00e40098005000209fc14483670e4500e6002800105f60b7c16a82db05c6088c11f85110482143403e801f07520ebc00bc6c10ea2029a009c00500020bec00983670a1a005c17082d7044608fc2888241003e02dc05e802f874e1b0200bc001002614341b3800500fa005c0178039041e0b1c00f40398026005c017838b000201f424f850d06ce145c002824105ca007c12d825d0232136c01b806f090a00140008303011a140c0bd819f0a2a0d5c155844b0e2e05bc39740378cbe041c2da402f800201f428683670a2e00140b2802f04820b943a8801f040e096c01b86630e9e0a1c3a34037800201f424f850d000a0234242806f0cc20e7432f402f800a083c164801e802f0004009807d0a1a0d9c0028505002e083c00f82c7059200ae243801a803f0bb439a87450512197200dc73110aa1b2200bc0010a0a127c28b800505f61444053839b01360e443644013800a000417d82d105ba00442828041014e0e6c0d581ad0d91004600082dd093e0b64168851705f6004419480170681004600082dd093e0b642848005001e136c01683310042178a007c11903aa00aa003c2fb014e0e6c360400580020bec003832900260014008800f020a136c08c801b05a20b6416e88290a1200a40a1811703aa1414053839b035606b438282470df20a5c02b86508037001c194800500020044007810509b6046400c851706ce143401a86570036142416981bd05c2009412c875d093e11bc0e8801f03aa045c1028139028a06dc27a8513012604841e9401b800e0ca400280010022003c08284db0232195c01a850d06ce006428b801304860cac2898145069e045c18381bf03be075424f8505035606b405883e507d2105c22f883906ae14543ff830f0992141c10c82a904da08b4074804d0d99004600280070652000417d82df05aa0b6c0118509047e088c08c84db021a0282007c05b000a004c00383290002145c0078509037a0b8416c83670a1a01f402183570036145412e8221062a046426484db01d603a408685f9045e163a007c001000a145c003832906560cc428984db028a0d3c08c811703be075400682d1041e0d9c28680350022212410c8507061e14541ab800f0f2500463c2839d00360b1c3c340058026001c0008153000a00dc01c8011007e011c1b38035005e17f2023c03f000a004c0a982990526010e0318792807f00e4002801302a2000433f83670522018c33c4039806e00140098151000e0ca400082df05b60b8c011807d005e16e201bc0050026054400082fb006e0b7c16a82db05c608fc03e8676806f0014009815102a6000417d8011006e20a411f836705ae01f433f4037800219dc42c878c80230014009800105c20b6403e83670cfd0016009815102a6000400281bd05be0b8416c807d06ce00da002c007020a004c0a88153065200040028023007200fc1118367006a1a5c1238043056a08a40d581ad00220b3c0414043800e004c0a98329004600041b3822302a200d434b824705ca09042a380b90d4e0af4008403f8072001c19480050046006418f801302a2053c0a982fb04fe0b4416e802d0052050c08b81d5073600fc12380430a9a2144253403f85ba0b4405382370026054401f829505320a4434c80810c8d00fe16e82d1014e08dc009815102a600fc14b828f0d5e0204008403f8faa011437b4039800e0ca40028023002605440a982fb00720b4416e8829005a00a40a1811703aa029c1cd803f05ba0b4405382fb10520a64148864901021a8201fc05f0e0500e60038329000a008c009815102a6000417d8367006a))) (q (q (ReplayFast.packedGroup 5 0xbec001882905b2001408384e3049a092c399400f80060b64003800905ba00b400285db001e179414c880a801f001400182d905ba001c004802d0bb600fc14980630bc1003600182d905ba001c004802d000a0a5414b8040800f000c16d82d1000a0bec1cd8007001a003c009804505821c6442a852a8027000c168881705260bec414800b000a0046394865b02aa1cfa007c00305a2001c40b829305f60b6c1cd800b000a1cc433181550e9d003600182d1000e205c14982dd014e002c00286bd0d8e055431f400985f6000c41482dd05b60b64168800b001e07543a8832900fe0e2c1cb8019005207d40db8093014a0024133800d095212d4253823905d2072c213400d8012000c16d82d90016072405883e707d2107c22f84350a9a154411c8269049d002600182dd05b60b440058563095e072c416400785f6000c41482dd05b60b4400280a70736001c295802b00361c640d786ba8007001400082fb00060b7c16a82e3044608fc120807d0012007c2a9800d09ce078400b83ab00460462006c00305be0014111800105c601f416a82410012007c2a184ab01fe008401680408013000c16a824105f60b7c11f822305c600141d48031075e008c3a88119014e1b04257854709d614ac01080a1007a028c02940038002004403e8367000a000c33080570e5d000e000801100fa0d9c0058005003a005400c8657003e156425581cb005e0b940098259000e00d404980b107ce1004006875103aa139c0018555065a04d4087400380020d9c002801d002201f400a8657003e002c2ac83590aae00bc00982e504b2001c0068751040e0e2418381d509ce072c2558019006a024c05883e507ee1ffc18784d10a72060409880ed00060024048848e801b002c002801d0002004403e8367002a195c00f8559039612ac00c8035012602c41f4845f005e004c1728259000e097c013800d071606cc1d180250aaa01d4067402580320cb42738025022e11dc09c83d3024213ea01ac005003a0044005802f002600541728259000e097c000807d06ce195c00f855905f61b041cb81f5036e08240ea84e7069615541968748805f0004008807d000a00741b380150cae007c005800d005e149c01a80370e56018435e403782aa06ac31f4035800a0074000801100fa0d9c00a8657003e00bc29382d30a86003400582cf059a00d401b8155035a198a01bc7290e5a091c39340358016001400e8001002201f41b380150cae007c2ac81cb0956006404980b107d2117c0178527001a0ca421a81ad08ca1caa017c01d002a0044169802d000201f4013800506ce195c00f800b0ab20d642ab84ab01a2) (ReplayFast.packedGroup 3 0x241a082dd005a20a40058005094e126c37d872d0bc61bfc14a82970e96055432f400185f6000c16d82d9000e00241a082dd005a20a400580050002003c019801500221c6438e87210e46092c1ac8155073a099423a854b0caa1c941968079052615240cf809d029606d2008c015001e0bec00182db05b2001c004834100160014008872d0e96055432f829308550046003800905f6000c41482d900160014083801309c60a5c1258010802b003c17d800305b60b6400380090682001414a80150e32004c396401580060a44002806700060a64007829505f60b6c16c800700120d04002801300ae197a009c0070012)) (q (ReplayFast.packedGroup 1 0x1602e87b48007018c35c400185f6001400182d905b60b744148007001200b41a0800b0002153427880210bc6003403d400b85f6000c16d82d9000e) (ReplayFast.packedGroup 0 0x100060014000c0010429)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16696 : (runProg 6 (evenMask 217) (s16696,get4 s16696 0) p16696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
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
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h55 h66 h67 h69 h75 h82 h83 h85 h89 h110 h111 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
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
  have good : Claims4 f s16696 := ⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R u96 Z1643 96),Z3531,(R Z6982 u89 89)⟩,⟨Z522,Z2138,Z4058,(R Z7237 u85 85)⟩,⟨Z1096,(R u49 Z2590 49),Z4414,Z7463⟩,⟨(R u32 Z1424 32),Z3087,(R (R (R Z6519 u55 55) u89 89) u119 119),(R Z7645 u85 85)⟩⟩,⟨⟨Z267,(R (R Z1762 u66 66) u114 114),Z3680,Z7017⟩,⟨Z660,(R (R (R Z2237 u75 75) u108 108) u111 111),Z4142,Z7271⟩,⟨Z1160,(R u49 Z2698 49),Z4494,(R (R Z7507 u82 82) u85 85)⟩,⟨Z1466,(R Z3181 u46 46),(R (R Z6818 u85 85) u89 89),(R Z7692 u89 89)⟩⟩,⟨⟨Z353,(R Z1923 u69 69),Z3829,(R Z7189 u83 83)⟩,⟨Z724,Z2315,Z4234,(R Z7403 u82 82)⟩,⟨(R u96 Z1238 96),(R Z2785 u114 114),Z4590,(R Z7545 u82 82)⟩,⟨(R u32 Z1520 32),(R u48 (R u32 Z3283 32) 48),Z6912,(R Z7731 u89 89)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z1977,Z3879,(R Z7212 u82 82)⟩,⟨Z954,(R u112 (R u110 Z2389 110) 112),Z4330,(R Z7429 u85 85)⟩,⟨(R (R Z1355 u82 82) u89 89),Z2988,Z4698,(R Z7594 u83 83)⟩,⟨(R u96 Z1560 96),Z3451,(R Z6952 u82 82),Z7809⟩⟩⟩,⟨⟨⟨Z161,(R u96 Z1649 96),Z3617,(R Z6987 u89 89)⟩,⟨Z591,Z2156,Z4080,(R Z7242 u89 89)⟩,⟨Z1107,Z2638,Z4434,Z7471⟩,⟨(R u32 Z1431 32),(R (R Z3104 u108 108) u128 128),Z6557,(R Z7662 u85 85)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1814 u67 67),Z3735,(R Z7042 u89 89)⟩,⟨Z671,(R u48 Z2253 48),Z4158,Z7280⟩,⟨Z1201,Z2734,Z4530,(R (R Z7514 u82 82) u89 89)⟩,⟨Z1481,(R u110 Z3190 110),(R Z6836 u89 89),(R Z7705 u89 89)⟩⟩,⟨⟨Z380,Z1931,Z3859,Z7194⟩,⟨(R (R Z771 u75 75) u80 80),(R u110 Z2328 110),Z4262,(R Z7410 u82 82)⟩,⟨(R u96 Z1245 96),Z2879,Z4606,(R (R (R Z7557 u55 55) u82 82) u119 119)⟩,⟨(R u32 Z1531 32),Z3333,(R Z6932 u82 82),Z7747⟩⟩,⟨⟨(R u9 Z465 9),(R u48 Z2032 48),Z3978,(R Z7219 u83 83)⟩,⟨Z992,(R u48 Z2403 48),Z4346,(R Z7437 u89 89)⟩,⟨Z1371,Z2999,Z4722,(R Z7613 u83 83)⟩,⟨(R u32 Z1575 32),Z3456,(R (R Z6960 u83 83) u89 89),Z7847⟩⟩⟩,⟨⟨⟨Z186,(R u113 (R u65 Z1701 65) 113),Z3635,Z6996⟩,⟨(R (R Z617 u80 80) u108 108),(R u110 Z2168 110),Z4102,(R Z7247 u89 89)⟩,⟨Z1137,Z2672,Z4450,Z7487⟩,⟨(R u96 Z1445 96),Z3115,Z6724,(R Z7668 u85 85)⟩⟩,⟨⟨Z308,(R (R Z1865 u104 104) u108 108),Z3762,(R (R (R Z7091 u55 55) u82 82) u119 119)⟩,⟨(R Z695 u46 46),(R u48 Z2260 48),Z4174,(R (R (R Z7320 u75 75) u83 83) u85 85)⟩,⟨(R u32 Z1212 32),Z2754,Z4546,(R (R Z7521 u82 82) u89 89)⟩,⟨Z1486,(R u110 Z3204 110),(R (R Z6897 u55 55) u119 119),(R Z7711 u89 89)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z1950 u46 46),Z3866,Z7201⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 (R u110 Z2375 110) 112),Z4286,(R Z7416 u83 83)⟩,⟨Z1315,(R u49 Z2901 49),Z4642,(R (R (R Z7567 u83 83) u85 85) u89 89)⟩,⟨(R u32 Z1535 32),Z3352,Z6938,Z7762⟩⟩,⟨⟨Z475,(R u48 Z2045 48),Z4006,(R Z7224 u83 83)⟩,⟨(R (R Z1037 u82 82) u83 83),(R u48 Z2411 48),Z4362,Z7445⟩,⟨Z1376,Z3035,Z6205,(R (R Z7633 u85 85) u89 89)⟩,⟨(R u96 Z1600 96),Z3489,(R (R Z6971 u85 85) u89 89),(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨Z247,Z1723,Z3668,Z7011⟩,⟨(R u9 Z625 9),(R u110 Z2181 110),Z4126,Z7256⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z2677 u114 114),Z4466,(R (R (R Z7501 u82 82) u85 85) u89 89)⟩,⟨(R u96 Z1452 96),(R Z3153 u121 121),Z6761,(R Z7681 u85 85)⟩⟩,⟨⟨Z335,Z1873,Z3769,Z7132⟩,⟨(R u110 Z706 110),Z2310,Z4194,(R (R (R Z7379 u55 55) u75 75) u119 119)⟩,⟨(R u96 Z1229 96),Z2776,Z4562,(R Z7528 u82 82)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z3261 u111 111) u119 119) u128 128),(R Z6905 u85 85),(R Z7717 u89 89)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R u110 Z1959 110),Z3875,(R Z7205 u82 82)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u112 (R u110 Z2385 110) 112),Z4314,(R (R Z7423 u85 85) u89 89)⟩,⟨Z1325,Z2959,Z4666,(R (R Z7583 u83 83) u89 89)⟩,⟨(R u96 Z1556 96),Z3397,(R (R Z6947 u82 82) u85 85),Z7775⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z2089,Z4030,(R Z7231 u85 85)⟩,⟨(R (R Z1065 u5 5) u17 17),(R u113 Z2514 113),Z4386,Z7452⟩,⟨(R (R Z1408 u83 83) u89 89),Z3075,Z6345,(R (R (R (R Z7639 u55 55) u85 85) u89 89) u119 119)⟩,⟨(R u96 Z1605 96),Z3512,(R Z6976 u85 85),(R u96 Z1605 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u96 Z1644 96),Z3536,(R Z6984 u89 89)⟩,⟨Z531,Z2144,Z4062,(R Z7238 u89 89)⟩,⟨Z1101,(R u49 Z2591 49),Z4422,Z7465⟩,⟨(R u32 Z1425 32),Z3093,(R Z6521 u89 89),(R Z7647 u85 85)⟩⟩,⟨⟨Z287,(R (R Z1763 u66 66) u114 114),Z3710,Z7028⟩,⟨(R (R Z665 u69 69) u73 73),(R (R (R Z2238 u75 75) u108 108) u111 111),Z4146,Z7272⟩,⟨(R Z1172 u55 55),(R u49 Z2699 49),Z4506,(R (R Z7509 u82 82) u85 85)⟩,⟨Z1477,(R Z3182 u46 46),(R Z6822 u85 85),(R (R (R Z7693 u55 55) u89 89) u119 119)⟩⟩,⟨⟨Z374,Z1924,Z3830,(R Z7190 u85 85)⟩,⟨Z747,(R Z2319 u46 46),Z4246,(R Z7404 u82 82)⟩,⟨(R u96 Z1241 96),(R Z2864 u55 55),Z4594,(R Z7547 u82 82)⟩,⟨(R u32 Z1521 32),(R u48 (R u32 Z3284 32) 48),Z6914,Z7741⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R Z1998 u55 55),Z3880,(R Z7214 u82 82)⟩,⟨Z989,(R u112 (R u110 Z2390 110) 112),Z4334,(R Z7431 u85 85)⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z2993 u114 114) u121 121),Z4702,(R Z7605 u83 83)⟩,⟨Z1572,Z3452,(R Z6954 u82 82),Z7811⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u96 Z1652 96),Z3618,(R Z6989 u89 89)⟩,⟨Z605,(R Z2159 u46 46),Z4082,(R Z7243 u89 89)⟩,⟨Z1108,Z2646,Z4438,Z7473⟩,⟨(R u32 Z1432 32),Z3105,Z6641,(R (R (R Z7663 u55 55) u85 85) u119 119)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1818,Z3756,Z7050⟩,⟨Z676,(R u48 Z2254 48),Z4162,Z7284⟩,⟨(R u32 Z1203 32),Z2748,Z4534,(R (R Z7515 u82 82) u89 89)⟩,⟨Z1483,(R u110 Z3192 110),Z6864,(R Z7707 u89 89)⟩⟩,⟨⟨Z382,Z1934,Z3860,Z7195⟩,⟨(R (R (R Z772 u75 75) u80 80) u111 111),(R u110 Z2329 110),Z4270,(R (R Z7412 u83 83) u89 89)⟩,⟨(R u96 Z1247 96),(R (R (R Z2890 u104 104) u119 119) u128 128),Z4610,(R Z7558 u82 82)⟩,⟨(R u32 Z1532 32),Z3335,(R Z6934 u85 85),Z7749⟩⟩,⟨⟨(R u9 Z466 9),(R u48 Z2035 48),Z3986,(R Z7220 u83 83)⟩,⟨Z993,(R u48 Z2405 48),Z4350,(R Z7439 u89 89)⟩,⟨Z1373,Z3009,Z4730,(R Z7615 u83 83)⟩,⟨(R u32 Z1576 32),Z3458,(R Z6964 u83 83),(R u32 Z1576 32)⟩⟩⟩,⟨⟨⟨Z187,(R u113 (R u65 Z1704 65) 113),Z3639,(R (R Z6997 u55 55) u119 119)⟩,⟨Z618,(R u110 Z2169 110),Z4110,Z7249⟩,⟨Z1141,Z2673,Z4454,(R (R (R Z7490 u82 82) u83 83) u89 89)⟩,⟨(R u96 Z1446 96),Z3121,Z6725,(R Z7670 u85 85)⟩⟩,⟨⟨Z310,(R (R Z1866 u104 104) u108 108),Z3763,(R Z7106 u83 83)⟩,⟨(R Z697 u46 46),(R u48 Z2261 48),Z4178,(R (R (R Z7321 u75 75) u83 83) u89 89)⟩,⟨(R u32 Z1215 32),(R Z2757 u50 50),Z4550,(R Z7523 u82 82)⟩,⟨Z1502,(R Z3206 u128 128),Z6902,(R Z7713 u89 89)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R u110 Z1955 110),Z3868,(R (R Z7202 u82 82) u83 83)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 (R u110 Z2376 110) 112),Z4294,(R Z7418 u83 83)⟩,⟨Z1316,(R u49 Z2913 49),Z4654,(R (R Z7578 u83 83) u89 89)⟩,⟨(R u96 Z1546 96),Z3388,Z6939,(R (R Z7763 u55 55) u119 119)⟩⟩,⟨⟨Z478,(R u48 Z2048 48),Z4010,(R (R Z7227 u85 85) u89 89)⟩,⟨(R (R Z1038 u82 82) u83 83),(R u48 Z2465 48),Z4366,Z7446⟩,⟨Z1378,Z3044,Z6221,(R (R Z7635 u85 85) u89 89)⟩,⟨(R u96 Z1601 96),Z3491,(R Z6972 u85 85),(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨Z261,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3672,Z7013⟩,⟨Z628,Z2182,Z4130,Z7265⟩,⟨(R (R Z1146 u82 82) u85 85),(R u49 Z2686 49),Z4470,(R (R Z7502 u82 82) u85 85)⟩,⟨(R u96 Z1456 96),(R Z3156 u121 121),(R (R Z6795 u82 82) u89 89),(R Z7686 u85 85)⟩⟩,⟨⟨Z336,(R (R Z1894 u5 5) u33 33),Z3773,Z7153⟩,⟨(R u110 Z715 110),Z2312,Z4210,(R (R Z7399 u82 82) u85 85)⟩,⟨(R u96 Z1232 96),(R Z2781 u114 114),Z4570,(R Z7539 u82 82)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R (R Z3262 u111 111) u119 119) u128 128),(R Z6906 u89 89),(R Z7720 u89 89)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),(R u110 Z1967 110),Z3876,(R Z7207 u82 82)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 (R u110 Z2386 110) 112),Z4318,(R Z7424 u85 85)⟩,⟨Z1327,Z2962,Z4674,(R (R Z7585 u83 83) u89 89)⟩,⟨(R u96 Z1557 96),Z3433,(R (R Z6948 u82 82) u89 89),Z7781⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R u9 Z2090 9),Z4038,(R Z7232 u85 85)⟩,⟨(R (R Z1067 u5 5) u17 17),(R u113 Z2517 113),Z4394,Z7453⟩,⟨Z1413,Z3077,Z6347,(R (R Z7640 u85 85) u89 89)⟩,⟨(R u96 Z1606 96),Z3517,(R Z6977 u85 85),(R u96 Z1606 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z158,(R u96 Z1645 96),Z3615,(R Z6985 u89 89)⟩,⟨Z588,Z2145,Z4070,(R Z7240 u89 89)⟩,⟨Z1102,(R u113 Z2603 113),Z4426,Z7467⟩,⟨(R u32 Z1426 32),(R (R Z3101 u108 108) u128 128),(R Z6529 u89 89),(R Z7649 u85 85)⟩⟩,⟨⟨Z289,(R (R Z1789 u3 3) u33 33),Z3716,Z7030⟩,⟨(R (R Z666 u69 69) u73 73),(R u48 Z2243 48),Z4150,Z7273⟩,⟨(R (R Z1195 u83 83) u85 85),(R u49 Z2700 49),Z4518,(R (R Z7511 u82 82) u85 85)⟩,⟨Z1479,(R Z3184 u46 46),(R Z6826 u85 85),(R Z7694 u89 89)⟩⟩,⟨⟨Z377,Z1925,Z3831,(R Z7191 u89 89)⟩,⟨Z748,(R u110 Z2326 110),Z4254,(R Z7406 u82 82)⟩,⟨(R u96 Z1242 96),(R Z2865 u55 55),Z4598,(R Z7549 u82 82)⟩,⟨(R u32 Z1522 32),Z3322,Z6916,Z7743⟩⟩,⟨⟨Z459,Z2016,Z3881,(R (R Z7216 u83 83) u89 89)⟩,⟨Z990,(R u110 Z2399 110),Z4338,(R Z7433 u85 85)⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z2994 u114 114) u121 121),Z4706,(R Z7609 u83 83)⟩,⟨(R u32 Z1573 32),Z3454,(R Z6956 u82 82),Z7824⟩⟩⟩,⟨⟨⟨Z184,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3619,(R Z6991 u89 89)⟩,⟨(R (R (R Z614 u75 75) u80 80) u108 108),(R Z2162 u46 46),Z4086,(R (R (R Z7244 u55 55) u89 89) u119 119)⟩,⟨Z1114,Z2647,Z4442,Z7480⟩,⟨(R u96 Z1440 96),Z3108,Z6716,(R Z7664 u85 85)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1844,Z3759,(R (R Z7084 u82 82) u89 89)⟩,⟨Z692,(R u48 Z2255 48),Z4166,Z7286⟩,⟨(R u32 Z1206 32),Z2749,Z4538,(R (R Z7517 u82 82) u89 89)⟩,⟨Z1484,(R u110 Z3201 110),Z6869,(R (R (R Z7708 u55 55) u89 89) u119 119)⟩⟩,⟨⟨Z391,Z1943,Z3861,Z7197⟩,⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R u110 Z2330 110),Z4278,(R Z7413 u83 83)⟩,⟨Z1307,(R (R (R Z2891 u104 104) u119 119) u128 128),Z4614,(R Z7560 u82 82)⟩,⟨(R u32 Z1533 32),Z3337,(R Z6935 u89 89),Z7753⟩⟩,⟨⟨Z471,(R u48 Z2041 48),Z3990,(R Z7221 u83 83)⟩,⟨Z1015,(R u48 Z2406 48),Z4354,(R Z7441 u89 89)⟩,⟨Z1374,Z3031,Z5455,(R Z7617 u83 83)⟩,⟨(R u32 Z1582 32),Z3460,(R Z6966 u83 83),(R u32 Z1582 32)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u113 (R u65 Z1705 65) 113),Z3644,Z6998⟩,⟨Z621,(R u110 Z2179 110),Z4114,Z7252⟩,⟨(R (R Z1142 u82 82) u85 85),Z2674,Z4458,(R (R Z7494 u82 82) u83 83)⟩,⟨(R u96 Z1450 96),Z3147,(R Z6750 u82 82),(R Z7672 u85 85)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z1870 u104 104) u108 108),Z3764,(R (R (R Z7124 u55 55) u89 89) u119 119)⟩,⟨Z702,Z2295,Z4182,(R (R Z7329 u75 75) u83 83)⟩,⟨(R u32 Z1216 32),(R Z2759 u50 50),Z4554,(R Z7524 u82 82)⟩,⟨Z1508,(R Z3235 u55 55),(R Z6903 u82 82),(R (R (R Z7714 u55 55) u89 89) u119 119)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z1957,Z3873,(R (R Z7203 u82 82) u85 85)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 (R u110 Z2377 110) 112),Z4298,(R Z7420 u83 83)⟩,⟨Z1317,Z2946,Z4658,(R (R Z7580 u83 83) u89 89)⟩,⟨(R u96 Z1547 96),Z3393,Z6941,Z7767⟩⟩,⟨⟨Z497,(R u48 Z2050 48),Z4014,(R Z7228 u85 85)⟩,⟨(R (R Z1039 u82 82) u83 83),(R u48 (R Z2471 u46 46) 48),Z4370,Z7448⟩,⟨Z1380,Z3073,Z6223,(R (R Z7636 u85 85) u89 89)⟩,⟨(R u96 Z1602 96),Z3495,(R Z6974 u85 85),(R u96 Z1602 96)⟩⟩⟩,⟨⟨⟨Z262,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3674,Z7015⟩,⟨Z634,Z2212,Z4134,Z7267⟩,⟨Z1149,(R u49 Z2687 49),Z4478,(R (R Z7504 u82 82) u85 85)⟩,⟨(R u96 Z1457 96),Z3163,(R Z6803 u82 82),(R Z7689 u89 89)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1896 u5 5) u33 33),Z3813,(R (R Z7163 u55 55) u119 119)⟩,⟨(R u110 Z716 110),Z2313,Z4212,(R (R Z7400 u82 82) u89 89)⟩,⟨(R u96 Z1235 96),(R Z2782 u114 114),Z4578,(R Z7541 u82 82)⟩,⟨(R (R Z1518 u85 85) u89 89),(R u48 (R u32 Z3274 32) 48),Z6907,(R Z7724 u89 89)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R u110 Z1968 110),Z3877,(R Z7208 u82 82)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u112 (R u110 Z2387 110) 112),Z4322,(R Z7426 u85 85)⟩,⟨Z1349,Z2965,Z4686,(R Z7590 u83 83)⟩,⟨(R u96 Z1558 96),Z3434,(R Z6949 u82 82),Z7798⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z2134 u73 73) u121 121),Z4042,(R Z7233 u85 85)⟩,⟨(R (R Z1068 u5 5) u17 17),(R (R (R u113 Z2521 113) u114 114) u121 121),Z4402,Z7454⟩,⟨(R u32 Z1418 32),Z3078,(R Z6489 u85 85),(R (R Z7642 u85 85) u89 89)⟩,⟨(R u96 Z1608 96),Z3521,(R Z6979 u85 85),(R u96 Z1608 96)⟩⟩⟩⟩,⟨⟨⟨⟨Z160,(R u96 Z1648 96),Z3616,(R Z6986 u89 89)⟩,⟨Z590,Z2146,Z4078,(R Z7241 u89 89)⟩,⟨Z1105,Z2628,Z4430,Z7469⟩,⟨(R u32 Z1430 32),(R (R Z3103 u108 108) u128 128),Z6541,(R Z7651 u85 85)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1796,Z3733,Z7035⟩,⟨(R (R Z669 u69 69) u73 73),(R u48 Z2247 48),Z4154,Z7275⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R u113 Z2712 113),Z4526,(R (R Z7512 u82 82) u89 89)⟩,⟨Z1480,Z3189,(R Z6834 u89 89),(R Z7696 u89 89)⟩⟩,⟨⟨Z379,Z1930,Z3854,Z7192⟩,⟨Z764,(R u110 Z2327 110),Z4258,(R Z7408 u82 82)⟩,⟨(R u96 Z1244 96),Z2866,Z4602,(R Z7551 u82 82)⟩,⟨(R u32 Z1523 32),Z3326,(R Z6927 u75 75),Z7745⟩⟩,⟨⟨(R u9 Z460 9),(R (R (R Z2027 u104 104) u111 111) u119 119),Z3974,(R Z7217 u83 83)⟩,⟨Z991,(R u48 Z2402 48),Z4342,(R Z7436 u89 89)⟩,⟨Z1362,(R (R Z2997 u114 114) u121 121),Z4714,(R Z7611 u83 83)⟩,⟨(R u32 Z1574 32),Z3455,(R Z6958 u82 82),(R (R Z7845 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨Z185,(R u113 (R u65 Z1695 65) 113),Z3620,Z6993⟩,⟨(R (R (R Z616 u75 75) u80 80) u108 108),(R u110 Z2167 110),Z4094,(R Z7245 u89 89)⟩,⟨Z1121,Z2671,Z4446,Z7482⟩,⟨(R u96 Z1444 96),Z3109,(R Z6719 u85 85),(R Z7666 u85 85)⟩⟩,⟨⟨Z300,Z1860,Z3760,(R Z7088 u82 82)⟩,⟨(R Z694 u46 46),(R u48 Z2259 48),Z4170,Z7291⟩,⟨(R u32 Z1210 32),Z2750,Z4542,(R (R Z7519 u82 82) u89 89)⟩,⟨Z1485,(R u110 Z3203 110),Z6896,(R Z7709 u89 89)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z1948 u46 46),Z3863,Z7199⟩,⟨(R u48 (R u32 Z787 32) 48),(R u110 Z2331 110),Z4282,(R Z7415 u83 83)⟩,⟨Z1312,(R (R Z2892 u104 104) u128 128),Z4618,(R Z7565 u82 82)⟩,⟨(R u32 Z1534 32),Z3339,Z6936,Z7760⟩⟩,⟨⟨Z472,(R u48 Z2044 48),Z3998,(R Z7222 u83 83)⟩,⟨(R (R Z1036 u82 82) u83 83),(R u48 Z2408 48),Z4358,(R Z7443 u89 89)⟩,⟨Z1375,Z3032,Z6193,(R Z7624 u83 83)⟩,⟨(R u96 Z1599 96),Z3488,(R Z6968 u83 83),(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1712,Z3654,Z7009⟩,⟨Z622,(R u110 Z2180 110),Z4122,Z7254⟩,⟨(R (R Z1143 u82 82) u85 85),(R Z2676 u114 114),Z4462,(R (R Z7498 u82 82) u83 83)⟩,⟨(R u96 Z1451 96),(R Z3152 u121 121),(R Z6753 u89 89),(R Z7679 u85 85)⟩⟩,⟨⟨Z334,Z1871,Z3765,(R Z7125 u89 89)⟩,⟨(R u110 Z704 110),Z2306,Z4186,(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119)⟩,⟨(R u32 Z1221 32),Z2775,Z4556,(R Z7526 u82 82)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z3260 u111 111) u128 128),(R Z6904 u83 83),(R Z7715 u89 89)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R u110 Z1958 110),Z3874,(R (R Z7204 u82 82) u89 89)⟩,⟨Z894,(R u112 (R u110 Z2378 110) 112),Z4306,(R Z7422 u83 83)⟩,⟨Z1322,Z2958,Z4662,(R (R Z7581 u83 83) u89 89)⟩,⟨(R u96 Z1549 96),Z3395,Z6945,Z7769⟩⟩,⟨⟨Z501,Z2084,Z4022,(R Z7230 u85 85)⟩,⟨Z1044,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z4378,Z7450⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z3074,(R Z6307 u89 89),(R (R Z7638 u85 85) u89 89)⟩,⟨(R u96 Z1604 96),Z3510,(R Z6975 u85 85),(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨Z263,(R (R Z1761 u66 66) u114 114),Z3675,Z7016⟩,⟨(R u9 Z637 9),(R (R Z2236 u108 108) u111 111),Z4138,Z7269⟩,⟨Z1159,(R u49 Z2688 49),Z4486,(R (R Z7505 u82 82) u85 85)⟩,⟨(R u96 Z1458 96),(R Z3179 u46 46),(R Z6812 u83 83),(R Z7690 u89 89)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z1922 u69 69),Z3827,(R Z7188 u82 82)⟩,⟨(R u110 Z717 110),Z2314,Z4218,(R Z7401 u82 82)⟩,⟨(R u96 Z1236 96),(R Z2783 u114 114),Z4582,(R Z7543 u82 82)⟩,⟨Z1519,(R u48 (R u32 Z3280 32) 48),Z6909,(R Z7726 u89 89)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R u110 Z1970 110),Z3878,(R Z7210 u82 82)⟩,⟨Z941,(R u112 (R u110 Z2388 110) 112),Z4326,(R Z7427 u85 85)⟩,⟨(R (R Z1354 u82 82) u89 89),Z2985,Z4694,(R Z7592 u83 83)⟩,⟨(R u96 Z1559 96),Z3437,(R Z6951 u82 82),(R (R Z7808 u55 55) u119 119)⟩⟩,⟨⟨Z518,Z2136,Z4050,(R Z7235 u85 85)⟩,⟨Z1095,(R u49 Z2579 49),Z4406,Z7460⟩,⟨(R u32 Z1420 32),Z3080,(R (R (R Z6517 u55 55) u89 89) u119 119),(R Z7644 u85 85)⟩,⟨(R u32 Z1642 32),Z3524,(R Z6981 u85 85),(R u32 Z1642 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16696 ok16696)
