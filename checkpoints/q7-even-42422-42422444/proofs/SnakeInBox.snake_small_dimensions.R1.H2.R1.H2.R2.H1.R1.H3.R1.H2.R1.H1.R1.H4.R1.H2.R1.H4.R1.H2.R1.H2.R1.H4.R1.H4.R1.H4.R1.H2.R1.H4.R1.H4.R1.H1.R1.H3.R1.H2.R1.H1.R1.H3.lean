import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s19335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372026953419035902006) (lf 57349) (lf 57349)) (node (lf 11879702671) (lf 1108019658819026966) (lf 11879702671) (lf 11879702671)) (lf 118211661586583) (lf 3490065)) (node (node (lf 42333143965709) (lf 88520215707662) (lf 42333143965709) (lf 42333143965709)) (node (lf 67623924949019) (lf 9224444004624952574026) (lf 67623924949019) (lf 67623924949019)) (lf 8523603999) (lf 3408225)) (node (node (lf 14295441555) (lf 945864784204152902) (lf 14295441555) (lf 14295441555)) (lf 696393) (lf 140203907735787) (lf 963882483530252364)) (node (node (lf 990895282853224588) (lf 90169348931596) (lf 990895282853224588) (lf 990895282853224588)) (lf 131405532717255) (lf 1702428837122097210) (lf 9371765730346996776988))) (node (node (node (lf 73733) (lf 9372026955618059157562) (lf 73733) (lf 73733)) (node (lf 16174686383) (lf 134153706717210) (lf 16174686383) (lf 16174686383)) (lf 14564384981) (lf 3408169)) (node (node (lf 7527046286980976582794) (lf 134151224344598) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 8389107757) (lf 2105567) (lf 3506545)) (node (node (lf 17044108140563) (lf 738667313829609480) (lf 17044108140563) (lf 17044108140563)) (lf 117661167575234) (lf 16443662547) (lf 8043492064049366286352)) (node (node (lf 270361) (lf 8781541968785162420236) (lf 270361) (lf 270361)) (lf 5436416017) (lf 16980599029) (lf 9372080982320913285148))) (node (node (node (lf 22541666230281) (lf 9372081032898448162936) (lf 22541666230281) (lf 22541666230281)) (node (lf 16443154597) (lf 945864784405479494) (lf 16443154597) (lf 16443154597)) (lf 122610245066955) (lf 3522871)) (node (node (lf 927837190414786698) (lf 137449758998554) (lf 927837190414786698) (lf 927837190414786698)) (lf 12819325103) (lf 16174882985) (lf 3309947)) (node (node (lf 118209782145171) (lf 891787497707880456) (lf 118209782145171) (lf 118209782145171)) (lf 129207314784459) (lf 69826975031351) (lf 5829873772398985314328)) (node (node (lf 1491118) (lf 7453376396575170412558) (lf 1491118) (lf 1491118)) (lf 120410953392339) (lf 9445881518900173848766) (lf 7896107270340352737310))) (node (node (node (lf 1006739467) (lf 725162012774154252) (lf 1006739467) (lf 1006739467)) (node (lf 3825639449) (lf 1126030759733182574) (lf 3825639449) (lf 3825639449)) (lf 6241820701) (lf 3195211)) (node (node (lf 7674566190327676371080) (lf 17248977060) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1548465) (lf 15772262573) (lf 900827138327379996)) (node (node (lf 50031738724379) (lf 9076689871766028861448) (lf 50031738724379) (lf 50031738724379)) (lf 14027432077) (lf 1144050661371592886) (lf 6346391615862070296604)) (node (node (lf 12416524425) (lf 1107975678353915926) (lf 12416524425) (lf 12416524425)) (lf 1761367) (lf 3318163) (lf 9371783754641110941742)))) (node (node (node (node (lf 155655) (lf 7822338323837052616762) (lf 155655) (lf 155655)) (node (lf 3288719405) (lf 111061680865306) (lf 3288719405) (lf 3288719405)) (lf 9076798002144061571270) (lf 3490073)) (node (node (lf 95117487743115) (lf 141298251186190) (lf 95117487743115) (lf 95117487743115)) (node (lf 137451705696443) (lf 1108019664724607086) (lf 137451705696443) (lf 137451705696443)) (lf 14967070879) (lf 3514795)) (node (node (lf 12147990681) (lf 134153975898186) (lf 12147990681) (lf 12147990681)) (lf 630789) (lf 1144046262788374734) (lf 1135024766928781398)) (node (node (lf 52231030431771) (lf 90169349128204) (lf 52231030431771) (lf 52231030431771)) (lf 122609439662223) (lf 138005018534075) (lf 8855274910680699322396))) (node (node (node (lf 11074084997) (lf 9371927886321861476428) (lf 11074084997) (lf 11074084997)) (node (lf 11879653521) (lf 134154512121882) (lf 11879653521) (lf 11879653521)) (lf 16711885001) (lf 3260715)) (node (node (lf 25840603766799) (lf 11007172634) (lf 25840603766799) (lf 25840603766799)) (lf 12685058221) (lf 2105565) (lf 3277175)) (node (node (lf 30238650327047) (lf 5534662808028219293704) (lf 30238650327047) (lf 30238650327047)) (lf 14027399367) (lf 1126035163149394130) (lf 7379535378184181071888)) (node (node (lf 1319065) (lf 738672811790483470) (lf 1319065) (lf 1319065)) (lf 16174948559) (lf 9445872513900345000124) (lf 8043555122140730982430))) (node (node (node (lf 79791760605869319544422404) (lf 1157502079175065608) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34638307680279) (lf 1126008769500627014) (lf 34638307680279) (lf 34638307680279)) (lf 9224371956933029675210) (lf 3440961)) (node (node (lf 9346855575561) (lf 108862658322502) (lf 9346855575561) (lf 9346855575561)) (lf 17114325175) (lf 16107765928) (lf 3416479)) (node (node (lf 963870386017198226) (lf 891802895300214792) (lf 963870386017198226) (lf 963870386017198226)) (lf 8634004080183119200394) (lf 136905775538391) (lf 7379409281792660979736)) (node (node (lf 1333096279248805896) (lf 82466727739414) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 133605361344659) (lf 1056889) (lf 9298140884738121613342))) (node (node (node (lf 1812062219) (lf 90170759151628) (lf 1812062219) (lf 1812062219)) (node (lf 8120639513) (lf 134153706717234) (lf 8120639513) (lf 8120639513)) (lf 14832853205) (lf 3342667)) (node (node (lf 1204243) (lf 141304022728826) (lf 1204243) (lf 1204243)) (lf 1515681) (lf 16980222125) (lf 981891931620196380)) (node (node (lf 85232590831888008332066826) (lf 1098989368880218120) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 61028331806795) (lf 1693423836756377656) (lf 8855148809891132719132)) (node (node (lf 163831125229578) (lf 1071939182068645910) (lf 163831125229578) (lf 163831125229578)) (lf 65426781003847) (lf 3449251) (lf 9372026949020989390894)))) (node (node (node (node (lf 1204357) (lf 7896134307331279798330) (lf 1204357) (lf 1204357)) (node (lf 3288702993) (lf 135250937036826) (lf 3288702993) (lf 3288702993)) (lf 5973401673) (lf 3293467)) (node (node (lf 112711552835723) (lf 141303619895310) (lf 112711552835723) (lf 112711552835723)) (lf 4094124085) (lf 17114587343) (lf 3260783)) (node (node (lf 14295670941) (lf 134154512769106) (lf 14295670941) (lf 14295670941)) (lf 47834057990151) (lf 1144045712696787118) (lf 6862873421732043227152)) (node (node (lf 86441664369572614550765582) (lf 1071946880663797772) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8781650092566125297806) (lf 9372081034554964132026) (lf 8043699236229295472668))) (node (node (node (lf 1006706695) (lf 9372081009808703979598) (lf 1006706695) (lf 1006706695)) (node (lf 1378133375302656018) (lf 108862657577010) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 67626341195803) (lf 3457325)) (node (node (lf 43433863667727) (lf 111061479538714) (lf 43433863667727) (lf 43433863667727)) (lf 4228341791) (lf 1777825) (lf 3449251)) (node (node (lf 87421443301523) (lf 7748272096877392019464) (lf 87421443301523) (lf 87421443301523)) (lf 14027399305) (lf 139104664330421) (lf 8043618164838932889616)) (node (node (lf 99517413499013) (lf 90169483345934) (lf 99517413499013) (lf 99517413499013)) (lf 14027432081) (lf 115457138711704186097745982) (lf 7379535385880762466334))) (node (node (node (lf 110512261177481) (lf 141298251137032) (lf 110512261177481) (lf 110512261177481)) (node (lf 16577405111) (lf 1107996570014367818) (lf 16577405111) (lf 16577405111)) (lf 1126020867820241098) (lf 3547567)) (node (node (lf 44531361898505) (lf 115459728089170) (lf 44531361898505) (lf 44531361898505)) (lf 516153) (lf 2056427) (lf 3359103)) (node (node (lf 10330573028833030774806) (lf 134151425556488) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 5167996941) (lf 136905775308983) (lf 7527109335172172431384)) (node (node (lf 11879653513) (lf 134150485131286) (lf 11879653513) (lf 11879653513)) (lf 8929206034056095482002) (lf 2105593) (lf 9371765736944066543656))) (node (node (node (lf 5033385995) (lf 945844441829752844) (lf 5033385995) (lf 5033385995)) (node (lf 12416622761) (lf 1126030756914511922) (lf 12416622761) (lf 12416622761)) (lf 16980353237) (lf 3227987)) (node (node (lf 3422773267) (lf 141301337702450) (lf 3422773267) (lf 3422773267)) (lf 2105505) (lf 138554170245292) (lf 927848736225869854)) (node (node (lf 33537051025421) (lf 1098993766926794760) (lf 33537051025421) (lf 33537051025421)) (lf 43435743043599) (lf 9445854497302812229816) (lf 6862945485923151052828)) (node (node (lf 11879686285) (lf 7453376400973216923670) (lf 11879686285) (lf 11879686285)) (lf 103367511432038939215151126) (lf 3383707) (lf 9372026952319524274228)))) (node (node (node (node (lf 1597587) (lf 8855419042361449857082) (lf 1597587) (lf 1597587)) (node (lf 7583703057) (lf 130849266090010) (lf 7583703057) (lf 7583703057)) (lf 5973385241) (lf 3473693)) (node (node (lf 112711552835717) (lf 88520752775190) (lf 112711552835717) (lf 112711552835717)) (lf 4094074925) (lf 761945) (lf 3408241)) (node (node (lf 954862087519273106) (lf 141303620681838) (lf 954862087519273106) (lf 954862087519273106)) (lf 1468220762757849094) (lf 1974481) (lf 9371648630159615164432)) (node (node (lf 8191210140627843072142) (lf 1071933684510507020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 5436465169) (lf 1711438235534573660) (lf 9150566931048665137180))) (node (node (node (lf 4764852231) (lf 9372026973210245202010) (lf 4764852231) (lf 4764852231)) (node (lf 169328817668149) (lf 16375906354) (lf 169328817668149) (lf 169328817668149)) (lf 67626072629275) (lf 3309875)) (node (node (lf 113809185431691) (lf 130852689133594) (lf 113809185431691) (lf 113809185431691)) (lf 8523341879) (lf 1990891) (lf 3187075)) (node (node (lf 118208171548823) (lf 738672811387830280) (lf 118208171548823) (lf 118208171548823)) (lf 1486237360156401674) (lf 1135041812513849524) (lf 8043681215233716191248)) (node (node (lf 98967590576260) (lf 1071946880798015502) (lf 98967590576260) (lf 98967590576260)) (lf 1728595) (lf 140204578693311) (lf 8855274911780210950174))) (node (node (node (lf 900812294115631236) (lf 1071945231127920648) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1107989974287310998) (lf 1108000968060878930) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 8389369947) (lf 3227975)) (node (node (lf 79724190736521) (lf 130852890878062) (lf 79724190736521) (lf 79724190736521)) (lf 1564861) (lf 16846250187) (lf 878288799225069596)) (node (node (lf 7969822190145161576584) (lf 1071931485487251464) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 114912724082829) (lf 140204310192311) (lf 7896107267041817853976)) (node (node (lf 1384585) (lf 909817294749253654) (lf 1384585) (lf 1384585)) (lf 134705007206611) (lf 3227907) (lf 8043618180232095678508))) (node (node (node (lf 13624270987) (lf 141303619878924) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 1108019662040252486) (lf 1531963) (lf 1531963)) (lf 6376087583) (lf 3424599)) (node (node (lf 1728659) (lf 17248976946) (lf 1728659) (lf 1728659)) (lf 1728707) (lf 69826572574767) (lf 1144021519950659638)) (node (node (lf 85837127663781805736280076) (lf 738668413609689100) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 114912858300615) (lf 68727731871803) (lf 9297933718055750565916)) (node (node (lf 846773498580074636) (lf 9224263832052555104278) (lf 846773498580074636) (lf 846773498580074636)) (lf 119311441649815) (lf 3211535) (lf 9371846809433940754486))))) (node (node (node (node (node (lf 90117) (lf 9372062982216054931510) (lf 90117) (lf 90117)) (node (lf 12819226767) (lf 1126034057328541718) (lf 12819226767) (lf 12819226767)) (lf 135804116164759) (lf 3211543)) (node (node (lf 42334217707533) (lf 141296773840910) (lf 42334217707533) (lf 42334217707533)) (node (lf 8254873627) (lf 1108019662308687946) (lf 8254873627) (lf 8254873627)) (lf 14967070935) (lf 3440993)) (node (node (lf 12147990675) (lf 134153707462726) (lf 12147990675) (lf 12147990675)) (lf 598021) (lf 140203907735759) (lf 981897981551394894)) (node (node (lf 1302559) (lf 76969169600524) (lf 1302559) (lf 1302559)) (lf 113813078204559) (lf 1702429936633724986) (lf 7379535384781250838556))) (node (node (node (lf 106501) (lf 9372080998813587701818) (lf 106501) (lf 106501)) (node (lf 11879686313) (lf 1126008766681628698) (lf 11879686313) (lf 11879686313)) (lf 14564384969) (lf 3506473)) (node (node (lf 7527046286980775231620) (lf 141303619960854) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 8389107741) (lf 1826977) (lf 3539313)) (node (node (lf 30238650343447) (lf 7305541231908302716936) (lf 30238650343447) (lf 30238650343447)) (lf 117661570228418) (lf 16846348531) (lf 6862963493724590800912)) (node (node (lf 270353) (lf 9076689873965052117004) (lf 270353) (lf 270353)) (lf 7583965201) (lf 139105067245789) (lf 8043537107742221467678))) (node (node (node (lf 40133852274697) (lf 10805583898) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098981675520925860) (lf 1071965573972082758) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 138003676356819) (lf 3350935)) (node (node (lf 927837191354318991) (lf 141304022384666) (lf 927837191354318991) (lf 927837191354318991)) (lf 17114325179) (lf 16711753897) (lf 3342715)) (node (node (lf 118209782210711) (lf 909801896485797896) (lf 118209782210711) (lf 118209782210711)) (lf 120410282221707) (lf 1684415537923154006) (lf 6862891440528599253016)) (node (node (lf 1384489) (lf 1126034056791670798) (lf 1384489) (lf 1384489)) (lf 120410819158163) (lf 2105473) (lf 8043699237328807100446))) (node (node (node (lf 1812045835) (lf 1157507577001721868) (lf 1812045835) (lf 1812045835)) (node (lf 8120639541) (lf 135256306122870) (lf 8120639541) (lf 8120639541)) (lf 8389369933) (lf 3244363)) (node (node (lf 7674638256168252850316) (lf 135250937389174) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548449) (lf 16980517069) (lf 927848736091652124)) (node (node (lf 32437673615379) (lf 9224263824355973709832) (lf 32437673615379) (lf 32437673615379)) (lf 14832738445) (lf 1144050111280234678) (lf 6862900449926877265948)) (node (node (lf 163831125229612) (lf 1125990076863430678) (lf 163831125229612) (lf 163831125229612)) (lf 65426915254355) (lf 3326211) (lf 9371864819434403758126)))) (node (node (node (node (lf 155659) (lf 8043699252721969889338) (lf 155659) (lf 155659)) (node (lf 3288719377) (lf 115459727441946) (lf 3288719377) (lf 3288719377)) (lf 9076798002144061571222) (lf 3195163)) (node (node (lf 112709673787531) (lf 88520215904270) (lf 112709673787531) (lf 112709673787531)) (node (lf 137451705696443) (lf 9224480053213180903534) (lf 137451705696443) (lf 137451705696443)) (lf 14967038159) (lf 3539297)) (node (node (lf 14295474329) (lf 141303620386890) (lf 14295474329) (lf 14295474329)) (lf 696325) (lf 1144046262788374702) (lf 1135039060579942512)) (node (node (lf 52231030431759) (lf 891802895568650252) (lf 52231030431759) (lf 52231030431759)) (lf 131405532684431) (lf 9372081034555501134042) (lf 9150422815860589019164))) (node (node (node (lf 1155205) (lf 9372026965513663807564) (lf 1155205) (lf 1155205)) (node (lf 16174686377) (lf 1126015363751493658) (lf 16174686377) (lf 16174686377)) (lf 14564270233) (lf 3309867)) (node (node (lf 43432789811215) (lf 10804936730) (lf 43432789811215) (lf 43432789811215)) (lf 16980091061) (lf 1810593) (lf 3309943)) (node (node (lf 47830836371463) (lf 738668413341253640) (lf 47830836371463) (lf 47830836371463)) (lf 14564270279) (lf 139104933028053) (lf 7527109330774125920272)) (node (node (lf 1319057) (lf 7305586271203111387150) (lf 1319057) (lf 1319057)) (lf 14027448465) (lf 2089087) (lf 6862999530218191224862))) (node (node (node (lf 92918464454789) (lf 725157614459142152) (lf 92918464454789) (lf 92918464454789)) (node (lf 65424633258007) (lf 945866983428735050) (lf 65424633258007) (lf 65424633258007)) (lf 999920078253867210) (lf 3473729)) (node (node (lf 26939175854093) (lf 111061681578058) (lf 26939175854093) (lf 26939175854093)) (lf 12819226783) (lf 16644636840) (lf 3441021)) (node (node (lf 963870386419859607) (lf 909817293809729544) (lf 963870386419859607) (lf 963870386419859607)) (lf 8634058123378647646346) (lf 136905775538359) (lf 8043492068447412797464)) (node (node (lf 12416524453) (lf 891795194289274902) (lf 12416524453) (lf 12416524453)) (lf 8043744303020015894674) (lf 1056881) (lf 9371927861033094037534))) (node (node (node (lf 122891) (lf 141298251169804) (lf 122891) (lf 122891)) (node (lf 12416639157) (lf 1126008766681628722) (lf 12416639157) (lf 12416639157)) (lf 14832853197) (lf 3391821)) (node (node (lf 1812127763) (lf 108862456250418) (lf 1812127763) (lf 1812127763)) (lf 2105529) (lf 138554573144268) (lf 1080971123422527516)) (node (node (lf 85232590957988797898440714) (lf 9076707886164538376200) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 61028331806791) (lf 16712130805) (lf 9150296715071022415900)) (node (node (lf 1417261) (lf 134150485327894) (lf 1417261) (lf 1417261)) (lf 47834326425623) (lf 3482023) (lf 9372080992216517935150)))) (node (node (node (node (lf 1597573) (lf 8043708259921224646714) (lf 1597573) (lf 1597573)) (node (lf 7583703085) (lf 137449960325146) (lf 7583703085) (lf 7583703085)) (lf 8120901719) (lf 3326235)) (node (node (lf 112709673787525) (lf 88520752578582) (lf 112709673787525) (lf 112709673787525)) (lf 4094124077) (lf 14966972575) (lf 3285391)) (node (node (lf 14295670917) (lf 1157560358258262098) (lf 14295670917) (lf 14295670917)) (lf 1468220762757857351) (lf 13577380161132323012656) (lf 5829873768000938803216)) (node (node (lf 999887088878010510) (lf 134151425589260) (lf 999887088878010510) (lf 999887088878010510)) (lf 8781650092566125265038) (lf 9298289549712696230074) (lf 9371864809538799108124))) (node (node (node (lf 1543577607) (lf 9372026969911710318676) (lf 1543577607) (lf 1543577607)) (node (lf 1378133375436873746) (lf 111061680865330) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 67626072694859) (lf 3195187)) (node (node (lf 81605370651179753903570950) (lf 141300800765978) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 8523341883) (lf 2105553) (lf 3473785)) (node (node (lf 100615582834835) (lf 1098956383530893320) (lf 100615582834835) (lf 100615582834835)) (lf 972891882211819656) (lf 1135043461982863572) (lf 8855274904083629555728)) (node (node (lf 98967590600869) (lf 891802895702867982) (lf 98967590600869) (lf 98967590600869)) (lf 16174948553) (lf 115457138711701987074490430) (lf 7527109338470707314718))) (node (node (node (lf 110512261243017) (lf 88519813251080) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819292311) (lf 1126010968523882570) (lf 12819292311) (lf 12819292311)) (lf 1126021967331868874) (lf 3293509)) (node (node (lf 44531361882121) (lf 115459727827026) (lf 44531361882121) (lf 44531361882121)) (lf 516145) (lf 1925323) (lf 3383707)) (node (node (lf 10330573028833030774792) (lf 1107975677414391816) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 5436448781) (lf 140204310421719) (lf 7822257240352062128152)) (node (node (lf 1450153) (lf 1125982378402201622) (lf 1450153) (lf 1450153)) (lf 1744981) (lf 2105585) (lf 8043618178033072422952))) (node (node (node (lf 614411) (lf 1157540562351046668) (lf 614411) (lf 614411)) (node (lf 12416622745) (lf 1098989373040967750) (lf 12416622745) (lf 12416622745)) (lf 14832738461) (lf 3277139)) (node (node (lf 5570256915) (lf 130852689133618) (lf 5570256915) (lf 5570256915)) (lf 9445588753034933305504) (lf 138554572898476) (lf 981891931754414110)) (node (node (lf 51129237069837) (lf 9224317867551502254088) (lf 51129237069837) (lf 51129237069837)) (lf 61028197556239) (lf 2056315) (lf 8043537106642709839900)) (node (node (lf 12684992677) (lf 8781541974282720559126) (lf 12684992677) (lf 12684992677)) (lf 119311441748167) (lf 3178761) (lf 8043618185729653817398)))) (node (node (node (node (lf 106662426919044) (lf 9150566947541339553850) (lf 106662426919044) (lf 106662426919044)) (node (lf 11879702701) (lf 16374972442) (lf 11879702701) (lf 11879702701)) (lf 8120901705) (lf 3490077)) (node (node (lf 112711552966797) (lf 141297310908438) (lf 112711552966797) (lf 112711552966797)) (lf 4094074909) (lf 729169) (lf 3441009)) (node (node (lf 954862087519223940) (lf 1157562559160598638) (lf 954862087519223940) (lf 954862087519223940)) (lf 118211393167559) (lf 1974449) (lf 6346391609265000529936)) (node (node (lf 1318945) (lf 134149814239244) (lf 1318945) (lf 1318945)) (lf 7583965261) (lf 1711438235534573628) (lf 9298140883638609985564))) (node (node (node (lf 4764917767) (lf 9372081016405773746266) (lf 4764917767) (lf 4764917767)) (node (lf 12416622757) (lf 135250937036850) (lf 12416622757) (lf 12416622757)) (lf 104576584825608357357895706) (lf 3326259)) (node (node (lf 113811198713999) (lf 16375881754) (lf 113811198713999) (lf 113811198713999)) (lf 4228243487) (lf 16242262210) (lf 3219847)) (node (node (lf 118209782161559) (lf 7305586267904576503816) (lf 118209782161559) (lf 118209782161559)) (lf 1486237360290619402) (lf 1135043461982617780) (lf 9371864802941729341456)) (node (node (lf 12282355881) (lf 134151425605646) (lf 12282355881) (lf 12282355881)) (lf 1522263958689046546) (lf 9445881521099734106334) (lf 9150422816960100646942))) (node (node (node (lf 900812294652502148) (lf 1107974028146950152) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825655861) (lf 1126015366570393682) (lf 3825655861) (lf 3825655861)) (lf 6241869853) (lf 3260743)) (node (node (lf 114908697059465) (lf 130852890615918) (lf 114908697059465) (lf 114908697059465)) (lf 1564849) (lf 16175161549) (lf 878297595318222876)) (node (node (lf 17044376608787) (lf 134149545803784) (lf 17044376608787) (lf 17044376608787)) (lf 14832738507) (lf 1144050661371822294) (lf 9372026936926361485336)) (node (node (lf 11879653541) (lf 945846091768283158) (lf 11879653541) (lf 11879653541)) (lf 14832804051) (lf 3260675) (lf 9298140892434703007788))) (node (node (node (lf 111060205011083) (lf 1107974028415385612) (lf 111060205011083) (lf 111060205011083)) (node (lf 67624059232283) (lf 1126034060549767238) (lf 67624059232283) (lf 67624059232283)) (lf 6376054863) (lf 3359067)) (node (node (lf 14161207443) (lf 137449758998578) (lf 14161207443) (lf 14161207443)) (lf 5704884297) (lf 62129856700463) (lf 981891933633462330)) (node (node (lf 10478164998020239958028) (lf 7305550241306580729868) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 131405666967751) (lf 69827243499579) (lf 9371720694350722990108)) (node (node (lf 1433647) (lf 8781559988681230073878) (lf 1433647) (lf 1433647)) (lf 122609976631495) (lf 3244303) (lf 9371900852629469298742))))) (node (node (node (node (node (lf 155653) (lf 9372080996614564446262) (lf 155653) (lf 155653)) (node (lf 16040452239) (lf 11006263322) (lf 16040452239) (lf 16040452239)) (lf 122609976533143) (lf 3277079)) (node (node (lf 42334217805837) (lf 90170759168014) (lf 42334217805837) (lf 42334217805837)) (node (lf 12752224443) (lf 1126034060818202698) (lf 12752224443) (lf 12752224443)) (lf 14967070927) (lf 3473761)) (node (node (lf 14295474323) (lf 1157540566511796298) (lf 14295474323) (lf 14295474323)) (lf 696397) (lf 140203773485231) (lf 963886881576763476)) (node (node (lf 17044242358287) (lf 891789696731136012) (lf 17044242358287) (lf 17044242358287)) (lf 131405532717199) (lf 140204713140467) (lf 7527109337371195686940))) (node (node (node (lf 9463472261) (lf 9372026963314640552008) (lf 9463472261) (lf 9463472261)) (node (lf 11879686289) (lf 134153975185434) (lf 11879686289) (lf 11879686289)) (lf 16711885015) (lf 3195179)) (node (node (lf 7527046286980976582788) (lf 1157560354231730198) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 12685107381) (lf 1810649) (lf 3211639)) (node (node (lf 47830836387863) (lf 7748263089678137262088) (lf 47830836387863) (lf 47830836387863)) (lf 1646665) (lf 16577880275) (lf 6862999522521609830416)) (node (node (lf 1319071) (lf 9224263826554996965388) (lf 1319071) (lf 1319071)) (lf 14027448525) (lf 16980598973) (lf 6862963501421172195358))) (node (node (node (lf 40134926082057) (lf 17248976929) (lf 40134926082057) (lf 40134926082057)) (node (lf 1499191) (lf 134153707487302) (lf 1499191) (lf 1499191)) (lf 138003676356811) (lf 3375425)) (node (node (lf 927837191354310794) (lf 11007172658) (lf 927837191354310794) (lf 927837191354310794)) (lf 12819292335) (lf 16644964552) (lf 3375485)) (node (node (lf 819742003801809042) (lf 1125974681820807176) (lf 819742003801809042) (lf 819742003801809042)) (lf 129206375243915) (lf 1684412239320891446) (lf 8043483061248158040088)) (node (node (lf 1333096279248805896) (lf 9224480000436622770190) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 133605361377491) (lf 1056895) (lf 8855419026968287068190))) (node (node (node (lf 106507) (lf 88520081489932) (lf 106507) (lf 106507)) (node (lf 3825541145) (lf 137455329378426) (lf 3825541145) (lf 3825541145)) (lf 6241755165) (lf 3260747)) (node (node (lf 7674638256168252850312) (lf 141303754293366) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 2105533) (lf 16980517037) (lf 954870333855924252)) (node (node (lf 50031738740763) (lf 7748542312855034740744) (lf 50031738740763) (lf 50031738740763)) (lf 990906280989769868) (lf 2039929) (lf 7526983236581629083676)) (node (node (lf 163830319906826) (lf 891795194289471510) (lf 163830319906826) (lf 163830319906826)) (lf 65426915254343) (lf 3350935) (lf 8855419035764380090414)))) (node (node (node (node (lf 1161938600137375748) (lf 9298077849736501100602) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7583703087) (lf 130852890460186) (lf 7583703087) (lf 7583703087)) (lf 9076798002144061472918) (lf 3244315)) (node (node (lf 95118293049483) (lf 945844441963970574) (lf 95118293049483) (lf 95118293049483)) (lf 16778756283) (lf 17114587351) (lf 3211631)) (node (node (lf 14295441541) (lf 1107996569813041226) (lf 14295441541) (lf 14295441541)) (lf 1459212463857270788) (lf 1080995317913600174) (lf 1144046259834699888)) (node (node (lf 86441664369572614550798358) (lf 909817294078165004) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8781650092566125297862) (lf 9372081034555501134010) (lf 9297996768450533867548))) (node (node (node (lf 11074117765) (lf 9372081008709192351820) (lf 11074117765) (lf 11074117765)) (node (lf 16174686353) (lf 1126030756914511898) (lf 16174686353) (lf 16174686353)) (lf 1794139) (lf 3326251)) (node (node (lf 43433863553039) (lf 17247387674) (lf 43433863553039) (lf 43433863553039)) (lf 12684992669) (lf 1777873) (lf 3408249)) (node (node (lf 47832447049751) (lf 639585917232857096) (lf 47832447049751) (lf 47832447049751)) (lf 119310502125705) (lf 139104933028021) (lf 7822257235954015617040)) (node (node (lf 99517413531813) (lf 90169483149326) (lf 99517413531813) (lf 99517413531813)) (lf 14027432137) (lf 69827243729007) (lf 8043591150937750011934))) (node (node (node (lf 92919001391241) (lf 88519813054472) (lf 92919001391241) (lf 92919001391241)) (node (lf 11437512784544570728470) (lf 1071967772995338314) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 1126021967399051474) (lf 3506497)) (node (node (lf 44531361898509) (lf 141300801503306) (lf 44531361898509) (lf 44531361898509)) (lf 17114325167) (lf 136355549610152) (lf 3473789)) (node (node (lf 963870386419851410) (lf 945846090828759048) (lf 963870386419851410) (lf 963870386419851410)) (lf 8634058124478159274122) (lf 140204444672215) (lf 7379517368183718068248)) (node (node (lf 11342749833) (lf 909809593067192342) (lf 11342749833) (lf 11342749833)) (lf 8929188018558074372242) (lf 2105599) (lf 9372026940224896368670))) (node (node (node (lf 5033287691) (lf 88520081686540) (lf 5033287691) (lf 5033287691)) (node (lf 12416639145) (lf 1071967769371164722) (lf 12416639145) (lf 12416639145)) (lf 14832853149) (lf 3457357)) (node (node (lf 3422740499) (lf 111061479538738) (lf 3422740499) (lf 3422740499)) (lf 1450145) (lf 138554573144236) (lf 1135014318951071772)) (node (node (lf 85232590957989897410068490) (lf 9224281838754483224584) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 52232104534087) (lf 16712114393) (lf 9297870667660967264284)) (node (node (lf 1351112876781576204) (lf 1107967979624480790) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 65426781003799) (lf 3514795) (lf 9371765743541136310324)))) (node (node (node (node (lf 1204363) (lf 9371873833230728282170) (lf 1204363) (lf 1204363)) (node (lf 3288670225) (lf 108856349179930) (lf 3288670225) (lf 3288670225)) (lf 5973385289) (lf 3375389)) (node (node (lf 95118293082253) (lf 90170759233558) (lf 95118293082253) (lf 95118293082253)) (lf 4094124061) (lf 17114587295) (lf 3309935)) (node (node (lf 810733705035399300) (lf 1157562557281550418) (lf 810733705035399300) (lf 810733705035399300)) (lf 1468216364308684806) (lf 1657395039200477232) (lf 6862891436130552741904)) (node (node (lf 999903581619609750) (lf 1107975677682827276) (lf 999903581619609750) (lf 999903581619609750)) (lf 5436465225) (lf 9372076526007534436538) (lf 8043735265026314502172))) (node (node (node (lf 4764803079) (lf 9372026971011221946454) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 115459727441970) (lf 1482805) (lf 1482805)) (lf 50033349713947) (lf 3227955)) (node (node (lf 81605370723237347941498886) (lf 115459526115354) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 4228309039) (lf 1712289) (lf 3506553)) (node (node (lf 118207768879251) (lf 9076437670186895654920) (lf 118207768879251) (lf 118207768879251)) (lf 1663051) (lf 1135043461982863540) (lf 9297996761853464100880)) (node (node (lf 94569275629700) (lf 909817294212382734) (lf 94569275629700) (lf 94569275629700)) (lf 14027399313) (lf 140204578889967) (lf 7896044219945569435678))) (node (node (node (lf 756688309946753156) (lf 891801246032773128) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16577454263) (lf 1071972171041849426) (lf 16577454263) (lf 16577454263)) (lf 1810525) (lf 3342661)) (node (node (lf 82209907429036952849072140) (lf 141301338374226) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 466993) (lf 16846282987) (lf 3441023)) (node (node (lf 10268893321) (lf 1125990075923906568) (lf 10268893321) (lf 10268893321)) (lf 12249052440094493458444) (lf 140204310421687) (lf 7896044216647034552344)) (node (node (lf 12416524425) (lf 90170020216854) (lf 12416524425) (lf 12416524425)) (lf 134704738771155) (lf 3162371) (lf 9372026945722454507560))) (node (node (node (lf 9597722763) (lf 1157555955514064908) (lf 9597722763) (lf 9597722763)) (node (lf 16711622837) (lf 9076707920249398837318) (lf 16711622837) (lf 16711622837)) (lf 1826911) (lf 3293523)) (node (node (lf 5570453523) (lf 141303216980018) (lf 5570453523) (lf 5570453523)) (lf 1630403) (lf 1957999) (lf 1135014319085289502)) (node (node (lf 10478164982626875817996) (lf 9076870015751124008968) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 61029271330887) (lf 69827377979483) (lf 6862963500321660567580)) (node (node (lf 11611185293) (lf 1098987170796453910) (lf 11611185293) (lf 11611185293)) (lf 119311441748119) (lf 3211529) (lf 9371783759039157452854)))) (node (node (node (node (lf 1089541) (lf 9298140900131284402234) (lf 1089541) (lf 1089541)) (node (lf 11879702697) (lf 909835981346619418) (lf 11879702697) (lf 11879702697)) (lf 5973286937) (lf 3359007)) (node (node (lf 6346382602072256233604) (lf 945844442500841494) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 8389107765) (lf 106390194915959185433296928) (lf 3457393)) (node (node (lf 954862087519273092) (lf 137455329353850) (lf 954862087519273092) (lf 954862087519273092)) (lf 963883583378350274) (lf 16577896691) (lf 6862900443329807499280)) (node (node (lf 270367) (lf 1125976880844259340) (lf 270367) (lf 270367)) (lf 5436448785) (lf 14020102025499227422780) (lf 9371927859933582409756))) (node (node (node (lf 1122313) (lf 9372063014101892137072) (lf 1122313) (lf 1122313)) (node (lf 12685058213) (lf 137449960325170) (lf 12685058213) (lf 12685058213)) (lf 121510733439179) (lf 3391797)) (node (node (lf 783713206245908618) (lf 17248976922) (lf 783713206245908618) (lf 783713206245908618)) (lf 8523341855) (lf 16712081609) (lf 3244411)) (node (node (lf 100615985488019) (lf 9224047651573859532808) (lf 100615985488019) (lf 100615985488019)) (lf 120410416455883) (lf 2023543) (lf 9372026932528314974224)) (node (node (lf 1425576) (lf 1107975677817045006) (lf 1425576) (lf 1425576)) (lf 1522266157712302098) (lf 9445881521099733975230) (lf 9297996769550045495326))) (node (node (node (lf 900812294652559497) (lf 1125988426656464904) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639543) (lf 134156391841902) (lf 8120639543) (lf 8120639543)) (lf 6241820749) (lf 3293511)) (node (node (lf 97316510998665) (lf 141303217422446) (lf 97316510998665) (lf 97316510998665)) (lf 1564833) (lf 16175161517) (lf 878301993364799516)) (node (node (lf 32437673631771) (lf 1125974681821003784) (lf 32437673631771) (lf 32437673631771)) (lf 121509793849485) (lf 1144050661371822262) (lf 9372080980121890029592)) (node (node (lf 12416524453) (lf 1071946881334886422) (lf 12416524453) (lf 12416524453)) (lf 16443416787) (lf 3285391) (lf 9372026947921477763116))) (node (node (node (lf 1155085) (lf 1157560353560641548) (lf 1155085) (lf 1155085)) (node (lf 3959840795) (lf 9224480031222948347974) (lf 3959840795) (lf 3959840795)) (lf 8523604055) (lf 3318163)) (node (node (lf 10537345171) (lf 141304022384690) (lf 10537345171) (lf 10537345171)) (lf 630857) (lf 69826438094895) (lf 1135014320964337722)) (node (node (lf 12684861581) (lf 738672811656265740) (lf 12684861581) (lf 12684861581)) (lf 114912858267791) (lf 1702429936701104186) (lf 9371729701549977747484)) (node (node (lf 7449600047) (lf 1098989369819742230) (lf 7449600047) (lf 7449600047)) (lf 122609976631447) (lf 3293455) (lf 9371909859828724056118))))) (node (node (node (node (node (lf 90119) (lf 8043681238323460374586) (lf 90119) (lf 90119)) (node (lf 1071961176731410574) (lf 108862657576986) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 135804116066455) (lf 3408153)) (node (node (lf 81000834017446539126980612) (lf 90169483993102) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 137451705696443) (lf 9224480033421971603530) (lf 137451705696443) (lf 137451705696443)) (lf 17114587355) (lf 3490145)) (node (node (lf 14295670931) (lf 1157555959674814538) (lf 14295670931) (lf 14295670931)) (lf 5704884229) (lf 140203773255855) (lf 1135023667417153620)) (node (node (lf 52228882915351) (lf 1125976880844062732) (lf 52228882915351) (lf 52228882915351)) (lf 131406606491847) (lf 140204578791643) (lf 8043618171436002656284))) (node (node (node (lf 1122437) (lf 9371873843126332932172) (lf 1122437) (lf 1122437)) (node (lf 16174686381) (lf 1126010965704917018) (lf 16174686381) (lf 16174686381)) (lf 14564368585) (lf 3244331)) (node (node (lf 1171471) (lf 1125988427595989014) (lf 1171471) (lf 1171471)) (lf 12685107373) (lf 1810641) (lf 3252619)) (node (node (lf 47832447000599) (lf 1098955284019249160) (lf 47832447000599) (lf 47832447000599)) (lf 4899528713) (lf 16846315731) (lf 9371765723749927010320)) (node (node (lf 1319069) (lf 1098989369148653580) (lf 1319069) (lf 1319069)) (lf 14027448521) (lf 16980549821) (lf 7527046288075924013086))) (node (node (node (lf 79791760605864921497911300) (lf 725156514947497992) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772796951) (lf 1107994370991112262) (lf 31339772796951) (lf 31339772796951)) (lf 138003407855819) (lf 3408193)) (node (node (lf 1187857) (lf 17248321586) (lf 1187857) (lf 1187857)) (lf 12819292319) (lf 16644964520) (lf 3391869)) (node (node (lf 963857191877664914) (lf 90169080692744) (lf 963857191877664914) (lf 963857191877664914)) (lf 8043708269824413548682) (lf 1684415537855774774) (lf 6862900447727854010392)) (node (node (lf 1333096279248805896) (lf 90170020020246) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 133605092909203) (lf 1056893) (lf 9150566932148176764958))) (node (node (node (lf 5033271307) (lf 141296639623180) (lf 5033271307) (lf 5033271307)) (node (lf 8120639529) (lf 1126035157779693686) (lf 8120639529) (lf 8120639529)) (lf 8389369885) (lf 3293515)) (node (node (lf 7674638256168252833928) (lf 137449960644730) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1515697) (lf 16174915757) (lf 963877533110681628)) (node (node (lf 85231410240267290920763402) (lf 8781559980984648679432) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1695823) (lf 13872528070710259286072) (lf 8043492070646436053020)) (node (node (lf 163831125213194) (lf 909809593067388950) (lf 163831125213194) (lf 163831125213194)) (lf 65427317907539) (lf 3416479) (lf 9371927869829187059758)))) (node (node (node (node (lf 1138821) (lf 9371864826031473524794) (lf 1138821) (lf 1138821)) (node (lf 3288703017) (lf 16375906330) (lf 3288703017) (lf 3288703017)) (lf 5973401685) (lf 3277083)) (node (node (lf 112710479093899) (lf 134151224279054) (lf 112710479093899) (lf 112710479093899)) (lf 16778772667) (lf 14967038111) (lf 3244399)) (node (node (lf 14295670937) (lf 1157555960211685458) (lf 14295670937) (lf 14295670937)) (lf 1630279) (lf 1144046262788145326) (lf 1144052856904466556)) (node (node (lf 86441664369572614550798350) (lf 945846091097194508) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 8191291231262545068174) (lf 9372081034555501002938) (lf 9371783744745506291740))) (node (node (node (lf 1351813) (lf 9372026966613175435342) (lf 1351813) (lf 1351813)) (node (lf 1378131176279400466) (lf 137455329034266) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 67626206978075) (lf 3391789)) (node (node (lf 43432789794823) (lf 108862456250394) (lf 43432789794823) (lf 43432789794823)) (lf 1564735) (lf 2105561) (lf 3424633)) (node (node (lf 84023517546408279781031942) (lf 7305550239107557474312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 13490512009) (lf 136905641074869) (lf 7896044212248988041232)) (node (node (lf 95119098552453) (lf 945833992576516110) (lf 95119098552453) (lf 95119098552453)) (lf 16174948557) (lf 115457138711704186634616894) (lf 7379517371482252951582))) (node (node (node (lf 110511187435657) (lf 90170759118856) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639127) (lf 134153975922762) (lf 12416639127) (lf 12416639127)) (lf 1126021967399051466) (lf 3522881)) (node (node (lf 26939175854089) (lf 115459727441953) (lf 26939175854089) (lf 26939175854089)) (lf 17114325151) (lf 1958123) (lf 3506557)) (node (node (lf 1253401) (lf 1071946880395362312) (lf 1253401) (lf 1253401)) (lf 1679437) (lf 140204444672183) (lf 9371765728147973521432)) (node (node (lf 1384613) (lf 1071939182068449302) (lf 1384613) (lf 1384613)) (lf 8929206032956583854226) (lf 2105597) (lf 9372080983420424912926))) (node (node (node (lf 221195) (lf 891801246301208588) (lf 221195) (lf 221195)) (node (lf 16711622839) (lf 134156391399474) (lf 16711622839) (lf 16711622839)) (lf 14832804045) (lf 3195219)) (node (node (lf 5570224147) (lf 115459526115378) (lf 5570224147) (lf 5570224147)) (lf 2105521) (lf 131957100478636) (lf 878304192522305566)) (node (node (lf 1286173) (lf 8781596009781667708936) (lf 1286173) (lf 1286173)) (lf 61028197556295) (lf 16712114361) (lf 9371657643955939688476)) (node (node (lf 11879686309) (lf 1125982378402398230) (lf 11879686309) (lf 11879686309)) (lf 65426780905495) (lf 3547567) (lf 8043618184630142189620)))) (node (node (node (node (lf 1597579) (lf 8043735281518988918842) (lf 1597579) (lf 1597579)) (node (lf 7583703081) (lf 111055640870938) (lf 7583703081) (lf 7583703081)) (lf 8120901717) (lf 3391773)) (node (node (lf 112711552868493) (lf 141298251251734) (lf 112711552868493) (lf 112711552868493)) (lf 8389107771) (lf 778329) (lf 3375473)) (node (node (lf 954848893111255172) (lf 134156391817326) (lf 954848893111255172) (lf 954848893111255172)) (lf 1468220762355195910) (lf 1974511) (lf 8043483056850111528976)) (node (node (lf 999903581619609742) (lf 1125990076192342028) (lf 999903581619609742) (lf 999903581619609742)) (lf 7583965263) (lf 2072701) (lf 8855419025868775440412))) (node (node (node (lf 1543626759) (lf 9372081014206750490710) (lf 1543626759) (lf 1543626759)) (node (lf 1387141674337476658) (lf 130852890460210) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 67626072694811) (lf 3277107)) (node (node (lf 81605370723245044522893318) (lf 141301337702426) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 4228309023) (lf 9445732885817342951584) (lf 3539321)) (node (node (lf 100615985504407) (lf 9224011622776840503304) (lf 100615985504407) (lf 100615985504407)) (lf 1486230763086635018) (lf 1117027414004367540) (lf 9371783738148436525072)) (node (node (lf 98967322140804) (lf 945846091231412238) (lf 98967322140804) (lf 98967322140804)) (lf 16174948497) (lf 140204578824383) (lf 8043618172535514284062))) (node (node (node (lf 900803498022609028) (lf 945844441561317384) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16577388695) (lf 134154512793682) (lf 16577388695) (lf 16577388695)) (lf 6241869901) (lf 3211591)) (node (node (lf 82209907429036952849055752) (lf 130852890460193) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 96718788214909369626001440) (lf 16040943819) (lf 1135014318145765392)) (node (node (lf 12416393353) (lf 891787497708077064) (lf 12416393353) (lf 12416393353)) (lf 14027432139) (lf 135805995245751) (lf 8043618169236979400728)) (node (node (lf 1515689) (lf 891802896239738902) (lf 1515689) (lf 1515689)) (lf 14564368595) (lf 3195139) (lf 9372080988917983051816))) (node (node (node (lf 13624254603) (lf 134151224262668) (lf 13624254603) (lf 13624254603)) (node (lf 16711622825) (lf 9224281872839343685702) (lf 16711622825) (lf 16711622825)) (lf 8523604059) (lf 3342675)) (node (node (lf 1237139) (lf 16375881778) (lf 1237139) (lf 1237139)) (lf 1663171) (lf 69826572574799) (lf 1135014320695902262)) (node (node (lf 10478164998020239958042) (lf 1126034056389017608) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 61028197523471) (lf 69827377979451) (lf 8043555121041219354652)) (node (node (lf 12684992653) (lf 9076689879462610255894) (lf 12684992653) (lf 12684992653)) (lf 135804250415303) (lf 3244301) (lf 7896107283534492270646)))) (node (node (node (node (lf 872488965) (lf 9371927876426256826426) (lf 872488965) (lf 872488965)) (node (lf 11879702673) (lf 1071965570347876378) (lf 11879702673) (lf 11879702673)) (lf 8120901657) (lf 3408159)) (node (node (lf 7526974222789667537028) (lf 1157540563022135318) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 4094009373) (lf 1827037) (lf 3482023)) (node (node (lf 1237015) (lf 141304023384186) (lf 1237015) (lf 1237015)) (lf 113263121064130) (lf 16846332147) (lf 7526983229984559317008)) (node (node (lf 270365) (lf 7453376395475658784780) (lf 270365) (lf 270365)) (lf 7583965257) (lf 1711438235534327868) (lf 9372026939125384740892))) (node (node (node (lf 40133315338245) (lf 9372081028500401651824) (lf 40133315338245) (lf 40133315338245)) (node (lf 134702859460773) (lf 909835987386449990) (lf 134702859460773) (lf 134702859460773)) (lf 138003542139091) (lf 3424565)) (node (node (lf 927828394321764490) (lf 135250735710234) (lf 927828394321764490) (lf 927828394321764490)) (lf 12819325111) (lf 16712081577) (lf 3277179)) (node (node (lf 118208171532435) (lf 90169080496136) (lf 118208171532435) (lf 118208171532435)) (lf 113813212455051) (lf 66528440148023) (lf 9372080975723843518480)) (node (node (lf 1491112) (lf 1125990076326559758) (lf 1491112) (lf 1491112)) (lf 1522266157846519826) (lf 9445881521099197104318) (lf 9371783745845017919518))) (node (node (node (lf 1138699) (lf 725157614727577612) (lf 1138699) (lf 1138699)) (node (lf 3825639465) (lf 1108016361223667822) (lf 3825639465) (lf 3825639465)) (lf 8389369941) (lf 3342663)) (node (node (lf 114908697043081) (lf 16375906465) (lf 114908697043081) (lf 114908697043081)) (lf 2105535) (lf 16980467885) (lf 878304192388087836)) (node (node (lf 50029859676187) (lf 1098987169856929800) (lf 50029859676187) (lf 50029859676187)) (lf 13758980237) (lf 1117028513516011702) (lf 6198817663272125448220)) (node (node (lf 11342749833) (lf 134151425671190) (lf 11342749833) (lf 11342749833)) (lf 1098999269854716114) (lf 3293443) (lf 8043618181331607306286))) (node (node (node (lf 24740957921293) (lf 1125988426924900364) (lf 24740957921293) (lf 24740957921293)) (node (lf 8254873651) (lf 9076870052035007725642) (lf 8254873651) (lf 8254873651)) (lf 6376054815) (lf 3375457)) (node (node (lf 12147957907) (lf 909835987185123398) (lf 12147957907) (lf 12147957907)) (lf 5167980549) (lf 1648386740299874350) (lf 1135017070347386952)) (node (node (lf 14832345229) (lf 7305586270103599759372) (lf 14832345229) (lf 14832345229)) (lf 122609439695047) (lf 13946306041455445753914) (lf 8043591149838238384156)) (node (node (lf 7449468943) (lf 9224443976037650251798) (lf 7449468943) (lf 7449468943)) (lf 135804116164807) (lf 3408145) (lf 9371927874227233570870))))))
set_option maxRecDepth 524288 in
private def p19335 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174c41e8053009a209439e8211031502262e785cd0ba620fc233819d00fa2b7c30b85e70bfe01d401e82ef05be0224048873d012a0e7406b820b0fd21ae4103418b8ba617342e7883f08ce0e842e1841b033e1a0424e847f106a191c2ff82a3095e0bac06b80d5007a010c0c5875b05ae2bc412e813b02110cfe2e985cd096612a417882ef05ca0d941a18079067e20e40718181163620bc39e879f0f9a02ac0af8882967b170c363859e967709a42b381530d6a2ce63448608966301e400d4adf854605ea482c0f9079923562e985d10b9e14cc25c84ec905b174c2e784ec8cff187433f482b80ea2c6a369c6970c3b1b4c30e48298a8e1a9631986bb0d491fe610987f8904f03d42e885cf0b9a14742ad855d0a6a0f841228235100b0eec560822e900317442e68800900717442e6855c9003101c2ad47fd83be06da3fdc08900351fe631786f985de0bd42e985d10b9e12cc25082e505be13cc37c84eb0d7213442698241097207e455f85330056041c00d80750722081c19181c107c2091446388e9119a23543fac43316451f8e29f8834822317442e78535022214ca357c49d0ad22c3c34146498ba2173c08281030a7518be2e985d1096612bc19984c48427174c2e881d9098d07b610982a103da145456f862e8bd30b5c32485e90d5e15a23e8c5c30d5a15a23c9c241005e06e23c0c4b305e20bbc02880e68e9f174c2e8849b839e131a04ac49b012a173c2e984f30ba212640d684c68937025424d84990e4f073c0db44998b9e174c24c84f28df3174c2e885cf0a6a12e4275469b8c2e1b2430340958b9e174c279807d0b9a20ac2e184b309420bbc16f84eb0d721344269869b0f26025439d81a304320e8c28a86a10bda180406a80a7040e0e443f180ad104d1a6e2e685cf105a170c25484a105ca0b7c0cf84670546167c36785ed0c3605e4145844f101e058441445eb8bd61a7224dc5cf0ba613cc015802f09330bbc17281f88217105c2b441098fea17342e888030ba620042e788050b8612bc25484a109da13ac37c81090932126c2098417083e1ff43fd874f07be042c08787810a6a0a8c28e859f08161b1c0aa85e716621a6439382190a290e7e21c8904821317342e888030ba620042e788050b8612cc17882ef02121e040cf846705462cdc2cf82d504ce09a436386cf0fa21d3c2f385ed0d32186c28a817b073e0e8c03e87f90e4e014c07341098ba6173c3fa84eb09da17342e888031002170c59c85690d5a1abc35a85e70bd217b4363869b0c1204243a781a102a600f459887270fdb08641d185148213173c2e688050b86042c08487fb0fda117c14e859e967309a4131874f02121fb259bc2a308ce15a42cf86ad166b1b243634b3189660bc41778b309667174c2e884c69663025c0734b2f8a422afa329c67d0ca52cae2e885d309891be63fa85cd0df20b9416f87ff0976149c59547ff8a4212ea3fac7f50ffe13442e682e505be2caa3ffc4b9163d1fd62e885cf0fea12e429a88e08feb12e42e885cf05d60b943fa853304851fd626884d30b9e173440284a909420b9416f81110f020a2c22787f50ffe2cb60b0857911852cae14387f511f3247c13f88f8965303dc0ca4b2782ee2c9630d85ed0d9e167a591c27f158703d456146b98ba6173c26784ea8ce70efc2f9c00d0ce61a4c2ed45d5801a01242ea86b90be52c862008322963f17442e782410a691de62e68491096d1dd63ba829705261de23bac77505421e32191c2f506452c761d6833296370b7c25081969633147c25d4b178cae0c5a58ac64705ad2c4e28e855c832706940c94b1184fe08ca345c5ef0d152c3e2f486ae88e7069c239809b03011a1e2f6868709391b4636986d08c071aec3014b0d94b610d45294b0b8d9218f2584c3bd02da19c4306c6a70c192c1e26884f090d721ac43482f2960b088c15481ad03f12c0e47388e905e52c060d48af1095e0bca31fc6b10c7d2bfe29184ba95fb0aa411182f295f7134425d4af98912112a11dc2bf0509072e11d81cb036d2bde26a84ba95eb183c579c6930c512ab619b8aad03cd2bc60d4815895df198c3384aed8cfa1b02575c0b715d32b9c32c4ae385462b8a573c6a70bf516ce2e2847d0b650c7617a831c95cb17142d94ae38b8e119c16b817b0c8e2b8636486168c970b5c34e869f0c951776002800302da183c2ee866506752b7e364869895bb19c435ec6a70d7918c630c85eb0c6207b256dc5e70c5e07b2302c6930c09197633e865c95b30cec56bcaad03d12b5655b860c8bcb179431645e18c56177e00685e10bbd2b4e19d8aad152d2a8655083148c1703ac0c2816d016e182c2fcc6bb0bf12b46200814c959f00bc00d4acd877e0c64565c6570d7619ba331c6a70cc52b261188ac1077919d633e8674958f1a4c3394ac581ee006a561c3bf04662b0633a867d0c712afe2e885cf07ba14ca55ec6930c6d2aee19c8ab9801a198c55bc6a70bb12ad606c8ab380ea0302558c07306712abe17282df05092ab63158aab8cfa199a554c07106752a9e1b78aa586762a8e18c8aa19526198254fc5d10b9a0ffc2ad4a9d84fa08ca54dc10d00351f962e985cd0fca1f9c27b833a953301d400d4a9780de07a254ac62b03d12a4e35d86568c4f1a9c3134a9188020f42547c36f06312a3607983be913f03d40768257113d) (ReplayFast.packedGroup 6 0x12cc17782df05a2082c40f810101c62c6c39b87bf02be219c4418081015602a404a88150216081c1c080ca820301ec08082f50706134c1a6429d85ea03ec2908a908417082c141829c85a3173c2e687a10f3a1e3c2bc820b053b09f447e425d8b9e1734044424d8b9e173425484a1089e112c26885270b1908562e681390417230c13f88ac80f701ec03c810080f7174c2e7813700f604141a284ec838b0e8c10c81c50d8e179c34c8514838b173c2e687a10b8612a4250859f0b3611642b9844f0f39062e3258514827305840ae87ca826f0bbc17281118e9e07e2085c5cd02161df2087c28303cd042e2e785cd0fd61f9c59687e0820312cc25483650ff1033612081f8811313442c8404d8b9a174c178808909520b9402681810f3d013608080cd009a047c04485d30b9a12cc25484a105e20b7c0ca87cd02ba057c4108839089e112c2c48abf10f2242c1b28351012904062e685d30b9e20fc1518467033e170c59340d183f213b2066c3350ba6173406688390b9a174c16f84a1009a047c17881950f9a11e40af85cf107e0a8c233819f05ca05dc30a85f10cf610ec2b98579031503362e785cd0ba620fc1518467033e170c59385cd0ba60b7c250804d023e0bc40ca87cd05ca061c0ae8821019a20cc0858573051503362e685d305be1284026811f05e206543e6815d10420344066875b030a0434080807906861fe44484101820217342e9870d003503362e685d305be1284026811f05e206543e6870d095e0494091883502120f04066840a820317342e982df0942013408f82f1032a1f340ae8821030e173c41f82a308ce174441e85c3095e0b941448573088e042c419810702021fc43ad8263083e04942ce88350d8e102c2f3853d0d5a159a085c5cf0b9a174c41f82a308ce067c04485d1107a170c25982f105de105c2ce86c70d9e179c2f686070d02186c24e8adf06a6025419e882f07320e5439e882501ce1e04027803d0faa1d6c1338152820b174c2e784f281a30b9416f84d9051503362ab84ba819712cc2548364809b174c2e685cf107e0a8c02685e70d8e119c2e1859e811b0a8c233819f02f501362e685d3033e174441e8607009a1d6c20f826902a101362e685d3011a1fc435685d1107a173c17582df009a043c4518833082e032c12e810904b2147429940cb85d6228c16f85cd0ba2174c41e85c30ace14f412c8109165e082a026c0890b9a17442e984b305e20bbc065873d01ce013402784cc819717342e885d3107a032c41a84130d02187c2e7883f08ce067c04485c3020a0b4412e8109026e05543e6847f093a064406880cd1091041635685cd0ba6174441e80cb106a104c08286470b9e20fc151819f0b860b9416f82d70ace14fc08481370f9a0ac41428820820b0b542e685d10ba620f42e18568819717342e9808d0fe21ab42e8883d0b8604ec084825d021e042c419408d8c8e187c30385cf0b9a174c41f82a3033e02242e8883d0b8612cc17882ef04c602343ad8105092e104c20b841b106a20cc4128101038a04e409d87cd02120adc16b8191014e038c39e80cb0221071604485d30b9a1c34451810d0ff20cfc00d40cb8ba6173425782eb05a6085406587d50322014c3e6813915e104462e685d30ba220f4082841b104a104c41a84970c0e02343ad82630c8e187c2e7883f0546067c04485c310c604e409d87cd02120adc16b8191042a033c3ea8053109104162e685d30ba220f413187d0811b098c0cf841f02a102262e785cd0ba620fc2e8883d00fa02243ad81a1083e09a4082824d020a17342e9802b0e1a023400d80f70c92228a082c5cf0b9a174c41f85d1107a07143e680890eb609a420f807d0b860bac16f811f0246042412c853d0ace1ab42f38617022204143cf41118342119c56f41058b9a17442e9883d01121d6c134841f0b86173c41f81110fe2047c0e287cd0246042417582df04b214f42b386ad0bce1b1c31e829d00561c341728237011a006c3248105117a20cc22f859d0ae60a040c545ef82820c8a088c2eb02220b943a78242822317342e981c50f9a174441e80890eb609a420f85cf107e170c17582df048217fc44b81230212096429e851d0ace1ab42f381110bdd17fe3fc802b0b9a17442e9883d01121d6c134841f0342173c41f870d023e03dc0a8801b0c0e023c2f385ef8f3e119c1518b3c874317442e68b12841717342e885d3107a12bc25088a508161f8a0e2c20b0b9a174c386802b038a006a126c79f08ce2b7c34d815084170bc441541c589420bc416f8b2883170a2441041358c1217b435a85688267133c28440fd899e142a044c07d011203f401585d30b9a173c41f870d0b86006c046879f0263067c23382a3164a2b7a07ec11f0ba617342e8883d0b8604c409a81330f9a20d408484130a7e097415b85670d6e09342f7864081130bbc17582e505be0224580408d8b9e174c0464089804a01f42e985cd0e1a022400d82f10b9e17342e9883f0ba2170c25484a105be03e408080ff01fa065441987f10a761e7c3e6845f053a211456f88bd0c36057c2f688390d9e11342b9859c81130bc42e785cd0ba6128416f807503321f34044879f011b023c04684f28113067401e807d0b9e17342e9883f0ba220f42338adf0c2e179c31080890fba062c3ea8267041e07120c5c5cd0ba2)) (q (ReplayFast.packedGroup 6 0x19b62ef8639045d08f611e81b88cd700ec18b4667804224e232bc3e907da275a328c2450381193e1f083670645193621a831f06420d9c1f0864b86762bbc32046498066177a323c205037917de03984350c8209f43388ac30c4e09140f481fb0381168e28f85a30b25021e01880c9003e125c2fb80868c8703d403986428c8b09f411881e7046a07ac0dc4217842e175a31ec0390c79190e21a827d067608cc31086688a8716ac2a14641886a2a3231ec371063118ee235844c887703dc21d46378b8e2cda317c5c91675133601d84cc83db171c0f6462d833e2b8a311c27115f915a62e4856882f3067c0bc4177833e05da0bac19f02e916be2e285ae8b6317142d8459b8b8e166a06bc1a301ad05460d081508b3f171c2cf45998b8e1662006c64300191886321863a8c27190c30946118cfa184230dc69f0cd9185e35886788c1f1b2433546098d26183a2fbc6a70bed17d635d85f4893b1a0c24e45e38d02127216bc64d05ad00362f1800c8baf175c006418d833a06320c7c19d031d06460ce819082cf17340b3411d8b9e047204dc1a30135181e2e587ec8c0300a43fe45c185f224120e5c02f0395039e0d580e681c306ac07040e583560392071c1ab01c50d2617b8348832b06940ca43cd85f20f321e5c2f907950c8617a8320863f0bd418f43cf85f20f3a1e8c2f907a10d3617b834c868f0bdc1a3434b85ee0d2a2dfc5cd0b8115c62e88570832f06940cb45bd8b9a16fa2ddc5cd0b7916a62e685ba88e7173c2d442ad855a11ca2f6c2330bda079a2ffc2d7093a1a2c32745fd8c8a0b5a2fdc2d70ca2193a2f8c23303d217b657986368bcf0e2c191400b87d210cc005800700120cec2edcaef077d002e1f484330bb6002c56645db87d210cc552417b80d205ea2ecc0f50775170e1d1849d0d0a1a7c34e87ec8427174c2e884b3095e131410983328b3b149c25d459180722a922c7c58315da199a055c7b5102202ac39745898bb600322b3c01d003514fe54986328a2b10dc1de45138cfa17f2266c3ef0631126621b8a8c892f176400644718d261aa2232c6930d7d10ee00d810d028d104e18c83c3952618921cfc3c3073e22da1e1c437086622ca1ccc6a70d1d0d4e55c833a868b16b42c1433f80e20c6e21c833a85e301cc56942d587d60b4e01d825c8543160c56e83be84cf18b42c186430d85097618c824d801a195c35d85d6842f1aec58b42158b5a13fa0e4c6bb0d19071e1b3833a838b01cc55641b18aea15ec40641998fb215dc3ed418189fa13ec026417b81d6061401b80b7001a2adc2fd4167890e17020acc48d0811054e1d6846b096d04d62e58512823b14c423885a88233047400881188213133c2884107893a19fc0c84101805e06da06ac1a3010211940bd40d1833e0a7c03f817a811f003456a81668117148417c80f907ba0f3a01ec053005600f403a85cf0b9a1c3c17884a909420b9416f801b01ee03e4142819510461f3c10581090a4616342c784d90895014e2e7805305de174c172811109e5014e25982ef0b9e174c25482e506ca134c3a780d080a3093412e403d8e9e222417884a105be065c2e785cd0f9e2cac01e84b305de0bc419780e50e7e02ac418831b05d612bc028815901ee053405487eb03762cca028c5cd0b9e1d74178808b0ba221042e184a105be04d408f81990f9e061445e404f8a4a2a7a01ec62f0b9e17342e888411656023c59585cd0b9e013c39f81a3007a014434486090ba2210406a87d700a61d7420f815281ab070c59940518b9a173c59580d5007a1744420862303b21f5c13381c6809f2cac06a803d0b9e17342e8884100a2013c3eb875d04ce068420f81530c121a2431181c881ab01342e785cd042e08643eb80510e7d03363448600813708641d180d4811f099c13487d700a61d72045c213011e022c317408f811e1fe42e785cd0e1e174417884b3095e12a425082df00f603341ee836509c2060404d851d081204043e781b10b9e17442e6870f011e1fe425984a9019a0d942708181013601ec08681068203173c2e6870f0212040407b8a9a8303173c2e682f10952128417282df00f20d0c14281970302208c2c882150f41033604785d10b9e0bbc17280cd0a75041e3ae84a1095e148428e84090b9e173438782f105be053c08087cf020e06c6594801a820f009c31741018306042407b8146811f1fe41af808e813714d40838532811f17342e787f901361e84048802b0b9e1734387801b0b9e17342e882f10952128416f80f901ee112c0ca883b0f9e057c08488b7115a14740d8408b8ff201ec03e82d300ee023c04581c50b9e173417282df050a208c12681010415071602685cd0b860b543bd87190542071216ac5c302610b4e17a82d28213173c2e685d1108212bc25082eb05be102c12c8837021214fc09688a485a717442e788d5105a041c25c853485a310040a341b1904e0f4c2994135834209a420f813502a104e636781138d12186a085c51d097501ee557807a820f041c089801a820b04143ce878f02ca1dba082c1390f7e057c40f409585ea12ea03dc4a900f60bd42e885cf09420254169844f089a148416885350a660f0c00d81b102160412169c5cf0b9a147c268858c85a30b9417781f90932042e1a0882c812b0254080c5cf0b9a147c2c7409589520b9417881810b9a) (ReplayFast.packedGroup 6 0xc820f9c451089e12141fd832281cb0d2c1bc837f01ca11b422641ef83e607bc147483180ea080c05e82c70381143e03c838306911296191850d0a1e1354252482f89ae0e141a4482d84a60702415c3eb0775209e0e18046904b0734014873d036e014c01ec1bf058a09ac01e426f839e09bc0df40bb843e02ec07148238922205616485ba90230c7c19181538906054a247c48f0fa91a3e219868e900700a40e68802901b08140e04803836a0aa40db4801839e06fa3fcc433077d1fc624885bc8fdb0fa432547eb888e1a723f3c1d90379054e21181528fcb124c24a85108f53088c153828e8f4b10e42c1478d839e132a3c0c1ab035200a40e680548e9f19dc1dd470d80d6003237cc48f03251afe21086a989160bca34ac447069515462a886b68d07135458c455981f6100c29283cc894b12342524143891e050c1638194894b0b242ac85ba84e7145c11282cd0a11089628b850c82ff11ac23783ce81cb028c04f822501c9046e252817f07b6046c08b827315e113be28b84ee8ca700dc2fc8603016e193c097464d83ae09440df403d807a1e02311c03d0d51182e01e86be888700f42214153807a054a25bc03d0c450bce01e84b6851f00f4179428d851a0b6414745d387860c522e8c0390629173e216836706990da61b487c88b9b057c3c64341868212ea294c7910f86057440544af8ec21ea40b087a4895307ec38644a183f617c20e3c1c706450e8614181e886d320740ae879a85df09fc2f842eb88020f42086c10d02910b9621c828305e10b7e03580b484272a4c18a420b8b5a0a820f6c069006e182a0ddc513016d04fe038864c8223148c205405380520132027c07315ae021a026c1cd036900f601e8325165500f6109874f0a5217442e984c7009e06ec262832f00a601f408881fb0b9e0bbc17582e505be233442888e100e600841d088e5027e18ac34a81e503d613b426784d111ba2c0c10585ad06d201340f6803c827f0d3c02782f50ba2173c25784a105de0b7c3298aab061a021c1e9836711aa14cc2548323012e024404c8521040e02fc09f801a8a531d3c37c88e089e701cc56c44b381ea2b221e3c073078d12a62e985cd0265112626784ba878f1a0c19b439f83d6078a133c185016d082e46e88e5042a23a20e2c26703d1060612c81be8223134c2e985cf05de0b9441684eb06be0442028c4d305ee12ea027c04f09a6014207ec0270035013e02784d100a3014404a8212809f013c07e88e8827b04f40ca40fd809e084c17a80510976134458f891e809f013c07e87e681972cd42f1404f83021d3c2b9821309521284472804f0892032c466418180a2084c29e85ad038215cc25484a105d60b7c12c818101f6100422783d0830315cc17282df050e173425484a10892082c1cf881e819701441098803100217342e8855b07c2091402780fd0ba6173c03980cb121e23c413f889f0be217b4119818103d618e42798aab026f0d3c04340cb80e610cc59188f5113603bc1df86710cc60cec0c087e4810f01cc19b40518b9e174c25c84eb00a20d7c09b84ec80f70184043405181fa084c2e785d3097213ac25984a906ca13b404b81f500f607ac1a784a100a2032c1c883230aae0702065c52315660d9c46688f90389014607e82130b9e174c25c84eb096612a41b284ed012e026404880cb00f60b9416f8529050a0142065c2f5003612cc25082df078e03ec065407b8ba6173c25c84ed09d6084c17a80fd096612bc25484a105be148428e807b06ca025c04c8091003603dc20580cb832a0c8c05e839080f71474290851f0196173c2e984b909d6084c1af87eb122601ec48a47eb8b9e174c25c84eb06be147428f80cb09da07ac10986510fd61d3c46347eb85de0bac17282df01ea1fac3a78b028fd71f6c43e807b8b5a01ea3f4c0650bd9032e2e985cf097213b40f584eb04260bd407e80cb120e0d7c43a865111ea246458c85211236243c13f806501ea17b23f3c74f11b9032e07e85cf0ba612e427680cb03ea2372065c3350ba6173c25c80cb09d51f8e0e681bc8fc3134458c47dd89a601dc1af83488fb7019413f85ec81fb174c2e680fc8faf11a4227421d840e08740df47d58596065a3e8c24d06291f3e10f80e68f9b07ec32847cb86de0cda3dac1cf0e7a06fc0db826b058a09623d0c49107191e7e12580ed04651e7615282848f1f065406247818552086c179477d805e06d23bdc87310e20bca3b7c8b7116a0bca3adc75b03c91d7658785688eb707ac0da413f827e102a39ec1cf03791cbe1e983bc8e3300b454c470f83be0cbc264464581e21912341c6830cd11c360e0824504651b2613e85f08d7f10045908321074e1afa363c0210066125a349c0350d251afe190869d0656110a052cabd0b110286052800f01411aee075800c8d730b1410341678b26163416481668d6f09bc2b8437b86f60ca418f46b1869e2ac2354c52706520cac221869d079e0fec1ec84b68d4f03e41ed83ce8d3f10b41f0869c83c307842b84443887e110c25b469d8a4e0f4234dc1d703791a4e01889b28d1f0cec346caef07791a2e01a83168d13074c0de464b886a192a289c5130c551a162f983ba8d0717940f2468183fe0792189c36f062519fe301812e84ef13242628277084a15c233ecb350d3119ee06c80588cf300e41b88aa3066d))) (q (q (ReplayFast.packedGroup 6 0x17ec59a82610f5a14b406887bd0b3d05c60cd81a70b3617ec3cd826101af14b43bf40cd834a069c02888730dd2052c082876705621d2c0cd827b0aee0a04296877f04c22c5458582368083010c04488730ad60102022c1a5034e1e5c0ae87c4808306940d3805109460b742dd81050e9606ac0d48517097e12f402e80cd02ee01040228738819b06940d3877302ba1e8a021c08910e601440d281a70df6052c0828043103215ac0c74043834a1edc0d38051011221cc37d814b020a12042e282b703561cc40d487570f0e066c10c83a30c0e1a8435180cd02e21f4c26188070086107406b81730d0d05c6020826501ae05c42fd418f83561cc40d487570a2e12fc25e87d302f30174020817790ba216c2d688588297128c16e81398b7a16ec08ec4cf0215044e2b5808881ab014409c881a81a301440d281a706d10226044891d05c612ac2398051094606ac0d281a705ba034426984cf121216f421c8283020a1e1c398881d0546119c2cf86cd0bd6181c40c84dd09b60664050807f10ed0346044891d05c612ac2398051094606940d382dd11ee0a0406884f50a2e035421c84370b9a242448881050b760bdc29284ba81ab06ac0d387870e62207440c82a308ce167c10c83a30cfa04d2068c91d00a223dc14082e3095611cc25181ab034a069c16e85bd020a17343c38731103a0a8c233859f0d9a1b3c2f581130c0e206406880d50fb2139c0d8408991be047417484b10ae2022428b849a81130ba4258857109460b742df8089039e131c272877c827306940d38798823b21d42da852300a206940d384b5122e2bec17b82f50f422424481836f0de102b60d281a90022051a028c05110e622ea055c351067102a6267813880a3047402888c10156133c0a58139034a06ac2d588ab04fe1edc2c1873101521b0405688811556204c1c288b1106a0cea0a5c7350fbd014602888ba8273145c285411d89460b742de811c81870e1443540ab823a07ec0d288c109460ba40d582e305da0b740d485ab0b7a16ec28285070272220403588ab04fe071406184bb0a4a154c2aa876f0646052c05588af07d6224a09cc4a305ba08142de411d917604740d288c105d20b8c17682dd0352014427b84b90a3a148445588bf0ede09fc07a87b70eae207c09c82bd090216b440c88b9074605dc285869703f618740c7818d00d6048c2f84177843204d209cc1a70f0e05dc3ec84e509ce207440584670546020409c4177834e1e1c0bb829f00fe138c40e84670273167c09c817889ef014408e84f90df613dc25d84db09ba05dc3ec44f98e6a230227bc81f10321bec25d84d3099e22c445c84f909ee13ca061c2e905c60bb416e82f705f2030a090c5ad0a8d0146460812105d20b8c17682dd00a21caa20cc4d309750e6e269807706be0d2a0bbc1eb0356069c0508865010601fc3c2412185d20b8c17682dd0972147429088ab0ede10cc458812103d605d63c988a882430b7417181a505d20bb43b780f504fe22fc25884a3035606a4090834b069a0d7c43287db048a092c449814b038210244208381043904860d281a9002a017c2f6824504960514449411d85c612ac46081ab0e7615d423985ff023a22ac0d58575034a069c17482e305da0b740d4827f0e3a1c8c38887150e6e1c9423c84e909ca116c15e829b0af21ccc30a81770736022c09081230c321dbc3f4861b08660d5208ec2e3095606940d388c103561cec2ba84730bfe210c0cd82ed03520474455827f0e3a1c8c38887150e5a11e427484e508b610642bc8733073609042f181f915c201f40ba473b918206ac398873584fe22aa2ffc5ff11511cae458843301161dba2ffc2e3095623040d5857508e607ac3c945798e5615ec39d45758bfe15e42ba87368bff1cd42bd873e8bb703b42ef41898ad6131a0c3c5db067105461b981ff078d030e3b78433116102b60fd81ab034a0d9c06180ad1101026e0c383a3043217fc16b8173019a2ce404d818502a1061e10c8189030e0b5c59c8150856f1bec0d287b7034e0af415b81050fe612c425182dd0a9e225c35b452b8a5a14ac08c4747834a069c3dd815f0f1514a60d281a70a511d0e0d281a703521d0c0af87468f331e640ae87c68f7b057423387c88e9706940d381a90e9605743a24577834a069c2bd857706d117360d281a70aea14a62e687bc836306940d381b10a510c6e038828108720c6c2d6858e913720cc17945a388d6168a44bc5bb0d0616fa448c06901e20032444c0f50ce5220e037800c90fb095c406464b80e2192a43cc321074e0c8a43ac52309a216520ddc1bb03d10e961a583a5069921ce268851f0b42164a438c66906751afe1d2852702fe149c34e86bf079d21ae26b834c90cf009454c415782ae0152427c327109d218e0d581a7005a027a428c5b50a1121361f68ac28487090c08c48498356069405f484583560694420c383017d20fe41a805f00de019443281ab034e0d7c41ec3ab013d20ee4578327109920de015809e85a306940d480fb05a120d6039806f11611c0e2b585348c2b05dc0c6861d0c290eae01583aa814b029411943ab85d20b8c17682dd005e21aa05dc3ab017509c6138826b037d140e01681f503711276197831e87530bd417b850307520e3222ec39d08ba1272378c6f10e06057c371451581e61452419c4270842) (ReplayFast.packedGroup 6 0x279a2f1c0f7139116461b885908bb70fac32045cf83b2191a2e6c27f03d113a603784e88b9704b40b645c9862219022e2c0f71399170e07c80f713b516f607b89d88b6300ec12684668b5f2a8419b459b804626322bdc0f9149515e6031800c8aef119c56582b68aeb018c2ef455182da184431c454780722bac18a453183f606fc12285f08a5f0d9c0bd452d80760ddc0ff8185031d14ae0fd809a8a5300e403485de8a0b19fc31940b7830a02da27bc03909ed13e607b89d489ef01a400644e984fa079a271c1bf037a128612284a089bb03dc4e340b781d217e430180b70f9a04ba26dc3eb16450c5e1f48316896703dc4ee44af806a0c9c18a449b81ee27aa23cc0f713bd11de125882888e7188436141a1886a01c40d0431987d600ec18c446f85960652233c3eb0cd5118e1f4831886c70d8c179445d890a1f5a22bc4010641114e1a68349090618ea02dc011065e016a228c1a703560272218c03b0bb50b9e56083ba83030b6c17381d303010d6615f828e84230d64108442f864e1a2a20ec28504760fd21fcc34d074a1aa21fac2c103810ea60ea81be874706a40d38114873b0fcc195832086d30b342de435d83ee07c414743558b561572175c43504fa12ca15ec43506710ade077882a85670e04151c34d10220d2214dc32b07f20c8214bc46908de0d2a13dc0710d7501260a7804884e70fd41e642698632173c1df4265888e04e435f834c84c30cbc1904237886a01c455d42258a0e158a10cc281086e2b0a108c35d05e50836226804083770a0421b84b282a7054c1a641b181de00ec1f588830e9d06862f983bc833701bc32241998b96170a0c7c06b0375062e03887ec823700ac08d417980da19e20bbc1a10c5d0146106805082e703dc07e417189aa21420b0c0fb05d5057e26782248297133c139413989b21a5209ac0791089044e24883a8820b1e0441240d7884a154206ac517098d0346229849f08a103361f783168137095c0e04089805a07d40da405189f604d2022c4870b79010e2918afa8083022402180cd008a010414f829b05461f643f7881d0a6213a440b83051015010602181a5008a1edc0d38051011221cc37d814b020a0af402080d503521d5c134841f03561cc42e4819b01361f6410885e88137010c022819b00a206943db81ab0e6203340d48757008203542e48269034e022443986fb0296041415e841f0136206424084e509ce034440584670b3e0e740654045819a010402180d500a21d2c20f8269008a18dc068404580a2010c0cd804101aa033414a874b04d206ac0d2815d0e42069c04488730de6052c08282b301ae011427184e50f860284040828310fd035e2e482190746062a066c041008603542e4808910e601440d581a50336069c0d486e90f0e1c5c3a28767083e09a40a5810509020334149829705221ddc3cd877f09d214c43c887950eba1172066c0d7034a069c021876700a2022443986e90296041424087870562010406a81a90e8a09a420f81ab0e2e17240cd8113042208640668777008a0344273859b0f222cd41ce84630bc5044e2e4819b0bd1035e0d281a700a2022443980430dd2052c08287870ece0ac402080d503521d14134841f0b92066c13d85770bd203360d381ab0e2e1e1c028821104321ddc2728044808702244398051094606940d382dd008605840b286d9019a15ec09c8104819b01440218161034a06a40d381650e8201043b58269083e17240d58713011221cc251819b05ba03343b2839d08ae15a435986b50bd61a1c30384770ed2041428b85bc819b06940d481a70e821dac134841f0ad2069c0d581a50e261ab43598b350bd6044c3b684e30c0e1da2021c04100a206ac0d387430e8e107c13480430e2a033406b87850ad21ab43598b350bd6181c3c484e30a52044e22c859881af06940d3876308f206ac38a874304d2107c2e4819b073a115c35740cd834a069c021876308f206ac38a80510e8601043a38269083e17240cd842f019a1e141ce86ae819b014421781a5034e010c3b1847903561c543a180410e8e107c2e4819b019a1ab435a8b350d0e0e8c3c484e309ce14a43ba859e819b01443a180410e8e09a420f8568808701443a180410e8e09a420f85c9035606940cd815f08b61c740218529019a10e421880d70f66138c2e187b881af0e7404085e30c1e0d52066c1a503561c74044887300a2069c2b486b30bd6181c3dc84e309ca02843d984af010621fa021c0510e8601043a38269083e18da020c08910e6014417481a5034e0b8c17682dd03520104066874301ae057c22d86ef0296041402185290b9a0a8c2cc86cb0c7e044c08c82411605044e0d2852f0f56098411c40d780a2033443981a5034e06a436f814b020a14ac0d281a70ec60af423c81ab0e2a1d0c0d485290b9a11642cc86c50d9a1b442f585af0b6214f427a86070f1212fc25e81790ee103364398051035606940d381a902c2059438986d90e82052c082857b08ee0acc021876d052e166c36286cd0da217ac2d785b10a7a13d43038769097e12f40bc875e808706a40d3852a808302244398051094606ac0d281a705ba010c3a58041008a172c08985bb020a0acc0b987170432181c06686a30d322cd40b882970522035c3cd41738b9601443a581ab034a066c0ae82950e42086430386a30d32)) (q (ReplayFast.packedGroup 6 0x1bc13e83a904960fb43cf8219158618cc31c842d02ee141405b871d12a902de00c801509b212ec303834d0a3e26ec1b380b68a0b294c31d8a4e8753005452f8a5111c6134c151860706ce1aa44de4143823e006400a8111028603a4178827d14a214144da41218736107404e81208717145c1c541219422092c1f683a9141a283c31d8a1304fe0484352879e87530fb4125801909ea133c25d83a90fea284c28f8a0e8c7700643f0439b883a18ec26e841d013a1abc13e8649003203a4259847909a62c641cd867d0d8610dc1a2464989ea19fa31dc41d0dbe137231bc0f713a518be2d0862f10e515ee2d085388a0b092c1f6879f006e06142824503813a047c0e6441d8bde107220fc1850ca50c6e18d864f04151076008803d065b12ac17184a308960a2620e8040839b00443da40ff88960102072c01100e618da04ec0e5013a03fc144827d00de03a40e3c38909c607340bbc0210c91027600c809d09a6181c29b80e50512047c0088015036e05dc13e86a3022219e4498896f06ce1aa20bbc019013a134c303853701ca1b144d7827f00d6028e0e784e2813b0a2407280ff02ee000c01180210d9a034408f80e904fa0a3402080a3131e15ec52d894d087202741c489b70c22040e0c2816c8147004400a81b712e624944b2843903ea140c1c4810315561ac4051419b8c4204a20bbc0ff01ca05dc0cd87231299066e037828901d200cc2ef838882ef03fc26f82890336039400881b712e103fe0728a2901ca137c50540e58d1600640e3802300420c2c18480ff0a6e134c08586070cf203941bc837f065a134c00a827d051a05dc31d844d08d2202207fc68b038e008401186cd01a203fa15ec4350d1a0af207fc7230d9a0a3413e841f01fd071e144868b00321c9425d85230a3a071c30386ca838f071c144472589a6071e0e3872384fa01bc38e41c78d9a1c940e3841f89be0bc44a541c7838e1c8a0bbc34b00820d6c17940e581ca249a07fc53d12d225444938435027e022428184c301fe206c3ab841f02ed1b2e074806f071201bc30886750bbe1b2c01b89c28e4b03a4037838900de184433a85df0d9600cc4bb472384fa01bc07486a30e2a10dc52943898c7218ac074827d07111c8614084370e2f01bc38ac0330d8e1624444860d157a180a0e3c43500e2071a094c233025205b2345c0190d1612ec28e8011141e22ec01e40e5802200541af80e48ddf07fc0f4468b8dde1b3426980d1051a0104345827f0e2a01cc38b871d83b2138a38bc011007a24fa38ac9430de70cbc37982608d171a2c50946f383b2132c0df856b01ad071e01980e911121b1c1f08663038d1bbe14480e90dde1c5426984cf14121bcc50640a580e609fc052471589a615cc008871181a20a34020803c8de709fc367c43300e61b1c31386630d7a1b3a378c4fd0b051bbe37786cd14251bbe00880e909a2134c51380730d8e189c31b46e980e60cea26fc0190216147412087930ad6137c29a46cf83d2160c27e833a85131b3407b86cf051219144ed428981ee006437484d302161bba106c2dd09560b8c144820c8ddf17bc4ef46e981a200441468041007a1b7e17885bc8d9f224c008803d09b91b3600c8042874301bc1d046cb80de10dc1418499025704ac0b646c581f228aa359c069006e061435985888cf3005433c46bf81ee229a35dc0f713a11ad621b82810bff01a401b81850bfe16222bac0230ae91ace302812e8d5f03dc4f046a983fe061401b818e8d4700840cd46a18c4e07ac274419b80660044074819a8bdf00640088015007a1cf40e782dd05da04d40df8207070217bc0884699807a1cf416e82ed040d0b9e1f682e70f3d06de3c081b68d2f147422940b7806e02da34ac0f7139d14de26c8afe88a715ac29b41118702135c15983230976114c25184b102211a2e02d89448cff005425980f7112a0aca33ec0f713c519e622983228cd715ac2ad4645802219120cdc06f0335191601e80f7113918fe21c833880b7077c08080ff00b505060a081be839b07644a641b790061f8c0e68053037e06dc10d82c504e20a3a01ec73d039e06dc01e81b48c6f1cf40e781fb0eb517ae2af855b0bd60c8a0cdc6c70b12189c55e819a8c5f162c252c2c30b7d0e7e0dc81fb073d0e2e1c58205094a203230ec03111210ace26b82b28c37165c30d459d89b2167230dc2350a71186631386c68aa30dcc0bd4507859a141c3f843a9802a22a450482b314190bc613e84350bee0f8419183670c861f34178439b84fa01bc1cd4243835212ac17181a705d212c41ef8242849f093c1d4439b8bca18841c4c4a903d10d8e011898e82af061413e818e81b30d841b1409d8022005406c883102ae0e241ae8201013a05f4147438981b2005455a80bd071206520bdc1ff02f50df61c4837d05e507562a8823282df10d433b866902d319041f0832306ce2aa2059c00300020044074801507361f741af842d06ce0ef433786710bf218340598169018e05bc04f4157802207540ab460f806624aa303c01502a5180e0b6812d046517fe304816c87ef0cbc09f432d87ee0cb419045e7830a2c220a9c13502a5138e07484e2828700542f38205101a0e2c0a180c48bf700dc38645eb85921fc2287c24b0241054e2878383063e054c19142bd80e20af227bc07106e213dc43845e981ee) (q (ReplayFast.packedGroup 6 0x9bc0d9878d098e0ecc2728333084e14ea088c579056e0bdc08f83b90a5e11e40c0841b039e1cf40df82c5040e096408882e9001e00f220dc0f514c6106c4a8452f81ea29e420d895e856f03d40d882b68673073c04442b785ee14dc0468579056e0074010830b053e0924499833912ed0ade17b82490af20bdc29b857f0b7a073c39e81bf03f6134c17b85370976054c2ab82b70a5e0c8a2dec0f514ca1c844a8457f81ea29ec390895e875310dc1d4457b88ce29122bcc0f50aef01bc2b4c1d9037a114c0fd82450d910ade15b89c28a8b2484423803c8a63291c082896089f30ee408f84df07da092c10c80f50d66119c23c841b126d138e178896884f709ec0b744df893a098419781d90916132c212840a89bb03d44e287211269126e07a806f04fa0bc438a8437150d11e6269815288e703d435a446785ee136458c445383b206fa20dc03300de04ba173c0f514a2294c14082e6882f047c24d8a488627148c57d80130bdd098e03886c8837710d403880f5050205bc3098621025209ea095c43500e203d4095851d03760f4c2298313048229220ddc0f5037606840198262875306ec1e98312825703d453d82810e2a257c0ec81bf048a086411986390c2204ac2ef431385020c4a1cfc73d039e14c21b4c01300790d560108a5312da090430041bb8ad61474140843701ea14540dd86710cee08d435e86210c3608cc2cb824506aa15fa19cc281086e03d403485e6866f127419781d9004e17a2189c51d08a617ac11a8597046211cc2c042b7850210dc07a871712650a7e17b8b3085230e0c1914263949204144b1415380f2054a123c36f06262a3c17e8007066d08e62d08b0683c7145c26241cd83b213220a1c3e913c102ce2d084ec811b023426880b3028614f40f140b38166023431d84788287023400c8b190166023400c8aff0285039628f857a8167073405980e5048e285c0748238848f023426c81cd01ca006458c8a1a847301cc0db41cd81d202cc1f5829f01ca047c12382b70c721aac125879f0a8a08bc131829104722c2c35685690836105c2bb40b381ca047c059829f039a281a14fc6cd0119039604684d101d206c407241b7867200ec1f5829f0d09028e01d80a281cb02cc046801900222c642f7408d836e0394046863681cb0da40db808d14260e7c123862b09a60394513439f836e0234509811f0032138c5174369836e02340598a228373095410181c0836f02340db81b90bc6137435d827f06d2133c26986950b8a10cc1b784f303f61cf21b4c0190216078e07b81cc8373023426f81b7048e18e4315811f011a0044074827f0f3e08cc1188245046a0adc1cf84cf03820da40fd81e303d606e42b58a0e873f0064008810b03820e7c5074369897207042ae855f091a0da215bc1cd1421091e32e867508ce0c0415b41b7811a02cc0088a071442091c1d481b71281091e123811f0032138e08581cc875302cc0468a1504fe091c07484cf09a6287c3678a1c848f03dc4e5408d848e023400886bf007a19f21c4c3e914cd091e12380e9036306c419cc30b060615da0d8c06f03620a7e18085b0848f0234059801114d6292453d86a304821ff44b140a380e217cc2ed408d80221814051808d09f20ea401e408d850601bc21b80e907d600ec24c86710cee183431386bd0af205ac54b810f0b02082414f86310119028e3028247050210dc07480a30c5a0ef424c830507d201bc00c84e307122aac19c81cf0d5e09242de462d80de19d41c440a380de0a04051847884170fa41054247848e181230dc51d0e050926269810a848f01bc140843701d20fac01d8a8d1646222433882470492008c30686270d7a05ac54b810f0b0208243164579804615e2303c20502bd181605980e90c0a03dc03789e5146229a43c9824103d61804087861912ad181607b80b3050610dc00880e90c3601bc303860500421c5230dc0b3002217ba302c0110c0a1c744a4460793ae181612087268bdf2914481803c8bd714742b585328a0b2af423282310c36160224dca470cae092c10c444584962132087c06f021d0e6e21b843514ed02ce1dc80b2827f07d43c94121886a2aa2059c13f02420e6c08f809d0a0a17bc24d84d30c0e11141b386050002008c010830b0c6607fc0c280b30bd618ec4cd46339362016c496460582f61812222c019002a0c7c191834d0cf20cac222853708151816008888b007a26c22f7c01111e600f451b45eb8cf20d9c0c7828312ba016c51e45e9837a02ec02c4505827e048404e8011142e281426986070d3105a624685a8827f02741cd801100e6137c09f8169065e214c01e89468a0714742b585ea89bf047c5028a1b039a137c502412182420e6c08f809d00320054088849a82430e6c04e80730a0604fc0b4816f0bca0cbc4ad894702421e4c4ae81eb021d05a621a80e9004200cc363827b0cc619dc0b44503823e00645028a1b023a073224dc01111da00f451941c58b5a071220ec1fb07410ea607b88988737027427c809d073617bc2f4439b813a004419a849b0c761c420e3c4730b0502761cd809d01d20ea4505806f04fa071a1d4c503073702742e1809d0c89059616785be825f0fb412585891112181455e812f02ca1e7a0a1c0f71401048600c8682816f07fc1d0409d82420e6c20e809d0286107404e80e905e2) (ReplayFast.packedGroup 6 0xeec1458521008220fc21683bf0336230401183a30b2e160426986c1012a10c445743a380fa0b8c17683a309a613c20cdc28b00fa0b8c17684d303360e8e1d181f883370efc020883f085a0eec278859703361e4c473419b81da160436086c30c22066c2ba43c584fa14b21dfc27d04fe23021ddc3bb015a03e4046889c868300e42ef409f804a0d0404f43bb815a22841d18894868301ec228432d805a0242175c5230abd0b4607780eb116908b6056889307de22fa0adc3a31189054604688ee813f06ac0d38025013d02b60568288824f0bdc1a040ad824e0cb40568077005602460d581a708a2024404f40ad815a22ac09388ef01e620fc0d281a910da0234011815111d60bac4298035064e085c1f0814682a302b44368023024e23bc04688ab01e60cb441f842d034a06a409a814711160f841df8677001a00c41168852824f0b8c16e8285015a128c25582f9024e21b40a8844f0a4e2bea0a8c0ad05a223ac455883f096206ac0d281a7096a111c47d828300460bac4298333006a0c9c39487b10f0601fc0ad815085d702b4116c7811189049e05688c5024e11cc048807710c5049e01680ad05a223ac07d842d034a06a4228807700ea051c476822d111503fe17182dd088e1192056c0ff05120bac05683c505f212ec09383ba85d70a2407f80fb034a069c0d482ea8777134c14540ff81fe08be117820c82330dbc2d740ff81fe0c3c07b81188487023413e88b4845f08dc19641198962128c0d281a90812051a07fc24307be03d40d281a901ee05140a3824507c204641e983bb0cee1884119827901fe119c106411981ea069c17182dd0352046411a822f0c7219d41df842d08c9090e07b824287bf240404e891107462342121c4b109560f7c0d381a9022e00bc121420d8946083207fc4a3095603fa0b8c51702e111ce145832d089b149c093c2f915f504960d281a9024a1d343a4812d0eb1049609387f7024a1eba093c12702461f021c6c52508910bae0a383c1022d0a2e25184ab089e0a2a0fac0eb0bfd06be07782ea80f70b8c25a84ab05ba02441b2838d03ea0b8c176809109c212ac25a836503d60d3c17481ab034a0b740d7801501d202341a680bf089a111c42b888d00f61dea226c4a3095603e422643c98c32043a1e3c86d10c2219413e85fe835f0b8c176809103f206bc1d1c02f04820e8a0d7c3c705da0b8c04881f9035e07d425584b506ca0bdc27384e109620ba425d84c9098e0ccc2b8854906450f1e25584b501220d9417b82e305ba006c1a1c34308c90e3e17182dd071b0cf423241f581220bb4171878103f102460fa80908517010417182dd051505462f0810e813312c40d384ab03520e8c08b824107bd0246048835f119502460f5834f094612d4255833506ca07d427084e7013202441e488c9071a0544442838f06e20f1c0fd850c871b128c0d581a5096a02f405f820507190a26171828887930bd404a801b011a234417182dd0791054646c815111090f261e48465850a0102205c48b081502ee05d805c888b10b4045442988521ada213c079018904060e78100835b06b429c441b850609fc50243d9858e05240c9421f843e081a1dbc51709910d6603b801a81c70edc07142c587b20b12135c26b06b1105e07985de872f168426888730b1a121c234844a842b08542d6839687f3095c0df43b388d2121c179410380d203ac08143a98752284c505843314110ea65868439086e292a1cdca61141a10e4526439391360e4a189c29706250e5e2c184650d210da64ee8a5f07de290a0e4c1c904290d5650885ad141908b61f081a281c708b407142c58a420f3a110c2c504420a3a189c42107f102ae03380aa85d710dc2ff42e780ee26020dbc0ef036d09a632f867704d1098e0788262857b03cc15e41a380da16420ccc1a303310ade17b859c84cb1364132411b81f2046a098c5c7026101461cb805084e3009433d426f85ea2a6211bc2f70a6d06ee28f81b189a202520d0c2a7050904fe2d0858a825f00bc46f412b87020c8a088c0f50362044407a812b004600841858309057a04bc17a81a10fc204fc088812b0046008407a830b06120af40d0801d05ce0d5421b8281088a243401e413f822204ac011802101ea0c2c18482bd034204bc17a851d15f604fa0d0c9a7149e02240ef8968827f09bc1aa412f94e6267c09f8a3e825704bc09581a105ea1f84178811f0772137c08880f5037610dc1408445093625aa0d0c12b025e04441388237034200cc29883ed0bed09c609581110736105c08282b7034200cc4b0827112c50ade1cd8a7514ee09c61408444825704bc28e812b05ea2bec137811101ea0bc40ddca5300de09c2095c12f022204ac11b85a10bd606ec30d42378fc228fc47f8368825704bc1378111025629da0d0c0f503420c1411b427b865e132a137c0f5075106ee11a83d305d504be088811f01ea0ee40dd826f09be01bc271803304f604bc541426f83762914082852e837709bc17a8043022201bc07a81bb020a1cf427181fb006605dc13d862b07422a120ddca650376293a137c11114e60c4c095411181ea06c417b808d0af2044400e80230042006c03b8544822315e415b80f50222119c137847909f21374034847314ce09c613e839e84df04442338579056e047c20b81cf0e7a06fc162825904e2))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc1328075125601dc08d894912a20f844a5808b085a068a08dc021045e099403b894b127e01d449580150456100408d826b129e0dcc0ff82e5068508be1968021045e007418582f900350d0e226895486170cb4010894d065a0084117801d00360bdc4a5830b127d0cf64a6830b86120c2c15e422b84562542117c0f9045d0cce1208100865b007401e43138a4e0be457b430d89121f52183c18307c20532179c01105db0ffc175c3d105af0f341918879090a11a441980bc841f083c14c82d6830f0a940c342e98b52121c24683ca85c701dc0a842e180d61bba16ec3710ba10b66266853f0f3d09ce1eb827285ab1a041bb82d387861742168c6170da90aee416825305960512159c32310f20332153c447079d018e0798063003e1622115c52107ba0f320c8c4cd07de196c238850e816308ac13680ac80a3014405882bb0321081e16c82e1040d0a8e2428390826b0b342dd4017802e04d2093c2bf024d021e043807315710a5e29083dd0b81067e0cf845b0d0d0a3e2b680bc851711fc0968614851311642cf41338a2e04ca135c37b073a02f41fd8387064509960108023124105e61d28401026a0e0c1bf83cb052e05e2126c4770f3d04262c181e90b5607ec0844243886603d413f868f077a19c431386bd0de207a2117c08d129906463698190845b10940f1419787b2065a110c2a7050a0b6c0fc42118422267413e898684230a0c13f8982802f005c57b410f9642100408781aa841b095c2038323064207040df84c305d6141c2b040f781ee05540a341ef848a2c420d5c3cd08ba0f4208bc2f5004a014c0ef805b0ff601661978058822b03d408a8117046a0f4c402415389b2054a009c013097506a615280ac8083010411041a780820c4a0d2c0410765061e020826a82f301041c940d98082036201ec041007905d602082a282b701041be41518082099209cc041042104d602082b2825f01041ae4129808207ba093c0410f5104960208622821f010430540ff8082110a066c0410ef1030e02084b6817b010417940ad80820a3a050c433030d027e03c80c2813301b41b88091807209342e8408387d205e203fc5df00f718e43cf404d86de0cfa020c04d012211cc03f82e305ba0a1418f833d00810136192847300fe0d7c026834f077601ec075883f012204d41978083001a195418683d309a60bdc04f812f09762c6404c409f834e06a408b80f9013a054203dc8bb00fe01ec0ba40998a420832048c07f00f602443be81cf01232324239807f06be0eec04880eb107e01ec0d581a900760134006865f01320284029809f064a043a04fc3bb00760334471409988e6134c17b809f017a042c25a84b1066602b4251840d109e026205ec09f11bd028623984d305ee02f204fc47309a60bdc04f80a1017b12ec292822e814312d4258833305d215c43c6409f80fe01ec3c94099877602b417482dd04b20492026c07f00f60074011802110d20134423409188e601fc17182dd068611cc03f835f09a602441a680990f0222a204cc865004622bc239807f077620ec04c83eb045a22d4292812681330eec01d883f042e03b4455409180fe0e3c239408385160eea03fc473013e03fc03f8023017a21a403f8023003a0ba417182ed05ba02f4050809880ff0eec17182ed05ba11cc041807d0122018401b812901d6061424b807f0c1a07e409c8285008210b4081802f0132090c0a8413981fe027a094c09f08e603fc04f84730776024401b808300c20ba417182ed05ba1dbc09c8129085a0a2209cc3bb09b20bdc1f68aff117d04a616e82e305d20bb43b7888911550246041809f08e60eec17482e305da0b74048888100f204d40ad8065027222bc1b382d105aa1dba048c09f08e60eec048807901fe2234088888a8123020c03183bb01d6027c23984d9035606a409c834906ce02444468135120200ec006865f062a0c941938857021f076402e409188e60eec0888091026a222a048c3bb022202441f588ea812311cc04f84d9069610b41a483670106018c1dd80eb05a619cc01981288107027c239808310ca043c1dd82e905c60bb416e806f0122217c03c813502b604e4437836705aa1dea048c10f015a0a2421683c6810711cc03b83ab0121020611a866c80ff02040d581a5034e020c3b2807f0e3d020e0d581a5034e02140418712851700cc01b884a850f10e40fa419b80f220ba0adc079109102060d581a5034e1e9c3b080810e3504a642a87811191048e2ef8a94821f02f41dd80eb10c90286046877a813f027c14580a110ee02f60d581a70179028608780a1013e0a2c1dd82e305ba0a1c020842d004622ec13e81f5111e04bc14f410f813e23da050c0f90419027e10680f905c60b74143828b02b6027c1df80a110ca01dc19688a8817b01dc41b40a18356069c050887f00ee20f2050c3bb01da0be4020842d0356069c08781eb0142048c54b81fb017a18e4360879f0462160443d82350b2e186a05ec42d077606ac0d286110206217c03c80bc82470eec0768041107e10b431586290c222af4081812910be177c03c8566821f0eec0768041107e10b40d4810f0bda18ac3148611157a05b40948123025a177c3a88755060e0f043a9409f851620fc1dd81ab034e23ec43688ab00ee028404f80eb03d60f24429415b81f20b8c16e828702b6) (ReplayFast.packedGroup 6 0x208c054432b87c20a5c50742fb83d604da16bc4010539056e0ad832082c310040b080fb05ad0bce0dd8a0e855b02a4156815e828b05142478148809305240e1804883bf28941998a0883ab076419783b683130fa42174117876e10a406a40b98052077c24e81170e1e016405c80e281c303840ea80ad0a36062211ac52505f203ec2ac825706fa0bcc2b14101846a040201ec02f00790bce24387d70b0e12ea022c2f9008a042c2c38158853b148407d82d70539056e0ad831e85db1494176424985ee092216dc3e10a050b5601d8035138e24fc168c25708a50b3e0f181330aca150a162c43f05890b26015898083a3193c33940dd81ba074402a42c7880203ec1e5415b87e6056a161c4910b510afe13f8a2c828f065c0a342b38a4a0f3c0d3837c855b124415642a983fe048a114c03908c5039e07d8ad081271494159855a809708a41d880930096039a09cc13904fa0a0c5354139942a09fc51140bf80f2076c1a38139055102c603c80bf01620c7a154c0bf01ce1f3c16d878e84830aa42698241057e0d22160c28307422bd408142bf86f2076a13bc51904ed0ae60fd87e6855f148422440ff8a4e02f407f83fd07a10a8614180f305410a9643c82a50641068e1f581a2854310dc15042ad8aaa2052155c43701e60a0c24c82a10ce216ac313841d0a21076e22081da85530d6c1ab80bc854f01ac03789ac825700844a640c38062175200bc38109ae057c0998517018604ac09a80170b0a13ac1ab835b063e0a9619580bc82570e0409982f70256154c22440c389ae030c095429587d218f2147ca331412292c08889d885170f843f541a580da177a022c525079a0f4417c810b02b201142b583d50a02069419884c4850b00e41bb841305c109d61b8800a84d303d41f4826884e7009413642078582081c142425184a2200209bc15f04e60d9c09b4273899e13ba136c2f706b1099e1b981ff09e508960e082250645097e07581ff05c20e1c3124241874a09041a54243811a28d2120c35b017908fe04e8a34844f0a0c0e442238f9a2c4210dc51305bd083e034803704cd064e37c819309260c8a0abc1ff006e055a0fcc651162107c631382e083bb01cc2e641db887a02f2022c56b02b2157c164804483ab03840e9c1dd03b602b209ec2c70279053612b814c835b01cc121417981f605e20d4c3970081068623e82b88333097c107418781de16c20b2c0710c7d057603582d4821f03ec08741598a3a19aa0a5c527054d04fe07c8272826301cc0f2412784da049a097c52505e5044e07881d481cb15ac28e853305561a5a070c23f0b4e186a06cc3b501c10336008803c819703c413e81228187122c24685088163108c1da80bc812f10b4553407d80462652020c0410fc1014624684a48083147c2d080e50a6609d402082a900a2089c056830b01ca01041548051044e147c2d0853304ea025c0fc807d015a0abc25e85190a2e139c2b685eb05f20bd426885730b2616340b38487022605640b2828f08aa11b419e80b10e020bec38240b1867a104405886d9033a032a058c1310dfa1bdc37a829502ba0a2a04bc24101c9014628f85a101ca14cc13a804105ee13442758051035a04a404484c9075a0d9423585a3058604fa028c5a109a213ac28f85330ada17ac17b804101ca09d405880cd018613241988051025e0d9424f846b0c5d014628f85a10a66134427582f905ea039413a80410ada033406184c906620e4c15682a905b607e403e809701b211d40d485b9090a12242c681870582014409887070e161c2436b840f0295030e02085a109a213ac156851f0a6615b417c82f501ca09d426180c304462c1403e8361012e03641c98475035216e424281d309121634160833d00a204c4383870b0dae10540a5c4610331014636c86eb0db61b8c37386dd025a0142066c4d109d6033426480c3160a036418585b90b19033617a8b1c8163168426884eb016204bc0f880d9029612140d440b18b42134427582a903f22c1416d821b0992142c0af83a7019a06842d140418a3e168426882390fc20bdc17c80410162125415285930b46112a065c6e50dda1b9c37086e30b8e117c2cc847b072a032a152c04104721f8417b82f901620b3c26885a109da147c29980e504ea0e3a058c13f08d62be2020c51f0b4214cc11c84d109da0ebc3f082f505f20e4c00c80e504ea0e8c16880410b1a0b242a7825880830a9415f8041016206f21d1c4d10b42147c0a683a30b1a146c0c343a38592153c25e81d30a2e16fa1c9c425072604fc2a68158872711ac24180bc85a313442d084ed0a3e14cc25f81be835304fc43985b903510ae62a082d105710e3e152851b0159074e26885a10a3e074c243858d054a08ea0e9c873030e146c0e984c8863b0ffc18e438d804a09ba0e3c1c70f3d0e1e034841e83930b840ff81c90c490df629283d086f700d4193836f0fa10d7e01a801f0bbd0d761ae80f101da273a1aec9e901d6286202bc15500ad02fe05f846f01810d0e17c838c8573150415c4057801e015a19ec6e102621bfa185c2bf07e90ae615c85b285a30b441f8410d8022095c086413f8a3e134409f426b80f20542131c32108160c7a0a0c141064108be2a580d4845706fc0de824503f6098a08dc01d007a0084117826500ee252c49f833d004208bc00a822b0042)) (q (ReplayFast.packedGroup 6 0x22418e8011002e0224005801700d200dc076831314a60a0414e85df01ce18e4528823307fe149412282248023097c04a8011002626e2008c013002a04bc008800f003a02245268a5f028e03744ee4147811229340a8817514c1004e00a8147011226d44dd852109a6004a0a3c01502c2051c0b0800f011205244ec41618022003c0b08151006e03b400e82af035629920b0c089025e294400e8a4f03760cc4529414988020bd443c8b2107220a8c10e414782920376008800f0802058443c8457164212e41bf80dd028e076a10ec2c7092610ea0d5c4d306b105d60738a0c8293134c1ac89de81cf03b4034828100fd02be0788328802b097c00a809589a602542908a3880fb03ac1418122802b01f400a89a905ae26ea00ac07d002a277416b8a5c802b097c057801509a605d41bf839d048102be03e825f089a0bd4176826d00360a3402f8149015e271c17d8a10815f03c414081ff05c217c431582450382087416582cd01ce25f44f085750b5a02bc0e4414993c60b5c53240af815e1efa03ec25f00fa134c04a8521137501f612f844d035601f407c830f05da09b452f833d00460cc203ec0f9006e03b417a82ed04da006c03e82e704fe008c1aa407d806e03b414082af029201f2198c0ed04fe01ac03f41ab81f206aa194c27d06a906ae1768a6114ce06ac509431d93b20b5c527407f806e01fa17dcb2104fe0d9c0e442af84fe0d5212fc0f90016113404482ed04be0abc1918367149a29444da822714a50abe20089d884bf0bb40448a4d1466294413e8149136906ae13e81498496097a089c021129d024e07c82ec8113113408983ff04c20bec19a81130a4a0ffc07c85c107b60f5c0d5831d0126130c044811302920ffc15742fb8292044c1ff8021052e2542157c2970042008c4934113855e044c200826085d700844a3411385f600a408982eb0292008449442fb822626a4175c03d066a0bac089800b136226fc4de82810872071c2d681d513710bae089814905cb008449542c59256007c4bc4113822600a4157c11b0291044e0a4811313aa0cd433382ad80160aa60ec822a82270aa40898335146e28f451d8373044e002a089c2a902920cd40898a6106e6055e0ab800a8227000c19a800b030a0a0421c81130bba092c1b98a5e8227061414081128553052414ec1d50235044e21c811280cf019c4bc41478856051a0bcc033071d052601e814880b70d9c19f402980b600a205cc35102c900a617a80290172006a0a4c44d02910116022837c81bb05e45904025804a0372143c2f9055d067617c87fe820f067408340cb80de032a0fac02106f502f617583f30179056e078800a829301cc19a815b03ea100407d832106460bac1928367001603c413e822b038608844df826112aa00c406180cb0552053c0fd8a61055a0522110c0f1067e0b9433281f983f62af40fc41f582b60cd400580f103ea278c4d4838f045600c40ec893883eb03c40fa89bf071e08ac01981d9125507d613e80f100e60cd401b85fb03ea15442ef80cb0cd20e6c31581fb044109de01b860e84430bec0f341d78ae21adc0eb81be83530ca413b415b82b6100414e8a3882b726c44ea8a3d02b628120c0c3670211056e1418286827f060422986b90fcd03fe03880f3074903be1f08296814703bc05140bd87f602f206dc7e114dd015e1ad852705f204fc07f817301b60cc402b411d80ea0472092c2c5024a056a028c58b00a2164a059c51f03520884059412186de04821d2c00d0cd204821d1c36f06c90d6e293835a872f083c5748318860f091418340df81e610d427b4059804a127413080590916037c1c843958a3e06a21c9c02305cd0de607a80ef13a90d8607a8a0486ab01ac15443538222275a1a4c02312f10d1e4d9801713710cf64c5801713210c1603c82f701f90bce00e829e85ab0f840c180f6852b28ec0858a3884eb00ac136424781f209aa0d6caab0dd103fe07d80fe823b00ac562409781160a5c1f08096821f145c276400b821e002c1dc81df048e03441d48a13051a106c37d8a0f140a147408e8347141a0c140d64247941e002c08783b905a9080603a834883c70804344400b85e6043c0ef8a11048e284c13a81e3001626b450683670c0d091e1f4833d140a176433786711526198c0c48295048e24fc4d685cf141907460e883528617193c3fc42f3821e281c50280f503be0ee417980d1051a284c1d4827f06160e2c0ea89ad127e00c408d83788617284c1aa834b103e0d9c0b48322821f043c50542d58a4615ac0d485a10a6a0c2c3ce410f81f20d8416a810e871f09fc1bcc073014a1f3409142d585da077c11a85251426271c503807305aa281420d80ed06f20e1e08d838188a612843f3437980e60be4052824508a6112449f837b14190d9612e869f06a50d861b0810e846b100c11a436185f2149457d435b887e1a9a167c367064a0b3a13dc1d904f50d66290809486af05dc31c410f9416113450781df1426282c0878a0705f20abc506836f14260d5420d84450697163c374410f8a42077c08789c705f22844157835500e6281420d80ed0f3e093431c83e102ee098449f40bd817a0ca40ad43498056006a1a3c0f508362ac43328ac70e5e1412137c02b04dd0cf61e98041141d06c629181b083c70dbc00541e1876e07840f1433382be) (q (ReplayFast.packedGroup 6 0x64e17b80490072064c4d84143808e0b440238227028600e40cc89bd07d2069423389ba83330c14023419380f203f20c3c04704e603fc1138169870209f420d8a0f08ce284a0a1c27301fe050c01182f3130225e413e837705c21894181821282870b4404740ff80de06a2063c37703fe063c16a8284811f08b4024c00d0cbe0fa418b83010d09011e0238a55009227740a18a0c8093011c4a7811314aa28dc506832701ea01bc01a85d7042e17d41f083e90092297a023c047066a0dbc039808f0302002c08d80ff129a276c07581f4811f011c19a800b023601cc1b7808f129a251c21a818b04fa254c29584f2811f0dbc01a81f501fe023a05ec36f010f01cc3e882fd010d011e02380bd1496252c05889d90042066205ec181017a253409589db14160c9c03780eb02d21f442eb89b706ce17d403c8a35019607ec06081bd018e209a05ec0bd030e008433382e503c224fa0c3c2a7033e03cc0c9818703c207c6193892a833f24fc4e38199864e061a0a1c06f036d02f61bc8181053e046c0a18947017a24fa0a1c379064e06640378143046e088a0ccc327138e061c03282c8808f011c525894b001602c401a8021064e03cc10b85d707c20fa42fa804914a1011e02381db054e06644a689b70256282c193837703fe17442a381690cb2058c0f8419983b6089c0cc8947125624fc13e8377015e0b8418182d283330c9c01082a70bae1f4410b85f506ee0f841f48049137900fe0ff8377015e09f41708625152617e401f4047841625345058327008e023e0788a34808f0bdc03c801b003a28d403780350fa20dac1ba83670bbe18e424b86270c1a175c2fa8217119e234c03c827d019613a40fd81fd013603042138a59018e060c1f28231008e023c0b6819f0331082e105822781e60d82105c227128e24fc4a8827d08ce255421b820b0492254a05ec27d00de105c05e422785ee01e400d801d04560fa41f08327006a089c17b8079003600742eb85f5009208b451d404984ae01241fc422d892e189c53181b108ce299a115c327006a085c113c06f00ca04744c041938cce24e44d48327032508961bc8a3501da276a111c187092e27544f182218c4e06c200ac27f0029050e0c38143042d087651c82491475080e4aa892b055e251a0bcc179128e26244d8832700ca0ddc3e8417982f20ddc03582af0fa20c9c4aa4179937e05e44bc862b00ca06c20d1c435034507e6201837c83e70a0c1a541e186ee07fc1cb403f862a00fc16f41df807200ec4d441db807200d449541d780ca26320eac62b036309fc0f481ab83f216220bcc97902f224aa0d4c065130106964d689bf02c20a820c9c37700d602420c0c035007624e20bfc377044d05e6032835e82eb10b40b6416986ee01a43e84161937e16b44de414981ea0a0418d414780da00c40e8413585e2002a097c031034902e60fd824505dd016619a800b01e200a400882f5045625340108059136e0e2c52a8a570fc2296c146838f0066276c10680b914b1016613e80f10062069405e402980b200a400541078c5618e411181dc81771af40c086e880f710cc0e8405980f60044082828f041a041c02c407b80520fdc03d80ba820f0cbc0ec8271066d01ee03d8011013a04ba03dc02900f60fdc05dc0111469024e083816c80f701ec1fb8011136e004406883a914b60a0402c820d0326276c0c2828d0f6d01660088261065e12740ea84df08a607643f3813b00b202ea03dc1b1093a01ec1308405065e0a6c17a80930d060782049c39105ea1f840d4402585760094056407b8022098424e832f04c612b4245822d0721004603d840100220a4401e8093149e01ec16b803d14720cd401e807b08020c8c005836705ae11341108a6481270b5c03dc09300f504ce0758176825f0e3419b412584fe09f44e940e782be04d409940dd84fa002a06dc16905860c8a058c07300de077a044c5ad0f4901ee008838b011201ec53780b114da01cc4f4801105ea03741ae8a1912b2046c01986c70c1a198c06d8a71050610e403e833f015605b40fd83671332060c03a80c480f7022403d80b113f601cc1ae89cf04fa0e7c4ee407b8112039c544839d03ae09ec058812501da077c4b3827d00de05dc03d4125873a075c13d844d0249039e07680b10112004406e811b01ce25d453f8033071e113454540e781da092c073812503be2a044b3806f06ae2c42092c11b01da04945308179129d049603981cf073e08ac15f40dd84f61f9c229856f01b9039e00880f9024903761018258817f03b4527895102f22992044c089002211e401e800a811302c4226828d011201bc05f89e713da27bc21c8283038a07ec39e89d4817f01bc078827d073e278403780f104fa0e7c4f189d9045602e613e806f09ea16b4110843906ce0714191831f09f605a42608820816300441c1829107e60fec05884a7093a02fa044c03d01f2022405c8a3b01d6037408d8a6712a605e452840dd8552294205cc08901720a3427a801104de28cc51c852101160f7451e898903e60ba414185ad06a205fc40740b9811203ac13e824b046618e4555806f0be207ec008826f02ee1f9c4a589550172248205ec0cb012b18e425440898a4e004407c835b017900562d6824c802300f400840138046265a008c0890022005c5198011002e02244da8011002e) (ReplayFast.packedGroup 6 0x17e417f8120808b0cd44ea8045001501460ef807306de0d9403e81df00a1013e0ef8073066a26a44d880ed07460b942b4800a807f000400a81df001e011c02a804f00e600fa027c36f03fe015c13f81dd009e0bf43128a9305b9015e04789e280ab077c03989a9137e26c4076827f070e02f200ac047089a0052022c02704fa015434e4027866a10b406e8266802b011c0078001004e076c1b783350236002c05a82350026033a000c00f008e0054022844d05f2219c039836f066a015c04a80010046025c4c9409580e6021c01d89d502da278a02bc00b00fa03c44ea4045830201cc17c8057008a060403982f900ae025c19a809193be02fc51c4057803a2a641324015808e005402b8047002a003c19a800b06de08d41548a3d002628ea026c0f1070100560078047089a0052022c33500160dbc02280f106c901164a38035007f025c51c401580e60dbc19a82f9002a002c009804d0cc22a4c257823512a500564aa8035064e04641a8811d132d004e2d6843903e5003e02382f9001e004c4ec80150042166c4a58867136a0ddc51981571369005600a89b506ee05ec0054015802a28cc17c803f1296219c4c68065086218e4005827d0f3e010c528403f81da00ec193800b016209f409986c7042e18e430683e10d3a10b430140159466294c17c80ed04fe00544a5886701ee263200aca5301da00ec00580b102660752009c00f008e004c1798023002a0b8c0a88393069226241e2897c802b0bcc01f8021000a000c00082f9002a0ddc0ff8045011e106c142818f0a5a04b42f88a04811f284c1e28a3c808b278c4ea89c7024a05fc14289df13c20f84022403f803a09b4132401592560d2403b80fc8027003c0238013002a077c153803f016a1fac1f0805100fa067c4d889ad0572032a028c9d5138e02bc4d4403f854e106c01f807d0572048a01fc9d5138e26a407882ae802b003c00981df008e0a9c00a803f00fa014403b81790fd60f840cf81f1042d014601f807d03be0544047842d00a101f607580ed1409014605a841b054e080c2ef849706aa0c9c31c860d136226b410b85cb162100fe0ef893913aa271c01f89a8802b004c023800f061e005405a84d90a4e111c0a587eb08420144206848d0b2a1694103823b0381005603e8015012a03b451d401581220fbc00a89b080fb278404889a88027011c03c800f05f203f413581810026251c4ea8a3d140a0c9c03780eb00fa085c3e881fb07c20fbc1b38a3b084e0df40dc84410329004e0c0826b00f2031420d801301de14944f080ed018d03be17c8418818f2844037822c802706042d680ef085a031c25c852100260d32077c1c70b06271c36180f11105031e1e883cf09a6069a062c18113c6255450980ed064e01bc065827d092e1f4410b81fb0c1a0d9c1f083ef018a299c0c1817506f9023e26982b280270d9c0c889de801f011c17c800f00020084009894b0b36219c00589b5018e09f45194013808e0be400e8b310046046c139834913122604077827d132a064c142828b0025003e0478027001d023e0478a33011e011c17c800f10ce263400580f104fa03de0328380811f003c047802681df055420181f901ee11040cb40cf9476284405789bc8193100c04d81f9061a053205aca3d142626fc01c80ae812302440c94095947626f401c82ae812309fc0d8408f801e011c17c8172801f047c007894b006a0c9c04789b506ee01ac0ff809102ba151c257865915ce189c1cc80b503d213fc06480cf02c60a4c1588481031a2b6c30f408f801e011c17c8a33023a252c01a898d00ca002c13e80f10196177c04a400f808e061c153818704ea076c17c800f00360adc047841b01de06644a389b1064e0ddc2e982e0833303c40bc40ef83b60b9c49f89ad01920ddc0ff821b05c1003e0ed800f021a054404780ef12a628ec508803f1379064e1bb81c882f3076c0bc418785f2064c0378187141d064e0cc829f021a106c0778a3b142203c40c9419984d6023a086c403021a15620c9c193006a048c0fd809b045903be20d80ef033203c40d8c2f9030e28e20ccc5ad127e0cac21786590d7a283c222858281df06644a38035064e085c0778a388333064c01a816683270be44a881878a4210620b3c5df03a9023e4aa8a3d006a0c9c50980f1042e0f8414b8a6480ab0f84142404780aa295402389dd011e01cc0db404780aa28dc02a8a55011e011c16880f500e629740c38a610a3e13442d0845302ce0e020c3c0f502d301cc0b6408f80aa293402a8a55030e28da02ac04700aa023c51a822502d201cc1c0827d141505a652589db044a28d401d827306c6263c0328431027f18ac52b81b108ce296a090c6610f95023e02a8225008e023c19a836f00e6002c090866115260c642b489d4811f011c02a8225051e023c13980ff02d20662047c27301fe04fc17981930702023c13e803b138d064e4c48065032628ea02ac055008e28d450581e181e215da0d4ca5b02db09fc1c04143860e05b202ac05505a2011a02ac14300e60dbc19a8047044e002c0c585691475009e013815508a607643f38253043e0152041c3090105059e13c8166834b01ac0328978833f00e41bb825c82e701e40b94143844e050c0588a33001609f41c080468287089c023827301fe050c4c48023032608720ccc2491471)))) (q (q (ReplayFast.packedGroup 6 0xcd4005828100b210cc30e8103003e019c0a48990812324ac4a7837300222534495894f127e10dc14081ed042a0152047c011004e26fc52d899712aa023c530801700f9023e00f8031015e284a045c05b005102162198aab0cea0c2c19d407d8162002a03ac0f901f9017607a8281086e12640a1823280b70044379826103b2114c19784df028204ec02e84c904e6038a020c09d04e9009e013807d1461009e02d8075136628fc042804114820c4c52180270115010651f8041140d02260ec811708a5021602d8a4480eb15ec02dc05b0022027202dc05b011d01c613b89a880b701c402d8011009d016e0dd805b00e3025400b846714ba09d41328951006202bc50740098012252a012c155049e0092036c037006624ba01fc10d007e08d2025c00100560d0c009402b802611340158013002228c403680008057004c07c806d00560cd4009801105f200040258a47149208044c5800b00e609fc078808908721b043618611155617940b58165010a13a2025c001148500ae009844d00da00ac0098011009500ae0158013002201c400984d3033901c60008a448097000451f402b805602aa009c0130096054c0278013009606ec51c80130096054c0dd805b826a293a025c05b146a012c038805b101a0914015820501d2292c0398a0b04fa02442f64071814a016e046804b80ea016c025807114ad024611981eb0c722aac09b4075814a016e025805b00ea28e4038c647101a01c4009407580b60004518405b8026012c005807500b62914020c43501ea01041e982bd077a0d3c33886a1047101d6025805b147d01c626883950b42049c087405b809600044068245040a1a6c00984d503c602a40af85170b6e0d9c05685a509da07dc059800b0c86293a025c29f0096004c000857a8027004c038823f002601d4015805b001501d603880a480b7016c038c08d002500ae102880d070a135c21387e50279004e0098071009e00aa038c4790057004c015800b00b7029452583a9101a091452d828300e228d407882330c7218d455586270d7a016c084402b80260a7c02580a4802700ac1c5807504de002c03783a901a200a414682650162004c10680910141004e005841b002501d623c802a80db0814199880c8057026c036800b01e6203412283a90056292405d8a3e8057026c1d4806d101a0914005828d01a201d405a887d083600ac05140b5801602d405b8639155602fc1848164816f03cc58880c7147501d651e8a53018217dc43e838880db0a3404d80d1075200040368139005701d401586fb0035026e14f804b005601b611380011462281c5218a4906a610dc07f806d148e026c0fd83a10c5619d428a8a4507a60312009c0b101b6207c05b82f11476004c51b40b794a216b452640b1947a0bc452940a38016089c20d80ff019e02ec05180b1003e02dc1b386430c960fac4ea40b7816e0fac4ea83811271033e51f8a3309b62762063c18b07d20d9c05b40bb817628c205ac0b5147d02ae025829e809f013c51a40a580022902050c37913aa251c51980ab0149024607a80ab018e0e3c0488921006625f2048c35101220b6c05040c793b2252c3638033044103160dc81e30c9a0394056401388720a0c2d68013038a0d9c27d81fb063e20e426081bc8187126410c8671048a189c20e81c0817701cc13f8b110c7218d45558627017502fe0388aab0cea105c2e4833e8163262405f897c8147028c05889d4818328f452989e3017f0fac2fb40b7899e0aaa05aca3314a629441f48218816310cc588838f0fea18e418881ac806b00d401d893c809701e41c282050336030402581bc815701cc0eb40a5886600cc0e8409780620d5204ac27b04c2119c06b8452811f06ec4dd407d837628e2036c27f038a0d140fd86c3038218840f7406792fa08344ca4057937a044410689a880ab254c106893880a318ac05b404f80b2292a023c433028d011651f8a33136a294c01482af0062252a01fc2f901f62cc200cc06d00cd005619380c28013007c4c6400784ae026c0aa81448003000407c8001001200041218001000e0064021808d01d2296401f824b07de282c0378014807f02342e1401584fa093416c84fd0be1001e00080f90002001c004c08d14a9001e000808d14b603a451a827f000e000c1c0812a800f023451a80e9000e25340048035017a292a003c1e1000d00260468a3501d2253401a800700de177c09f4007811a282a000c001089a011a000c00114c228dc00389b900120054035816c8013044c004801581e22832004c06b00720d040ea40078002298451b827f002a001c00480350702253a00ac00114c228dc02382f9002a2934039803f0a7a056c02288671322008c0068669073602aa022c8d711b6044c4a7807304fe029400685df02460ad432f86c30c5618e425781e704620db4104825b053217f458a86d1166a2b942c182890af900fe000804714c228dc00a8a4d007e056c0b4403f8002297c0238a61146e00545268073061e044c4a78327007e00044a783270226011c5308a37002a0ee40ad811f149a01cc530827f014a003410b86c307ca06841cd8582802b00540378a0c802b01e417c80fd002900fe4ee836901da085a00ac113141a003e07881668003011c0078015007e0004027804503fe01cc1b7833500a2002c0c2820f0a8e) (ReplayFast.packedGroup 6 0x268c0b38043134900660828002802f0ce400140158016004409c80448007001c00882f9000600ac4c54007889a0194000800b0022001c13f801507022524019801f02cd001e0088a49000e29f40088251005229ea003c01114920194000800b049604144b18033003e040433640018002001601e80128003004400389f113ea000401189f2800311340028001002224ec010800713e2002c4fc827f012e26ac01c802d12fe019400a4001800e000400b8019050e27f200cc1050046277a00bc10513b900060828005020a13d40004007802e04140038017001601cc00a8019089a27fa00cc2870626280a003c019002e001c0058073017a0054226803480330cb400bc00700020a1c4ef40078022001c22689f8800f001c29e800d00e6002c00ac80101721cf2003c3b9000e004400a89ab13ee06e400e40158032002c0ff801503d604c431580a70022000c082893b023604ba00ac01103fe029c0018053002a046c06589ca801700f40788011140e03c400580010006091c00b40458952048a015c02b040101060158718807300ac14f403180562b3a00dc01b005703e401540078026001a015c0cd001100560538039002a00c449d4029839e038412a81be803b00bc0e58129005206d200bc017013e110400e402983a604a411e402780e601ac4e0402580e601944cf402389ae067200ec38501cd006600889f300220d0c4fb4015807601b2009c04b0005003601580028013004c001400793b6001600889d68007000c002800900020a1c51c4005800600145198a35011a26c4004800d0236020c51d800b0346001c4ea400d946a037c5024005800628d44d88009044e0234002800109ae0bdc035803900920a52002c11b004609cc4c4400380060014004804f0001001600189b7001a000c0048001000a26f402389ba800b000c00289b500120fa42fb800a801b000c00289b500e603d4004800103b6046c49585d7071e0c9c54989bf062e1f444de836702e10016001800505ca0d2403b8273008202344db4005800600344df800504fe000c4d682a70099003e07d80c8800b000c004800d137e076c002400d8012000426b82f700062c644dd4005800626b4153800e80070054006800b04fa046c00280030701005600c800d00520022006c00d002a007401180251301007613e800500060e0400e402581f209d200ec01d04ca03e41364015801200040068015002f149401340158012000426b800d033a283c00c800d001200e407880690a5209f431c8233048a07040df84530386009407d8145029e005400b8954804b09f403480f1002e278c03f8a66801b00640068003000a046c0d48045004a0032022c00d0236001400180190352003408d8023003a00140018019011a09b41088380801b0064004800d0053056c01c805500a100360318009003200e4006801714b5003600084d705ee00e4006810b002e2992006c045011a00e4000805700be0d0400686ab0cbe005c0148a6680af000426b803900d61c341a085890cee09a431c860913c2299c02e8a10808b01ac0db4019801200041898009003201145258057055a046a02bc0450012006452580390002002c07888910cbe145c1b88099095e0c940e6894c808b002400c8045004b007408d802308a60914004800b004a0b4402b828e804b009402bc3710c850096046828f14a226340aa802507d205f408a40458012006400580f50012006401c80010222224433b80450a4616d402b856b02b215741f082570c82276202bc055149d011607a85290c72011422982451539011601c88910cbe03d402a8a510312252a00cc01908ce295a00cc0f5008a000c08d80230ad20062022c0f508ce0bdc01c8001008a08dc02c8a110e1a015a02cc0391122298c02bc65f0312254202ac3710072021a00cca0b00322602028c01714a5013e14389ba808f07642b580d4808b11240ec8453045e0222014c03907d208a41678316804f0bdc26b84ba801300a40048a31004e29244d98a0701e20a04034838080830be403a4029801228c450380f1004e29244a486931366008400bc27f00d60152004c011001228d41138011001228d40138a3d002e28cc21989b10052251c1758146802f016c0048027147a26c44a380411312007c0188017146e004451a8a0500d2105c0284041802228d400cc08d04e9002604580110012013c005801905e226d200cc009001601bc0208011009e03d4178894b0062046c0b3400980320022020c0090022009c52d807d003300440204009811600440478045002e013c07a80610032011c00180590011011e01880f5008e015c4c6404580220114031c0f101ea282a00cc019136901864a5801980320166042810680af01840b340558356048a022c08f004e016402a8a4d0012011202ac027011e069402a828d0022018c44389b7068e25e44d6827f018610dc1f0832306420dfc06c8057022214f42d681c5068a0f8c1f380db0e6e07f436082a501a6184422a809280c7023c0d28055002200c40338a551322283400f806304fa06bc3048abd158e2774259805c80cf023c0d2805500620994157405580222534495894f127e09f421b81ff038a0b0402a405980b2006404286c10c7210cc19a800b050205bc2c18233048a07040fd809100ce26e4162816100f6083403840678c26)) (q (ReplayFast.packedGroup 2 0xbe402f801b000600bc009400385f2000c00c800700f200c2003c011000e005c001897b020a001c00880171246046c0088007002e261413e806b000200dc00580970b12268455e831300290066001801900220be40128041004d006600380010016004417c80170032046c491803302ee18e44c2827d0f3e) (q (ReplayFast.packedGroup 1 0xf40068003000228c2001c03f001d00060008003065a004a000c00b0002000c01d8007086218ac00981cf1002091439e81fb03ca07ac04081b2800f) (ReplayFast.packedGroup 0 0xf400480050022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19335 : (runProg 6 (evenMask 217) (s19335,get4 s19335 0) p19335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h34 h50 h67 h74 h77 h83 h85 h89 h98 h115 h116 h118
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s19335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5704,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u83 Z1180 83),(R Z7395 u58 58),(R u83 Z1180 83),(R u83 Z1180 83)⟩,Z2230,Z3397⟩,⟨⟨Z262,(R Z6110 u77 77),Z262,Z262⟩,⟨Z1485,Z7814,Z1485,Z1485⟩,(R u48 Z2411 48),Z3759⟩,⟨⟨(R u74 Z489 74),Z6574,(R u74 Z489 74),(R u74 Z489 74)⟩,(R u50 (R u34 Z1726 34) 50),Z2815,Z4600⟩,⟨⟨(R Z721 u77 77),(R (R Z6932 u18 18) u77 77),(R Z721 u77 77),(R Z721 u77 77)⟩,Z2015,(R (R Z3130 u53 53) u57 57),Z5137⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5749,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u96 Z1236 96),(R (R Z7458 u58 58) u77 77),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2269 112),Z3509⟩,⟨⟨Z297,(R Z6282 u58 58),Z297,Z297⟩,(R u32 Z1534 32),(R u112 Z2475 112),Z3831⟩,⟨⟨Z513,(R Z6717 u18 18),Z513,Z513⟩,(R (R Z1815 u67 67) u115 115),(R u113 Z2927 113),Z4779⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7005,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2048 48),(R u118 Z3189 118),Z5192⟩⟩,⟨⟨⟨Z158,Z5872,Z158,Z158⟩,⟨(R u74 Z1353 74),(R Z7532 u18 18),(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2332,Z3579⟩,⟨⟨(R Z349 u67 67),(R Z6346 u77 77),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1600 96),(R u116 Z2673 116),Z3871⟩,⟨⟨Z554,(R Z6784 u77 77),Z554,Z554⟩,Z1905,Z3018,Z4904⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z7137,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,Z2110,Z3262,Z5271⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6038,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1425 32),(R Z7563 u18 18),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2361 48),Z3663⟩,⟨⟨Z401,(R (R Z6392 u18 18) u58 58),Z401,Z401⟩,(R u96 Z1649 96),(R u118 Z2770 118),Z4152⟩,⟨⟨Z628,Z6854,Z628,Z628⟩,(R u118 Z1966 118),(R Z3050 u115 115),Z5058⟩,⟨⟨(R u116 Z1035 116),(R Z7318 u18 18),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2189,Z3326,Z5541⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u32 Z1203 32),(R (R Z7403 u18 18) u77 77),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2236,Z3437⟩,⟨⟨Z276,(R Z6116 u18 18),Z276,Z276⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z7849 u58 58),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u112 Z2431 112),Z3763⟩,⟨⟨(R u74 Z497 74),(R Z6618 u58 58),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u50 (R u34 Z1731 34) 50),(R Z2834 u115 115),Z4688⟩,⟨⟨Z740,(R (R Z6948 u18 18) u89 89),Z740,Z740⟩,Z2021,Z3150,Z5144⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1244 96),(R (R Z7471 u58 58) u77 77),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2285 112),Z3522⟩,⟨⟨Z308,(R (R Z6294 u18 18) u77 77),Z308,Z308⟩,(R u96 Z1556 96),(R u112 Z2479 112),Z3855⟩,⟨⟨Z529,Z6732,Z529,Z529⟩,(R u116 Z1850 116),(R Z2942 u89 89),Z4849⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7054 u18 18),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2064 112),Z3207,Z5217⟩⟩,⟨⟨⟨Z165,Z5956,Z165,Z165⟩,⟨Z1372,(R Z7538 u18 18),Z1372,Z1372⟩,Z2342,Z3616⟩,⟨⟨Z354,(R Z6366 u18 18),Z354,Z354⟩,(R u96 Z1605 96),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3875⟩,⟨⟨(R Z562 u67 67),(R Z6797 u18 18),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1920,Z3028,Z4927⟩,⟨⟨(R (R Z1015 u18 18) u52 52),(R (R Z7296 u77 77) u89 89),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,Z2128,(R u48 (R u32 Z3283 32) 48),Z5305⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6046 u18 18),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1432 32),(R (R Z7702 u58 58) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2375 112),Z3670⟩,⟨⟨Z406,(R Z6400 u18 18),Z406,Z406⟩,(R u96 Z1653 96),(R u118 Z2780 118),Z4172⟩,⟨⟨Z640,(R Z6860 u58 58),Z640,Z640⟩,Z1980,(R (R Z3078 u52 52) u58 58),Z5069⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R Z7349 u89 89),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,Z2203,Z3333,Z5583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1215 32),(R (R Z7409 u18 18) u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2247 48),Z3447⟩,⟨⟨Z283,(R Z6160 u58 58),Z283,Z283⟩,(R u32 Z1520 32),(R u112 Z2435 112),Z3822⟩,⟨⟨(R u74 Z504 74),(R Z6642 u58 58),(R u74 Z504 74),(R u74 Z504 74)⟩,Z1783,(R Z2839 u115 115),Z4740⟩,⟨⟨Z749,(R Z6955 u18 18),Z749,Z749⟩,Z2027,Z3155,Z5160⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5837,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1279 u17 17) u57 57),(R (R Z7513 u18 18) u89 89),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,Z2311,Z3531⟩,⟨⟨Z320,(R Z6318 u77 77),Z320,Z320⟩,(R u32 Z1575 32),(R u112 Z2483 112),Z3861⟩,⟨⟨Z539,Z6741,Z539,Z539⟩,(R u116 Z1863 116),Z2991,Z4854⟩,⟨⟨Z926,(R (R Z7084 u18 18) u89 89),Z926,Z926⟩,(R u112 Z2071 112),Z3235,Z5258⟩⟩,⟨⟨⟨Z186,(R Z5976 u18 18),Z186,Z186⟩,⟨(R u83 Z1395 83),(R Z7544 u18 18),(R u83 Z1395 83),(R u83 Z1395 83)⟩,(R Z2346 u77 77),Z3620⟩,⟨⟨Z360,(R Z6374 u18 18),Z360,Z360⟩,(R u32 Z1628 32),(R u118 (R u113 Z2712 113) 118),Z3880⟩,⟨⟨(R Z588 u10 10),(R (R Z6803 u18 18) u58 58),(R Z588 u10 10),(R Z588 u10 10)⟩,(R u34 Z1931 34),Z3035,Z5003⟩,⟨⟨(R u83 Z1021 83),(R (R Z7304 u58 58) u77 77),(R u83 Z1021 83),(R u83 Z1021 83)⟩,Z2135,(R u112 (R u96 Z3309 96) 112),Z5362⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6074,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1450 96),(R Z7729 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2386 112),Z3701⟩,⟨⟨(R u1 Z423 1),(R Z6508 u89 89),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u96 Z1657 96),(R u118 (R Z2785 u114 114) 118),Z4224⟩,⟨⟨Z679,(R Z6866 u58 58),Z679,Z679⟩,Z1990,Z3101,Z5077⟩,⟨⟨(R u118 Z1137 118),Z7362,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2212,Z3341,Z5649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5743,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1221 32),(R (R Z7440 u77 77) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2255 48),Z3455⟩,⟨⟨Z292,(R Z6250 u89 89),Z292,Z292⟩,(R u32 Z1530 32),(R u48 Z2461 48),Z3827⟩,⟨⟨(R u74 Z508 74),(R Z6692 u58 58),(R u74 Z508 74),(R u74 Z508 74)⟩,(R (R Z1791 u33 33) u51 51),(R u118 (R u116 Z2878 116) 118),Z4767⟩,⟨⟨Z775,(R Z6988 u89 89),Z775,Z775⟩,(R u48 Z2039 48),(R (R Z3179 u54 54) u58 58),Z5184⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5865,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z7519 u18 18) u58 58) u89 89),(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z1333 u10 10) u18 18) u58 58)⟩,Z2315,Z3560⟩,⟨⟨Z330,(R Z6334 u77 77),Z330,Z330⟩,(R u32 Z1579 32),(R u113 Z2515 113),Z3866⟩,⟨⟨Z545,(R Z6765 u18 18),Z545,Z545⟩,(R (R Z1896 u33 33) u53 53),(R Z2997 u114 114),Z4863⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z7091 u18 18),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z2083,Z3253,Z5264⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6014,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1409 u89 89),(R Z7550 u18 18),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u48 Z2351 48),Z3645⟩,⟨⟨Z380,(R Z6386 u18 18),Z380,Z380⟩,(R u96 Z1643 96),(R u113 Z2724 113),Z4124⟩,⟨⟨Z616,(R Z6835 u89 89),Z616,Z616⟩,Z1954,Z3044,Z5015⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),(R Z7312 u18 18),(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,Z2168,Z3321,Z5459⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6092 u58 58),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1466,(R Z7794 u58 58),Z1466,Z1466⟩,(R u48 Z2405 48),Z3719⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z6524 u58 58) u89 89),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u113 (R u65 Z1705 65) 113),Z2796,Z4512⟩,⟨⟨Z695,(R Z6887 u18 18),Z695,Z695⟩,Z2004,Z3115,Z5100⟩,⟨⟨(R Z1142 u85 85),Z7369,(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2224,Z3384,Z5671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5706,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u83 Z1191 83),(R Z7396 u58 58),(R u83 Z1191 83),(R u83 Z1191 83)⟩,Z2231,Z3424⟩,⟨⟨Z263,(R Z6112 u77 77),Z263,Z263⟩,⟨(R u21 Z1486 21),(R Z7815 u58 58),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u112 Z2428 112),Z3760⟩,⟨⟨(R u74 Z491 74),(R Z6590 u58 58),(R u74 Z491 74),(R u74 Z491 74)⟩,(R u50 (R u34 Z1728 34) 50),Z2821,Z4632⟩,⟨⟨Z724,(R (R Z6935 u77 77) u89 89),Z724,Z724⟩,Z2016,(R (R Z3131 u53 53) u57 57),Z5138⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5752,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u96 Z1238 96),(R Z7460 u77 77),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2273 112),Z3514⟩,⟨⟨Z298,(R Z6284 u58 58),Z298,Z298⟩,(R u32 Z1535 32),(R u112 Z2476 112),Z3832⟩,⟨⟨Z518,Z6722,Z518,Z518⟩,(R (R Z1817 u67 67) u115 115),(R u113 Z2930 113),Z4802⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7007,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2050 48),Z3190,Z5203⟩⟩,⟨⟨⟨Z159,(R Z5895 u77 77),Z159,Z159⟩,⟨(R Z1355 u89 89),(R Z7535 u18 18),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2333,Z3613⟩,⟨⟨(R Z351 u67 67),(R Z6348 u77 77),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1602 96),(R u116 Z2674 116),Z3872⟩,⟨⟨Z557,(R Z6785 u77 77),Z557,Z557⟩,Z1906,(R (R Z3020 u51 51) u57 57),Z4910⟩,⟨⟨Z989,(R Z7171 u58 58),Z989,Z989⟩,Z2116,Z3264,Z5280⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6040,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1426 32),(R (R Z7564 u18 18) u58 58),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2362 48),Z3665⟩,⟨⟨Z403,(R Z6394 u18 18),Z403,Z403⟩,(R u96 Z1650 96),(R u118 Z2774 118),Z4160⟩,⟨⟨Z630,Z6855,Z630,Z630⟩,(R u118 Z1970 118),(R Z3051 u115 115),Z5062⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z7319 u18 18),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,Z2192,Z3327,Z5558⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5720,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u32 Z1209 32),(R (R Z7404 u18 18) u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2238,Z3443⟩,⟨⟨Z277,(R Z6126 u89 89),Z277,Z277⟩,⟨(R (R Z1516 u77 77) u85 85),Z7851,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2432 112),Z3764⟩,⟨⟨(R u74 Z498 74),(R Z6620 u58 58),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u50 (R u34 Z1732 34) 50),(R Z2835 u115 115),Z4716⟩,⟨⟨Z744,(R Z6950 u18 18),Z744,Z744⟩,Z2022,Z3152,Z5145⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5813,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u96 Z1245 96),(R Z7473 u77 77),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2286 112),Z3524⟩,⟨⟨Z309,(R (R Z6306 u77 77) u89 89),Z309,Z309⟩,(R u96 Z1558 96),(R u112 Z2480 112),Z3856⟩,⟨⟨Z530,(R Z6734 u18 18),Z530,Z530⟩,(R u116 Z1852 116),Z2984,Z4850⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7059,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2065 112),Z3211,Z5236⟩⟩,⟨⟨⟨Z179,Z5958,Z179,Z179⟩,⟨Z1376,(R Z7539 u18 18),Z1376,Z1376⟩,(R Z2343 u77 77),Z3617⟩,⟨⟨Z356,(R Z6370 u18 18),Z356,Z356⟩,(R u96 Z1606 96),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3876⟩,⟨⟨(R Z563 u67 67),(R Z6798 u18 18),(R Z563 u67 67),(R Z563 u67 67)⟩,Z1922,Z3029,Z4932⟩,⟨⟨(R u83 Z1017 83),(R Z7298 u77 77),(R u83 Z1017 83),(R u83 Z1017 83)⟩,Z2131,(R u48 (R u32 Z3284 32) 48),Z5306⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z6048 u18 18),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1440 96),(R Z7704 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2376 112),Z3672⟩,⟨⟨(R u1 Z417 1),(R Z6498 u89 89),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1654 96),(R u118 (R Z2781 u114 114) 118),Z4176⟩,⟨⟨Z643,Z6861,Z643,Z643⟩,Z1983,(R u116 Z3080 116),Z5070⟩,⟨⟨Z1095,(R (R Z7350 u58 58) u89 89),Z1095,Z1095⟩,Z2204,Z3335,Z5586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5727,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1216 32),(R (R Z7410 u18 18) u77 77),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2248 48),Z3449⟩,⟨⟨Z286,(R Z6234 u77 77),Z286,Z286⟩,(R u32 Z1521 32),(R u112 Z2436 112),Z3823⟩,⟨⟨(R u74 Z505 74),Z6648,(R u74 Z505 74),(R u74 Z505 74)⟩,(R (R Z1786 u33 33) u51 51),(R Z2865 u52 52),Z4751⟩,⟨⟨(R Z772 u77 77),(R (R Z6956 u18 18) u58 58),(R Z772 u77 77),(R Z772 u77 77)⟩,Z2028,Z3156,Z5164⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5849,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1280 u17 17) u57 57),(R (R Z7514 u18 18) u89 89),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,Z2312,Z3555⟩,⟨⟨Z322,(R Z6320 u77 77),Z322,Z322⟩,(R u32 Z1576 32),(R u112 Z2484 112),Z3862⟩,⟨⟨Z541,(R Z6745 u58 58),Z541,Z541⟩,(R Z1866 u98 98),(R Z2993 u114 114),Z4855⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z7086 u18 18),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R u112 Z2073 112),Z3236,Z5259⟩⟩,⟨⟨⟨Z187,(R Z5986 u89 89),Z187,Z187⟩,⟨(R u83 Z1403 83),(R Z7545 u18 18),(R u83 Z1403 83),(R u83 Z1403 83)⟩,(R Z2347 u77 77),Z3639⟩,⟨⟨Z366,(R Z6375 u18 18),Z366,Z366⟩,(R u32 Z1629 32),(R u118 (R u113 Z2713 113) 118),Z3881⟩,⟨⟨(R Z591 u10 10),(R Z6804 u18 18),(R Z591 u10 10),(R Z591 u10 10)⟩,(R u34 Z1937 34),Z3037,Z5005⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),(R Z7306 u77 77),(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,Z2136,(R u112 (R u96 Z3310 96) 112),Z5368⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z6076,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1451 96),(R Z7773 u58 58),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2389 112),Z3703⟩,⟨⟨(R u1 Z424 1),(R Z6518 u89 89),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1658 96),(R u118 (R Z2786 u114 114) 118),Z4236⟩,⟨⟨Z680,Z6868,Z680,Z680⟩,Z1993,Z3105,Z5083⟩,⟨⟨(R u118 Z1139 118),Z7366,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2217,Z3351,Z5658⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5744,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u96 Z1229 96),(R (R (R Z7441 u58 58) u77 77) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2259 48),Z3456⟩,⟨⟨Z293,(R Z6252 u89 89),Z293,Z293⟩,(R u32 Z1531 32),(R u48 Z2465 48),Z3828⟩,⟨⟨(R u74 Z510 74),Z6700,(R u74 Z510 74),(R u74 Z510 74)⟩,Z1796,(R u118 (R u116 Z2879 116) 118),Z4769⟩,⟨⟨Z777,(R (R Z6989 u58 58) u89 89),Z777,Z777⟩,(R u48 Z2044 48),(R (R Z3180 u54 54) u58 58),Z5185⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u74 Z1347 74),(R (R Z7520 u18 18) u89 89),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2319,Z3561⟩,⟨⟨Z336,(R (R Z6338 u58 58) u77 77),Z336,Z336⟩,(R u32 Z1580 32),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3868⟩,⟨⟨Z548,Z6770,Z548,Z548⟩,(R (R Z1897 u33 33) u53 53),(R Z2998 u114 114),Z4875⟩,⟨⟨(R u83 Z967 83),(R (R Z7092 u18 18) u58 58),(R u83 Z967 83),(R u83 Z967 83)⟩,(R (R Z2107 u33 33) u57 57),Z3258,Z5265⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6022,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1414 32),(R Z7551 u18 18),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2352 48),Z3647⟩,⟨⟨Z386,(R Z6387 u18 18),Z386,Z386⟩,(R u96 Z1645 96),(R u118 Z2763 118),Z4136⟩,⟨⟨Z619,(R (R Z6836 u58 58) u89 89),Z619,Z619⟩,(R u118 Z1958 118),(R Z3046 u115 115),Z5053⟩,⟨⟨(R u116 Z1028 116),(R Z7313 u18 18),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u74 Z2169 74),Z3323,Z5501⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z6094,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1476,(R Z7795 u58 58),Z1476,Z1476⟩,(R u48 Z2406 48),Z3733⟩,⟨⟨(R u65 Z447 65),(R Z6530 u89 89),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u34 Z1723 34),Z2797,Z4536⟩,⟨⟨(R Z697 u10 10),Z6892,(R Z697 u10 10),(R Z697 u10 10)⟩,Z2009,Z3121,Z5101⟩,⟨⟨Z1148,Z7373,Z1148,Z1148⟩,Z2226,Z3385,Z5692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5707,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u83 Z1193 83),(R (R (R Z7400 u18 18) u77 77) u89 89),(R u83 Z1193 83),(R u83 Z1193 83)⟩,Z2233,Z3427⟩,⟨⟨Z267,(R Z6114 u18 18),Z267,Z267⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z7816 u58 58),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u112 Z2429 112),Z3761⟩,⟨⟨(R u74 Z492 74),Z6604,(R u74 Z492 74),(R u74 Z492 74)⟩,(R u50 (R u34 Z1729 34) 50),Z2828,Z4652⟩,⟨⟨Z735,(R Z6937 u77 77),Z735,Z735⟩,Z2019,Z3132,Z5139⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5785,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1241 96),(R (R Z7465 u58 58) u77 77),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2274 112),Z3519⟩,⟨⟨Z299,Z6288,Z299,Z299⟩,(R u96 Z1546 96),(R u112 Z2477 112),Z3852⟩,⟨⟨Z519,Z6724,Z519,Z519⟩,Z1818,(R u113 Z2933 113),Z4827⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7008,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2058 112),(R u118 Z3193 118),Z5211⟩⟩,⟨⟨⟨Z161,(R Z5942 u58 58),Z161,Z161⟩,⟨Z1360,(R (R Z7536 u18 18) u58 58),Z1360,Z1360⟩,Z2335,Z3614⟩,⟨⟨(R Z352 u67 67),(R (R Z6358 u18 18) u89 89),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1603 96),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3873⟩,⟨⟨(R Z559 u67 67),(R Z6792 u77 77),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1907,(R (R Z3023 u51 51) u57 57),Z4916⟩,⟨⟨(R (R Z1010 u18 18) u19 19),Z7172,(R (R Z1010 u18 18) u19 19),(R (R Z1010 u18 18) u19 19)⟩,Z2121,(R u48 (R u32 Z3274 32) 48),Z5303⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z6042 u77 77),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1430 32),(R (R Z7565 u18 18) u58 58),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2363 48),Z3666⟩,⟨⟨Z404,(R Z6396 u18 18),Z404,Z404⟩,(R u96 Z1651 96),(R u118 Z2775 118),Z4164⟩,⟨⟨Z634,Z6856,Z634,Z634⟩,(R Z1972 u98 98),Z3052,Z5064⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z7344 u89 89),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2197,Z3328,Z5577⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5723,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u32 Z1210 32),(R (R Z7407 u18 18) u77 77),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2240,Z3445⟩,⟨⟨Z281,Z6142,Z281,Z281⟩,(R (R (R Z1517 u77 77) u85 85) u89 89),(R u112 Z2433 112),Z3820⟩,⟨⟨(R u74 Z500 74),Z6622,(R u74 Z500 74),(R u74 Z500 74)⟩,(R u34 (R Z1734 u33 33) 34),(R Z2836 u115 115),Z4720⟩,⟨⟨Z747,(R Z6951 u18 18),Z747,Z747⟩,Z2024,Z3153,Z5146⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1247 96),(R Z7485 u77 77),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2295,Z3525⟩,⟨⟨Z310,(R (R Z6308 u77 77) u89 89),Z310,Z310⟩,(R u96 Z1559 96),(R u112 Z2481 112),Z3859⟩,⟨⟨Z531,(R Z6737 u89 89),Z531,Z531⟩,Z1853,Z2985,Z4852⟩,⟨⟨Z920,(R (R Z7068 u18 18) u77 77),Z920,Z920⟩,(R u112 Z2067 112),Z3222,Z5242⟩⟩,⟨⟨⟨Z184,(R Z5970 u77 77),Z184,Z184⟩,⟨(R Z1385 u19 19),(R Z7542 u18 18),(R Z1385 u19 19),(R Z1385 u19 19)⟩,(R Z2344 u77 77),Z3618⟩,⟨⟨Z357,(R Z6372 u18 18),Z357,Z357⟩,(R u96 Z1607 96),(R u116 (R Z2680 u114 114) 116),Z3877⟩,⟨⟨(R Z564 u67 67),(R Z6799 u18 18),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1923,Z3031,Z4992⟩,⟨⟨(R u83 Z1018 83),(R Z7299 u77 77),(R u83 Z1018 83),(R u83 Z1018 83)⟩,Z2133,(R u112 (R u96 Z3300 96) 112),Z5309⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6058 u89 89),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1444 96),(R Z7708 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2378 112),Z3675⟩,⟨⟨(R u1 Z420 1),(R Z6502 u89 89),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1655 96),(R u118 (R Z2782 u114 114) 118),Z4184⟩,⟨⟨Z644,Z6862,Z644,Z644⟩,Z1988,(R u116 Z3092 116),Z5071⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R Z7351 u89 89),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,Z2205,Z3337,Z5597⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5731,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1218 32),(R (R Z7435 u77 77) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2253 48),Z3451⟩,⟨⟨Z287,(R Z6238 u18 18),Z287,Z287⟩,(R u32 Z1522 32),(R u112 Z2437 112),Z3824⟩,⟨⟨(R u74 Z506 74),Z6652,(R u74 Z506 74),(R u74 Z506 74)⟩,(R (R Z1788 u33 33) u51 51),(R (R Z2866 u52 52) u54 54),Z4757⟩,⟨⟨(R Z773 u77 77),(R Z6957 u18 18),(R Z773 u77 77),(R Z773 u77 77)⟩,(R u48 Z2035 48),Z3157,Z5173⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R (R Z7515 u18 18) u89 89),Z1307,Z1307⟩,Z2313,Z3557⟩,⟨⟨Z323,(R Z6322 u77 77),Z323,Z323⟩,(R u32 Z1577 32),(R u112 Z2485 112),Z3863⟩,⟨⟨Z542,Z6746,Z542,Z542⟩,Z1871,(R Z2994 u114 114),Z4857⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z7087 u18 18),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R u112 Z2074 112),Z3248,Z5262⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5994,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u83 Z1404 83),(R Z7548 u18 18),(R u83 Z1404 83),(R u83 Z1404 83)⟩,Z2348,Z3641⟩,⟨⟨Z377,(R Z6376 u18 18),Z377,Z377⟩,(R u32 Z1636 32),(R u113 Z2718 113),Z3883⟩,⟨⟨(R u74 Z593 74),(R Z6805 u18 18),(R u74 Z593 74),(R u74 Z593 74)⟩,(R Z1948 u54 54),Z3038,Z5006⟩,⟨⟨(R u83 Z1023 83),(R (R Z7309 u18 18) u89 89),(R u83 Z1023 83),(R u83 Z1023 83)⟩,Z2165,Z3317,Z5414⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6088,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1452 96),Z7774,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2401,Z3704⟩,⟨⟨(R u1 Z426 1),(R Z6520 u89 89),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u113 (R u65 Z1701 65) 113),Z2787,Z4248⟩,⟨⟨(R Z693 u10 10),Z6879,(R Z693 u10 10),(R Z693 u10 10)⟩,Z1994,Z3108,Z5091⟩,⟨⟨(R u118 Z1140 118),(R Z7367 u58 58),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2219,Z3352,Z5662⟩⟩⟩,⟨⟨⟨⟨Z35,Z5745,Z35,Z35⟩,⟨(R u96 Z1232 96),(R Z7453 u77 77),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2260 48),Z3460⟩,⟨⟨Z294,Z6266,Z294,Z294⟩,(R u32 Z1532 32),(R u48 Z2471 48),Z3829⟩,⟨⟨(R u74 Z511 74),(R Z6706 u58 58),(R u74 Z511 74),(R u74 Z511 74)⟩,(R Z1812 u115 115),(R u113 Z2921 113),Z4773⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6991 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2045 48),(R Z3181 u58 58),Z5186⟩⟩,⟨⟨⟨Z141,Z5870,Z141,Z141⟩,⟨(R u74 Z1350 74),(R (R Z7521 u18 18) u89 89),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2326,Z3564⟩,⟨⟨(R Z347 u67 67),(R (R Z6340 u58 58) u77 77),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u32 Z1582 32),(R u116 Z2671 116),Z3869⟩,⟨⟨Z550,Z6778,Z550,Z550⟩,Z1899,Z2999,Z4900⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z7093 u18 18),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,(R (R Z2108 u33 33) u57 57),Z3260,Z5266⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6026,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1420 32),(R (R Z7561 u18 18) u58 58),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2359 48),Z3649⟩,⟨⟨Z391,(R Z6388 u18 18),Z391,Z391⟩,(R u96 Z1646 96),(R u118 Z2764 118),Z4144⟩,⟨⟨Z621,(R Z6838 u89 89),Z621,Z621⟩,Z1959,(R Z3047 u115 115),Z5056⟩,⟨⟨(R u116 Z1030 116),(R Z7316 u18 18),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u74 Z2172 74),Z3324,Z5505⟩⟩,⟨⟨⟨Z247,Z6096,Z247,Z247⟩,⟨(R u21 Z1483 21),Z7796,(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u48 Z2407 48),Z3756⟩,⟨⟨(R u74 Z486 74),(R Z6532 u89 89),(R u74 Z486 74),(R u74 Z486 74)⟩,(R u50 (R u34 Z1724 34) 50),Z2807,Z4548⟩,⟨⟨(R u74 Z714 74),(R Z6918 u18 18),(R u74 Z714 74),(R u74 Z714 74)⟩,Z2010,(R (R Z3127 u53 53) u57 57),Z5114⟩,⟨⟨(R u21 Z1163 21),(R Z7374 u58 58),(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2228,Z3388,Z5697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5712,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1198 u85 85),(R (R Z7402 u18 18) u77 77),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2235,Z3433⟩,⟨⟨Z270,(R Z6115 u18 18),Z270,Z270⟩,⟨(R (R Z1514 u85 85) u89 89),Z7817,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2430 112),Z3762⟩,⟨⟨(R u74 Z495 74),Z6616,(R u74 Z495 74),(R u74 Z495 74)⟩,(R u34 Z1730 34),Z2833,Z4668⟩,⟨⟨Z737,(R Z6945 u77 77),Z737,Z737⟩,Z2020,Z3145,Z5143⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5795,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u96 Z1242 96),(R Z7467 u77 77),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2279 112),Z3521⟩,⟨⟨Z300,Z6290,Z300,Z300⟩,(R u96 Z1547 96),(R u112 Z2478 112),Z3854⟩,⟨⟨Z522,(R Z6728 u58 58),Z522,Z522⟩,(R u34 Z1822 34),(R u113 Z2936 113),Z4848⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7013 u58 58),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2061 112),(R u118 Z3202 118),Z5213⟩⟩,⟨⟨⟨Z164,Z5954,Z164,Z164⟩,⟨Z1363,(R Z7537 u18 18),Z1363,Z1363⟩,Z2338,Z3615⟩,⟨⟨Z353,(R (R Z6360 u18 18) u89 89),Z353,Z353⟩,(R u96 Z1604 96),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3874⟩,⟨⟨(R Z560 u67 67),(R (R Z6795 u18 18) u89 89),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1919,(R (R Z3025 u51 51) u57 57),Z4926⟩,⟨⟨(R (R Z1014 u19 19) u52 52),(R (R Z7293 u18 18) u77 77),(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,Z2125,(R u48 (R u32 Z3280 32) 48),Z5304⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6044 u77 77),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1431 32),(R Z7566 u18 18),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2364 48),Z3668⟩,⟨⟨Z405,(R Z6398 u18 18),Z405,Z405⟩,(R u96 Z1652 96),(R u118 Z2776 118),Z4168⟩,⟨⟨Z639,Z6859,Z639,Z639⟩,Z1977,(R Z3075 u58 58),Z5068⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z7345 u89 89),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,Z2201,Z3331,Z5580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1212 32),(R (R (R Z7408 u18 18) u58 58) u77 77),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2243 48),Z3446⟩,⟨⟨Z282,(R Z6158 u58 58),Z282,Z282⟩,(R (R (R Z1518 u77 77) u85 85) u89 89),(R u112 Z2434 112),Z3821⟩,⟨⟨(R u74 Z501 74),Z6640,(R u74 Z501 74),(R u74 Z501 74)⟩,Z1765,(R Z2838 u115 115),Z4732⟩,⟨⟨Z748,(R Z6952 u18 18),Z748,Z748⟩,Z2025,Z3154,Z5147⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5834,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1278 u17 17) u57 57),(R (R Z7487 u58 58) u77 77),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,Z2305,Z3528⟩,⟨⟨Z318,(R Z6314 u77 77),Z318,Z318⟩,Z1572,(R u112 Z2482 112),Z3860⟩,⟨⟨Z538,Z6739,Z538,Z538⟩,(R u116 Z1854 116),Z2988,Z4853⟩,⟨⟨Z921,(R Z7075 u77 77),Z921,Z921⟩,(R u112 Z2070 112),Z3234,Z5248⟩⟩,⟨⟨⟨Z185,(R Z5974 u18 18),Z185,Z185⟩,⟨(R u83 Z1394 83),(R (R Z7543 u18 18) u58 58),(R u83 Z1394 83),(R u83 Z1394 83)⟩,(R Z2345 u77 77),Z3619⟩,⟨⟨Z359,(R Z6373 u18 18),Z359,Z359⟩,(R u96 Z1608 96),(R u118 (R u113 Z2708 113) 118),Z3878⟩,⟨⟨Z565,(R Z6802 u18 18),Z565,Z565⟩,Z1924,Z3032,Z5001⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),(R Z7303 u77 77),(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,Z2134,(R u112 (R u96 Z3306 96) 112),Z5312⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z6066,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1446 96),(R (R Z7727 u58 58) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2385 112),Z3699⟩,⟨⟨(R u1 Z421 1),(R Z6506 u89 89),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1656 96),(R u118 (R Z2783 u114 114) 118),Z4212⟩,⟨⟨Z671,Z6865,Z671,Z671⟩,Z1989,(R u116 Z3093 116),Z5072⟩,⟨⟨(R u118 Z1134 118),(R Z7352 u89 89),(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2209,Z3339,Z5603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1219 32),(R (R Z7436 u77 77) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2254 48),Z3452⟩,⟨⟨Z289,(R Z6240 u18 18),Z289,Z289⟩,(R u32 Z1523 32),(R u48 Z2457 48),Z3826⟩,⟨⟨(R u74 Z507 74),(R Z6690 u58 58),(R u74 Z507 74),(R u74 Z507 74)⟩,(R (R Z1789 u33 33) u51 51),(R u118 (R u116 Z2867 116) 118),Z4763⟩,⟨⟨(R Z774 u77 77),(R Z6958 u18 18),(R Z774 u77 77),(R Z774 u77 77)⟩,(R u48 Z2038 48),Z3158,Z5183⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5862,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1330 u10 10) u58 58),(R (R Z7518 u18 18) u89 89),(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,Z2314,Z3559⟩,⟨⟨Z326,(R Z6324 u77 77),Z326,Z326⟩,(R u32 Z1578 32),(R u112 Z2487 112),Z3864⟩,⟨⟨Z544,Z6747,Z544,Z544⟩,(R (R Z1894 u33 33) u53 53),(R Z2996 u114 114),Z4858⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z7088 u18 18),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R u112 Z2076 112),Z3252,Z5263⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6002,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u83 Z1406 83),(R (R Z7549 u18 18) u58 58),(R u83 Z1406 83),(R u83 Z1406 83)⟩,(R u48 Z2350 48),Z3644⟩,⟨⟨Z379,(R Z6385 u18 18),Z379,Z379⟩,(R u32 Z1642 32),(R u113 Z2719 113),Z4044⟩,⟨⟨(R u74 Z605 74),(R Z6830 u89 89),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u118 Z1953 118),Z3041,Z5007⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),(R Z7311 u18 18),(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,(R u74 Z2166 74),Z3319,Z5417⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6090 u58 58),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1457 96),Z7775,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2404 48),Z3706⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z6522 u58 58) u89 89),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u113 (R u65 Z1704 65) 113),Z2795,Z4508⟩,⟨⟨(R Z694 u10 10),(R Z6882 u58 58),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1996,Z3109,Z5097⟩,⟨⟨(R u118 Z1141 118),Z7368,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2223,Z3375,Z5666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5746,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1235 96),(R Z7457 u77 77),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2261 48),Z3462⟩,⟨⟨Z295,Z6268,Z295,Z295⟩,(R u32 Z1533 32),(R u112 Z2472 112),Z3830⟩,⟨⟨Z512,(R Z6708 u58 58),Z512,Z512⟩,(R (R Z1814 u67 67) u115 115),(R u113 Z2924 113),Z4775⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7001,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2047 48),(R (R Z3184 u54 54) u58 58),Z5189⟩⟩,⟨⟨⟨Z154,Z5871,Z154,Z154⟩,⟨Z1351,(R Z7531 u18 18),Z1351,Z1351⟩,Z2327,Z3566⟩,⟨⟨(R Z348 u67 67),(R Z6342 u77 77),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1599 96),(R u116 Z2672 116),Z3870⟩,⟨⟨Z551,(R (R Z6779 u18 18) u77 77),Z551,Z551⟩,Z1901,Z3009,Z4903⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R Z7094 u18 18),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,(R (R Z2109 u33 33) u57 57),Z3261,Z5267⟩⟩,⟨⟨⟨Z194,Z6030,Z194,Z194⟩,⟨(R u32 Z1424 32),(R Z7562 u18 18),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2360 48),Z3651⟩,⟨⟨Z392,(R (R Z6390 u18 18) u58 58),Z392,Z392⟩,(R u96 Z1647 96),(R u118 Z2769 118),Z4148⟩,⟨⟨Z622,(R Z6853 u58 58),Z622,Z622⟩,(R u118 Z1960 118),(R Z3049 u115 115),Z5057⟩,⟨⟨(R u116 Z1031 116),(R (R Z7317 u18 18) u58 58),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R Z2183 u98 98),Z3325,Z5537⟩⟩,⟨⟨⟨Z261,Z6098,Z261,Z261⟩,⟨(R u21 Z1484 21),Z7813,(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u48 Z2408 48),Z3758⟩,⟨⟨(R u74 Z488 74),Z6570,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u34 Z1725 34),(R (R Z2813 u51 51) u53 53),Z4584⟩,⟨⟨(R u74 Z715 74),Z6923,(R u74 Z715 74),(R u74 Z715 74)⟩,Z2014,(R Z3128 u57 57),Z5122⟩,⟨⟨(R u21 Z1164 21),Z7394,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2229,Z3393,Z5701⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19335 ok19335)
