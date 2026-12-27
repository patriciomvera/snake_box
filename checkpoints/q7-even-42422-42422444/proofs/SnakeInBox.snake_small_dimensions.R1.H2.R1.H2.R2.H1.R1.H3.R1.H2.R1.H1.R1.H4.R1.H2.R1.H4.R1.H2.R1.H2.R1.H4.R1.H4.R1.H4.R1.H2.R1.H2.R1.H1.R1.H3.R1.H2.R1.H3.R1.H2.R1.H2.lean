import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s28658 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3424585) (lf 1138823) (lf 1138823)) (node (lf 837764100167843978) (lf 8855139796094808195088) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 972891882211803272) (lf 7527109346167288709164) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7583899689) (lf 1157562556476244038) (lf 7583899689) (lf 7583899689))) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686381) (lf 6862963498122637312024) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 9371873829932193398836) (lf 7583965201) (lf 7583965201)) (node (lf 1135041811574325428) (lf 91268860657676) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3691192343) (lf 1144003926019784732) (lf 3691192343) (lf 3691192343)) (node (lf 9150418326558640242840) (lf 7600815248872875294748) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885015) (lf 725156514947497992) (lf 16711885015) (lf 16711885015)) (node (lf 16980599029) (lf 6125057704176870785044) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319069) (lf 927841589735833654) (lf 1319069) (lf 1319069)) (node (lf 1564861) (lf 7527046293573482151976) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 747687708901818404) (lf 17114587343) (lf 17114587343)) (node (lf 3391773) (lf 7231889380094826070054) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188989886728896521) (lf 3375445) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 95119232770189) (lf 7822203192758487072784) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 9371900847131911159852) (lf 44535388921869) (lf 44535388921869)) (node (lf 15369609389) (lf 7231763262812585050120) (lf 15369609389) (lf 15369609389))) (node (node (lf 96217938911371) (lf 734170311808974864) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915996881045) (lf 8043564126041450856472) (lf 103915996881045) (lf 103915996881045)) (node (lf 1786070) (lf 7896161326730020814902) (lf 1786070) (lf 1786070)) (node (lf 140204310192311) (lf 9076897039547911536652) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119307280490633) (lf 774711505823563816) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094124077) (lf 7600869292068403839004) (lf 4094124077) (lf 4094124077)) (node (lf 1810651) (lf 1157559253780561928) (lf 1810651) (lf 1810651)) (node (lf 17114783935) (lf 135249863294996) (lf 17114783935) (lf 17114783935))) (node (node (lf 1026915284316102818) (lf 1080976071694614604) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1613893) (lf 9371756729744811786280) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 1157518573862993958) (lf 1827025) (lf 1827025)) (node (lf 3162407) (lf 9224281855247157641254) (lf 3162407) (lf 3162407)))) (node (node (node (lf 900812294652559497) (lf 3539297) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11142112670088899641358) (lf 6420169582758764707864) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027432077) (lf 7600977388355065577518) (lf 14027432077) (lf 14027432077)) (node (lf 139654084739246) (lf 1107960283042856968) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 82209907429036952849072136) (lf 1116982327450206224) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 7527172385566955733016) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416725) (lf 8855365006862502707272) (lf 16443416725) (lf 16443416725)) (node (lf 1153058410315055288) (lf 7453223274187839537166) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 119859250970780) (lf 819749701120606252) (lf 119859250970780) (lf 119859250970780)) (node (lf 12684992669) (lf 6346436652957855711262) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 1157533965281181708) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 909820588183601174) (lf 3416479) (lf 3416479))) (node (node (lf 26940786663461) (lf 1080983768276009050) (lf 26940786663461) (lf 26940786663461)) (node (lf 1468220762757857351) (lf 9371846801737359360040) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 194621209395302) (lf 891806193365336106) (lf 194621209395302) (lf 194621209395302)) (node (lf 3457325) (lf 137452242026566) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1206988891270283277) (lf 3506545) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1450033) (lf 9150296712871999160344) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 7822257255745224917044) (lf 14027448463) (lf 14027448463)) (node (lf 64329148440629) (lf 7453250292487068925960) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 5704687637) (lf 1134996726496591896) (lf 5704687637) (lf 5704687637)) (node (lf 3825639465) (lf 9371909843336049639448) (lf 3825639465) (lf 3825639465)) (node (lf 16577716439) (lf 7896161339924160348238) (lf 16577716439) (lf 16577716439)) (node (lf 114248139087094465260372026) (lf 107761669537806) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 34636696838159) (lf 1144009973803499566) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325179) (lf 7896017198347805163550) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 1157560353694859278) (lf 6376087639) (lf 6376087639)) (node (lf 3326223) (lf 9076545771971115532324) (lf 3326223) (lf 3326223))) (node (node (lf 792726454291169416) (lf 7600743184681767469072) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 40136939708425) (lf 9298239969427482083368) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 16510099574) (lf 7986798631) (lf 7986798631)) (lf 3473729)))) (node (node (node (node (lf 9597689991) (lf 3244363) (lf 9597689991) (lf 9597689991)) (node (lf 33538124898341) (lf 6420178585559972954128) (lf 33538124898341) (lf 33538124898341)) (node (lf 1486237360290627659) (lf 7600959372857044434988) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621357445350228008) (lf 1126034055449444385) (lf 1621357445350228008) (lf 1621357445350228008))) (node (node (lf 1215997190170869775) (lf 3416479) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1482805) (lf 7822194189957278826520) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 9371900851529957670964) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511223) (lf 7305676342096147333132) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447000599) (lf 810737553727979550) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414197357364871227) (lf 7527046286976412385308) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564368537) (lf 1157506477221642248) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345000124) (lf 9002749779680795328532) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368227) (lf 1116992774085738550) (lf 1368227) (lf 1368227)) (node (lf 2105535) (lf 6715398561528040243240) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 882795691481792545) (lf 778329) (lf 778329)) (node (lf 3522845) (lf 9224137740059081523238) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110510650499207) (lf 3539285) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611234445) (lf 7896026197850478526480) (lf 11611234445) (lf 11611234445)) (node (lf 12249052440094493458500) (lf 9372080991117006307372) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131956697825452) (lf 9076437670186895654920) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 113811198697607) (lf 774708755769425936) (lf 113811198697607) (lf 113811198697607)) (node (lf 846777897163456660) (lf 7527082313574408159256) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 51132995510293) (lf 9150666024534118629430) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117028512710705334) (lf 7305577264003856629774) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7969822190145161560200) (lf 837761900606865448) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4094074909) (lf 7896026204447548293148) (lf 4094074909) (lf 4094074909)) (node (lf 14967070923) (lf 76974471168012) (lf 14967070923) (lf 14967070923)) (node (lf 1056893) (lf 9076897043945958047764) (lf 1056893) (lf 1056893))) (node (node (lf 30239724216359) (lf 1117005968225271886) (lf 30239724216359) (lf 30239724216359)) (node (lf 178126521434181) (lf 7896026211044618059816) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810641) (lf 882796797234806822) (lf 1810641) (lf 1810641)) (node (lf 3309863) (lf 134151828045866) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13624254603) (lf 3260771) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 7895909108658213191704) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695823) (lf 9298086850338686091310) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 7231862342004387381256) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059465) (lf 734173610880778264) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322663) (lf 9150485864056349065240) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 9371900862525073948744) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827377979499) (lf 6272640660667535507470) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 51131384569877) (lf 963864889196724268) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228341815) (lf 7895963155152276619294) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 1157506477624295438) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 13288128534) (lf 3547567) (lf 3547567))) (node (node (lf 2751782921) (lf 1144046257687216240) (lf 2751782921) (lf 2751782921)) (node (lf 118211393167559) (lf 8043699242826365239336) (lf 118211393167559) (lf 118211393167559)) (node (lf 15436906658) (lf 1157559256062263338) (lf 15436906658) (lf 15436906658)) (node (lf 3391797) (lf 135256305746036) (lf 3391797) (lf 3391797)))) (node (node (node (lf 86321394720907) (lf 3277173) (lf 86321394720907) (lf 86321394720907)) (node (lf 3288703017) (lf 6420223625954293252120) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 7822320306140008218676) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727329169461) (lf 111059801817096) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 774708756574732316) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639529) (lf 6346391615862070296604) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 9372081009808703979598) (lf 1777753) (lf 1777753)) (node (lf 140204578660539) (lf 135249460641806) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10551960982613844549646) (lf 918833290969448500) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819226783) (lf 7379535385880762466334) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 1157559254585868308) (lf 6376054863) (lf 6376054863)) (node (lf 3457297) (lf 9224137738959569895460) (lf 3457297) (lf 3457297))) (node (node (lf 1400875) (lf 9371630615761105649680) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 9372080988917983051816) (lf 4899512329) (lf 4899512329)) (node (lf 1892519) (lf 17249026170) (lf 1892519) (lf 1892519)) (lf 3178821)))) (node (node (node (node (lf 13355835527) (lf 3440973) (lf 13355835527) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 7526983229984559317008) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 120410416455883) (lf 7822338316140471222316) (lf 120410416455883) (lf 120410416455883)) (node (lf 7181262891) (lf 6272523563778688778248) (lf 7181262891) (lf 7181262891))) (node (node (lf 96216999387275) (lf 3539325) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325524299813) (lf 6641611576436974796824) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948553) (lf 9372080995515052818484) (lf 16174948553) (lf 16174948553)) (node (lf 113039213253971786519593046) (lf 108861046964236) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 47832447049751) (lf 918823944785068062) (lf 47832447049751) (lf 47832447049751)) (node (lf 16845873339) (lf 6641611578635998052380) (lf 16845873339) (lf 16845873339)) (node (lf 9150562459341049888920) (lf 747672307484598280) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 14093889002893577273406) (lf 7453232284685629177876) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 160531650773029) (lf 1135009371618508858) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105533) (lf 7822203205952626606120) (lf 2105533) (lf 2105533)) (node (lf 761889) (lf 891802890870751265) (lf 761889) (lf 761889)) (node (lf 3490079) (lf 134151559610406) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92919001391241) (lf 3391835) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611185293) (lf 7822320286348798918672) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 7822230230848925761582) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175128783) (lf 81372987424776) (lf 16175128783) (lf 16175128783))) (node (node (lf 7600842263877932630150) (lf 837759150552727568) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675319459988) (lf 9371756720948718764056) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14564368581) (lf 8855337977568157040698) (lf 14564368581) (lf 14564368581)) (node (lf 113643749955258445950812216) (lf 765690004797308942) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550643851) (lf 954855490918711336) (lf 12550643851) (lf 12550643851)) (node (lf 8389107741) (lf 7896107269240841109532) (lf 8389107741) (lf 8389107741)) (node (lf 2056411) (lf 765700456734605324) (lf 2056411) (lf 2056411)) (node (lf 2105597) (lf 1107975676205760534) (lf 2105597) (lf 2105597))) (node (node (lf 100617059377319) (lf 1117009266760155220) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276964864197) (lf 7379535391378320605224) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2105561) (lf 909818394999078950) (lf 2105561) (lf 2105561)) (node (lf 3162411) (lf 108864805060676) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1400971) (lf 3211625) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 6420178589958019465240) (lf 11745452199) (lf 11745452199)) (node (lf 43435743043599) (lf 9372026949020989390894) (lf 43435743043599) (lf 43435743043599)) (node (lf 16174948529) (lf 91268592222216) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252850316) (lf 810737553325326360) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135252279746726) (lf 7896125281440327368728) (lf 135252279746726) (lf 135252279746726)) (node (lf 65427317907527) (lf 9298239987019668127816) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727732068411) (lf 9002758783581515202574) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 85837127663781805736230924) (lf 819750800632234030) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228309023) (lf 8855211861385427648542) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 765700456868823054) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 16778215446) (lf 3326217) (lf 3326217))) (node (node (lf 101716168335525) (lf 5756068777307456864272) (lf 101716168335525) (lf 101716168335525)) (node (lf 963883583378350214) (lf 9150512894450206359592) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16443547845) (lf 13288874054) (lf 16443547845) (lf 16443547845)) (lf 3359031))) (node (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703081) (lf 7379454317788934766616) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 7600977391653600460852) (lf 1712209) (lf 1712209)) (node (lf 139104933028053) (lf 9002902895471056437256) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117110136348821) (lf 837759151358033948) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639129) (lf 7600770212876601507868) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 9372081013107238862932) (lf 5973385289) (lf 5973385289)) (node (lf 139654822838458) (lf 9076689875064563744782) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 14966841503) (lf 981883685752750132) (lf 14966841503) (lf 14966841503)) (node (lf 516129) (lf 7896125284738862252062) (lf 516129) (lf 516129)) (node (lf 8523603999) (lf 93469293232150) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 134151425392676) (lf 3277079) (lf 3277079))) (node (node (lf 1342130966160048171) (lf 6420169578360718196752) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 110514274869385) (lf 7600842279266732589100) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121098343) (lf 1157536168062566468) (lf 8121098343) (lf 8121098343)) (lf 3293509)))) (node (node (node (node (lf 22541666230281) (lf 3408207) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292645) (lf 9297870661063897497616) (lf 97318390292645) (lf 97318390292645)) (node (lf 119860459298954) (lf 8043708252224643252268) (lf 119860459298954) (lf 119860459298954)) (node (lf 16980517069) (lf 6051171642093026263048) (lf 16980517069) (lf 16980517069))) (node (node (lf 113809185431687) (lf 3441023) (lf 113809185431687) (lf 113809185431687)) (node (lf 93091568025198314593222676) (lf 7527055291976643887128) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14698602709) (lf 9150485880549023481910) (lf 14698602709) (lf 14698602709)) (node (lf 140204444672215) (lf 137448349712396) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107210772) (lf 981874339568369694) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845856939) (lf 7895990175650529263644) (lf 16845856939) (lf 16845856939)) (node (lf 1558312547588472923) (lf 1157532865501102088) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 140204578889919) (lf 107762072190996) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 125906229469349) (lf 1117002669690388552) (lf 125906229469349) (lf 125906229469349)) (node (lf 1450145) (lf 7527082322370501181480) (lf 1450145) (lf 1450145)) (node (lf 663585) (lf 1157559255659610148) (lf 663585) (lf 663585)) (node (lf 3227941) (lf 7453367402570055188518) (lf 3227941) (lf 3227941)))) (node (node (node (lf 756688309946753158) (lf 3440993) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26941189349415) (lf 9372080975723843518480) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793849485) (lf 7527172397661583638574) (lf 121509793849485) (lf 121509793849485)) (node (lf 16174932143) (lf 765686706262425608) (lf 16174932143) (lf 16174932143))) (node (node (lf 1187857) (lf 954852740864573456) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 9371765728147973521432) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443482325) (lf 9371900854828492554298) (lf 16443482325) (lf 16443482325)) (node (lf 136905641107641) (lf 6125057700878335901710) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698373279) (lf 1116985077504344104) (lf 14698373279) (lf 14698373279)) (node (lf 16980091067) (lf 9298122869240100470812) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 882782497342234636) (lf 6241869901) (lf 6241869901)) (node (lf 3219847) (lf 1107976775717404694) (lf 3219847) (lf 3219847))) (node (node (lf 8486285992611741450374) (lf 1080981569252753494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125358554316997) (lf 7600959370658021179432) (lf 125358554316997) (lf 125358554316997)) (node (lf 9445732885817342951584) (lf 11408850977) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326251) (lf 137452107808836) (lf 3326251) (lf 3326251)))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226791) (lf 7526983234382605828120) (lf 12819226791) (lf 12819226791)) (node (lf 114912858300615) (lf 9371765743541136310324) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255365235) (lf 9224119709167897591816) (lf 8255365235) (lf 8255365235))) (node (node (lf 18388008980) (lf 927831143637172248) (lf 18388008980) (lf 18388008980)) (node (lf 3825655861) (lf 9371873814539030609944) (lf 3825655861) (lf 3825655861)) (node (lf 14564384967) (lf 9372081006510169096264) (lf 14564384967) (lf 14564384967)) (node (lf 69827243696187) (lf 7305676343195658960910) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 12684861581) (lf 927837191689322542) (lf 12684861581) (lf 12684861581)) (node (lf 8523341855) (lf 6862999530218191224862) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 891790796242821134) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 1107996566926999574) (lf 3211535) (lf 3211535))) (node (node (lf 97318121808009) (lf 6641512492847125954576) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 9371900844932887904296) (lf 1646665) (lf 1646665)) (node (lf 974951) (lf 13557047370) (lf 974951) (lf 974951)) (lf 3350935))) (node (node (node (lf 918828891648401546) (lf 3375481) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702673) (lf 7895963151853741735960) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 9371864822732938641460) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982748884) (lf 81373255860236) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 116560313385109) (lf 954852741669879836) (lf 116560313385109) (lf 116560313385109)) (node (lf 16711622837) (lf 9371657643955939688476) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 9298276037806919712880) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227619420) (lf 9076897040647423164430) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 270365) (lf 1144013272338382900) (lf 270365) (lf 270365)) (node (lf 466977) (lf 9298122870339612098590) (lf 466977) (lf 466977)) (node (lf 14967070879) (lf 111061479538710) (lf 14967070879) (lf 14967070879)) (node (lf 3473689) (lf 9002893903664964468772) (lf 3473689) (lf 3473689))) (node (node (lf 96218878664843) (lf 7600761199080276983824) (lf 96218878664843) (lf 96218878664843)) (node (lf 972891882211819716) (lf 7527082324569524437036) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121016361) (lf 1157562556342026308) (lf 8121016361) (lf 8121016361)) (lf 3227975))))) (node (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 837765199679471754) (lf 9371648630159615164432) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1663051) (lf 7600896322462261133356) (lf 1663051) (lf 1663051)) (node (lf 8120770601) (lf 1157559258209747018) (lf 8120770601) (lf 8120770601))) (node (node (lf 43432789811215) (lf 3244411) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879653521) (lf 7379472332187444281368) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 7896161325630509187124) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 7231871351402665394188) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 756694358199435294) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 7895963154052764991516) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 1157502079175065608) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245757) (lf 6272631656766815633428) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319065) (lf 954863187500105782) (lf 1319065) (lf 1319065)) (node (lf 1564857) (lf 7600833269868454576168) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 765702107411333156) (lf 14966972575) (lf 14966972575)) (node (lf 3440925) (lf 7305676356389798494246) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188989886728962057) (lf 3391829) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11611234469) (lf 7379508356586416799760) (lf 11611234469) (lf 11611234469)) (node (lf 51132458688581) (lf 9298122878036193493036) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980222125) (lf 7305550239107557474312) (lf 16980222125) (lf 16980222125))) (node (node (lf 113811198697611) (lf 734172510832263184) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702859460773) (lf 9371729699350954491928) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 9371900852629469298742) (lf 1744981) (lf 1744981)) (node (lf 1144050661371723990) (lf 6124985643284297842702) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 972865490711117960) (lf 783718705078321192) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094124061) (lf 7822230220953321111580) (lf 4094124061) (lf 4094124061)) (node (lf 14967070923) (lf 1157503178955145228) (lf 14967070923) (lf 14967070923)) (node (lf 9445881521099733975230) (lf 137448886583316) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026919682362613922) (lf 1135019267223158860) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 46734412161093) (lf 7379517376979811090472) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 11141390374) (lf 2105567) (lf 2105567)) (node (lf 3211559) (lf 107763548586026) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597722763) (lf 3162467) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510375) (lf 7379400274593406222360) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758931085) (lf 7822338317239982850094) (lf 13758931085) (lf 13758931085)) (node (lf 131956832059566) (lf 6125057697579801018376) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 82209907429036952849055752) (lf 1134996725959720976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11437512784544570728470) (lf 7600959361861928157208) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 119311307415701) (lf 9150512912042392404040) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058410180837560) (lf 9002749776382260445198) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 119859250954378) (lf 900814494413422636) (lf 119859250954378) (lf 119859250954378)) (node (lf 16980091053) (lf 6715371534432717832222) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1157559254048997388) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 1098971775351734294) (lf 3449251) (lf 3449251))) (node (node (lf 22542605918217) (lf 1135026963804553306) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468229558850879559) (lf 7600977385056530694184) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 1892581) (lf 1157533967294447658) (lf 1892581) (lf 1892581)) (node (lf 3506477) (lf 134153975529546) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1207006483456327693) (lf 3391859) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3288719405) (lf 9297870665461944008728) (lf 3288719405) (lf 3288719405)) (node (lf 13893198023) (lf 7896044232040197341236) (lf 13893198023) (lf 13893198023)) (node (lf 68727597867093) (lf 9224137723566407106568) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004497941) (lf 1144003925751349272) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 9372026936926361485336) (lf 3825639449) (lf 3825639449)) (node (lf 16577650887) (lf 9371900865823608832078) (lf 16577650887) (lf 16577650887)) (node (lf 140204713140443) (lf 108861181181966) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 52228882882575) (lf 819754099167117364) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819292335) (lf 7527091324072197799966) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 747686058761961492) (lf 6376087631) (lf 6376087631)) (node (lf 3375377) (lf 93469494558756) (lf 3375377) (lf 3375377))) (node (node (lf 828755251310133384) (lf 7822104113566684741648) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899528713) (lf 9372026945722454507560) (lf 4899528713) (lf 4899528713)) (node (lf 6912794663) (lf 17248993398) (lf 6912794663) (lf 6912794663)) (lf 3506497)))) (node (node (node (node (lf 11208302727) (lf 3293515) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 6641539514444890226704) (lf 24741897609229) (lf 24741897609229)) (node (lf 1486246156383649867) (lf 7822320301741961707564) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1621361843396739112) (lf 1157562559563251828) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 1216014783430656015) (lf 3441021) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 31339638464533) (lf 7895981166252251250712) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 9298122882434240004148) (lf 14027432137) (lf 14027432137)) (node (lf 66528440148023) (lf 7453250294686092181516) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3691241495) (lf 819744752982736926) (lf 3691241495) (lf 3691241495)) (node (lf 11585104751533025091626) (lf 7822194192156302082076) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16711885001) (lf 738665108095639560) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 6272640663966070390804) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 1135007172595253302) (lf 1400995) (lf 1400995)) (node (lf 1548473) (lf 7379481348182792060968) (lf 1548473) (lf 1548473)) (node (lf 778273) (lf 882795697723179044) (lf 778273) (lf 778273)) (node (lf 3359007) (lf 107763280150566) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92919001325703) (lf 3359063) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879686309) (lf 9150404794865009737744) (lf 11879686309) (lf 11879686309)) (node (lf 12249052440094493458444) (lf 7379508373079091216430) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 138554572898476) (lf 9224011622776840503304) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113811198828687) (lf 783715955024183312) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098981675520925860) (lf 7600869289869380583448) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135043605) (lf 9372026953419035902006) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050110474928310) (lf 7453151216593801478158) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10671595659) (lf 900812295390167080) (lf 10671595659) (lf 10671595659)) (node (lf 8389107765) (lf 7379535384781250838556) (lf 8389107765) (lf 8389107765)) (node (lf 16846151899) (lf 738678858970333196) (lf 16846151899) (lf 16846151899)) (node (lf 1056889) (lf 9224470996535902896148) (lf 1056889) (lf 1056889))) (node (node (lf 1324114368627277863) (lf 1135020366734786638) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 178126521466949) (lf 8855256902879259574312) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105565) (lf 1157532867514368038) (lf 2105565) (lf 2105565)) (node (lf 3326247) (lf 135251339690026) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1171595) (lf 3309923) (lf 1171595) (lf 1171595)) (node (lf 11879702695) (lf 9150287705672744402968) (lf 11879702695) (lf 11879702695)) (node (lf 44535523139655) (lf 7896161322331974303790) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200477232) (lf 7305649318299359805448) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 97316510998665) (lf 756694357796782104) (lf 97316510998665) (lf 97316510998665)) (node (lf 104465954168998) (lf 9371846792941266337816) (lf 104465954168998) (lf 104465954168998)) (node (lf 9003002018649834291348) (lf 9298122893429356281928) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69827377979483) (lf 91268994875406) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10478164982626875768844) (lf 1116987276527599660) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4228341791) (lf 7379472335485979164702) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 141296773808142) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 13556596758) (lf 3178761) (lf 3178761))) (node (node (lf 2751766537) (lf 1135043456478969976) (lf 2751766537) (lf 2751766537)) (node (lf 113812943986823) (lf 9371864816135868874792) (lf 113812943986823) (lf 113812943986823)) (node (lf 2007269) (lf 1157560355573907498) (lf 2007269) (lf 2007269)) (node (lf 3424565) (lf 137455329034356) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112711552835723) (lf 3342709) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288702993) (lf 6641584554839210524696) (lf 3288702993) (lf 3288702993)) (node (lf 13893165199) (lf 8043681235024925491252) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172250681428) (lf 134149546344456) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 99516339658901) (lf 783715955829489692) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639513) (lf 6420178592157042720796) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 9298122900026426048596) (lf 5973401685) (lf 5973401685)) (node (lf 139654890217690) (lf 137448483930126) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 86441664369572614550765582) (lf 927840490224205876) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 7527109338470707314718) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 1157560354097512468) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 107763145932836) (lf 3490065) (lf 3490065))) (node (node (lf 32438747504683) (lf 5829873768000938803216) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135164195684672269221896) (lf 6641611587432091074604) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781959) (lf 891820483057057825) (lf 16577781959) (lf 16577781959)) (lf 3195205)))) (node (node (node (node (lf 13356032135) (lf 3457357) (lf 13356032135) (lf 13356032135)) (node (lf 11068316686594672508964) (lf 7600770206279531741200) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 119860593524939) (lf 8043699245025388494892) (lf 119860593524939) (lf 119860593524939)) (node (lf 16980517093) (lf 76974940848136) (lf 16980517093) (lf 16980517093))) (node (node (lf 113809185431691) (lf 3359103) (lf 113809185431691) (lf 113809185431691)) (node (lf 64324987297813) (lf 6715398552731947221016) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 7600959378354602573878) (lf 14027399313) (lf 14027399313)) (node (lf 113039213253971786519593014) (lf 111060070252556) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10256777044239291973655) (lf 927831144039825438) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12819325099) (lf 7379481341585722294300) (lf 12819325099) (lf 12819325099)) (node (lf 1794139) (lf 1157516372826439688) (lf 1794139) (lf 1794139)) (node (lf 14093889002893308837950) (lf 9224119715764967358484) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 160532187643941) (lf 1144016570873266234) (lf 160532187643941) (lf 160532187643941)) (node (lf 1515697) (lf 7895990182247599030312) (lf 1515697) (lf 1515697)) (node (lf 729169) (lf 891802896977936420) (lf 729169) (lf 729169)) (node (lf 3522847) (lf 135251071254566) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992653) (lf 9371846788543219826704) (lf 12684992653) (lf 12684992653)) (node (lf 121509793849541) (lf 9371756733043346669614) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175128751) (lf 7231790284410349322248) (lf 16175128751) (lf 16175128751))) (node (node (lf 7600842271574581174410) (lf 900809545336029200) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 9002857885867424645268) (lf 7379517368183718068248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449557) (lf 9150485882748046737466) (lf 16443449557) (lf 16443449557)) (node (lf 136905775554777) (lf 9529638926) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698127499) (lf 963862690173468712) (lf 14698127499) (lf 14698127499)) (node (lf 12685107381) (lf 7822338307344378200092) (lf 12685107381) (lf 12685107381)) (node (lf 16846119115) (lf 9395511308) (lf 16846119115) (lf 16846119115)) (node (lf 2105593) (lf 765703198936973334) (lf 2105593) (lf 2105593))) (node (node (lf 96218610196615) (lf 1135023665269669972) (lf 96218610196615) (lf 96218610196615)) (node (lf 116561924391109) (lf 8855274917277769089064) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777825) (lf 1157559255793827878) (lf 1777825) (lf 1777825)) (node (lf 3195179) (lf 111063828348996) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1663115) (lf 3260777) (lf 1663115) (lf 1663115)) (node (lf 105015105904783) (lf 6641539518842936737816) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232104501263) (lf 9372080992216517935150) (lf 52232104501263) (lf 52232104501263)) (node (lf 16174948529) (lf 7231871349203642138632) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252850312) (lf 819744752580083736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107989974287311014) (lf 9371864807339775852568) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426780905495) (lf 9372026963314640552008) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732002875) (lf 9076545759876487626766) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 10537312397) (lf 837765199141748782) (lf 10537312397) (lf 10537312397)) (node (lf 8523341879) (lf 7379481342685233922078) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 10805690382) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 891820483057057814) (lf 3178765) (lf 3178765))) (node (node (lf 92919941079177) (lf 5829855753602429288464) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035941177416278150) (lf 9371873823335123632168) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16443547813) (lf 17248600134) (lf 16443547813) (lf 16443547813)) (lf 3359035))) (node (node (node (lf 112711552966797) (lf 3277175) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703057) (lf 7527028270378879615000) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 7822338320538517733428) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028021) (lf 9224281838754483224584) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 98966516727957) (lf 900809546141335580) (lf 98966516727957) (lf 98966516727957)) (node (lf 16711622839) (lf 7895918118056491204636) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 9372026971011221946454) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 9224263827654508593166) (lf 2072701) (lf 2072701))) (node (node (lf 999903581619609742) (lf 1080962877555081268) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1056831) (lf 8855364983772758523934) (lf 1056831) (lf 1056831)) (node (lf 14967070935) (lf 1318934) (lf 14967070935) (lf 14967070935)) (node (lf 3375385) (lf 135250937036836) (lf 3375385) (lf 3375385))) (node (node (lf 1342130966965354539) (lf 6862891436130552741904) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114912455614601) (lf 7822203208151649861676) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584145481) (lf 1157559257807093828) (lf 7584145481) (lf 7584145481)) (lf 3342661)))) (node (node (node (node (lf 40133852274697) (lf 3457359) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 7379472327789397770256) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860593516682) (lf 9371873825534146887724) (lf 119860593516682) (lf 119860593516682)) (node (lf 16980517037) (lf 6124958618387998687240) (lf 16980517037) (lf 16980517037))) (node (node (lf 96217938927759) (lf 3473791) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973625493) (lf 7600842268271616311320) (lf 101716973625493) (lf 101716973625493)) (node (lf 14631485652) (lf 9371846809433940754486) (lf 14631485652) (lf 14631485652)) (node (lf 140204444672183) (lf 9076680866765797359628) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107210760) (lf 1116982328389730334) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004373065261226) (lf 8855220867485170778140) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 12765696389844770185290) (lf 891801246032773128) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 17114816735) (lf 108861583835156) (lf 17114816735) (lf 17114816735))) (node (node (lf 125906229502117) (lf 1135017068199903304) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105521) (lf 7600869298665473605672) (lf 2105521) (lf 2105521)) (node (lf 106390194915959185433296928) (lf 1157560355171254308) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260709) (lf 9224254833649393369126) (lf 3260709) (lf 3260709)))) (node (node (node (lf 900803498022609030) (lf 3473761) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 25841409253391) (lf 5829873772398985314328) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980237) (lf 7600959373956556062766) (lf 13758980237) (lf 13758980237)) (node (lf 15503843503) (lf 9126985736) (lf 15503843503) (lf 15503843503))) (node (node (lf 9346855575561) (lf 963859940119330832) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 7379535382582227583000) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832803989) (lf 9150666026733141884986) (lf 14832803989) (lf 14832803989)) (node (lf 1153058410315284696) (lf 6272631653468280750094) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14698373259) (lf 1134999476013858856) (lf 14698373259) (lf 14698373259)) (node (lf 12685058221) (lf 9371909845535072895004) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 882794047046451212) (lf 8389369947) (lf 8389369947)) (node (lf 3252619) (lf 1125991174495322134) (lf 3252619) (lf 3252619))) (node (node (lf 8486322021408760414342) (lf 1117010366271782998) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 7822320299542938452008) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 11409825834) (lf 876647) (lf 876647)) (node (lf 3375405) (lf 111063962566726) (lf 3375405) (lf 3375405)))) (node (node (node (lf 42333143965709) (lf 3408241) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745419407) (lf 7600770210677578252312) (lf 11745419407) (lf 11745419407)) (node (lf 14027448523) (lf 7379535397975390371892) (lf 14027448523) (lf 14027448523)) (node (lf 1666398940256174195) (lf 93467615510536) (lf 1666398940256174195) (lf 1666398940256174195))) (node (node (lf 1220629) (lf 954852741401444376) (lf 1220629) (lf 1220629)) (node (lf 3825655849) (lf 7896161310237346398232) (lf 3825655849) (lf 3825655849)) (node (lf 16577667287) (lf 9372026965513663807564) (lf 16577667287) (lf 16577667287)) (node (lf 69827243630651) (lf 7453250295785603809294) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 121506572181645) (lf 981880387217866798) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325111) (lf 7527082316872943042590) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 891801246435426318) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 91270471270436) (lf 3244303) (lf 3244303))) (node (node (lf 101716168319113) (lf 6862873421732043227152) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453701) (lf 9298122875837170237480) (lf 44535120453701) (lf 44535120453701)) (node (lf 843847) (lf 17248632906) (lf 843847) (lf 843847)) (lf 3375425))) (node (node (node (lf 918828892453707914) (lf 3408249) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16174686383) (lf 9371702677753190219800) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 7822347327737772490804) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982748852) (lf 9395421196) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 116560313417877) (lf 963859940924637212) (lf 116560313417877) (lf 116560313417877)) (node (lf 12416524441) (lf 6420223628153316507676) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 9372063014101892137072) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658288700) (lf 9932292116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270361) (lf 837769597188259894) (lf 270361) (lf 270361)) (node (lf 1056825) (lf 9372026940224896368670) (lf 1056825) (lf 1056825)) (node (lf 14967038159) (lf 141303619682326) (lf 14967038159) (lf 14967038159)) (node (lf 3490073) (lf 9224254832549881741348) (lf 3490073) (lf 3490073))) (node (node (lf 102816082649227) (lf 7822122127965194256400) (lf 102816082649227) (lf 102816082649227)) (node (lf 936859236700815496) (lf 7600869300864496861228) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 6912811049) (lf 909835981346619425) (lf 6912811049) (lf 6912811049)) (lf 3260743))))) (node (node (node (node (node (lf 1335435) (lf 3162443) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 6198817656675055681552) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 7822257251347178405932) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068073544) (lf 1157560357721391178) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 43433863553039) (lf 3375485) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686377) (lf 7527046284777389129752) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 8043735278220454035508) (lf 14027448521) (lf 14027448521)) (node (lf 66528440377399) (lf 9224119711366920847372) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 30238650343447) (lf 774708756708950046) (lf 30238650343447) (lf 30238650343447)) (node (lf 67624193450027) (lf 6641602571436743295004) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564368585) (lf 1157503178686709768) (lf 14564368585) (lf 14564368585)) (node (lf 16980549853) (lf 90169885884436) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319057) (lf 963870386754863158) (lf 1319057) (lf 1319057)) (node (lf 1564849) (lf 7822194198753371848744) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 11006148641) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 7453250308979743342630) (lf 3473693) (lf 3473693)))) (node (node (node (lf 84122371432583) (lf 3424597) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915460059277) (lf 7822230214356251344912) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 9371909854331165917228) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554573095116) (lf 7453124191697502322696) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 96217938911367) (lf 734173610343907344) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460757) (lf 6862999526919656341528) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 8855401025763917086774) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144050661371723958) (lf 6272559595874242691086) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 972878685320454292) (lf 810740302842593320) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8389107771) (lf 9371756723147742019612) (lf 8389107771) (lf 8389107771)) (node (lf 16846151899) (lf 666609719321985036) (lf 16846151899) (lf 16846151899)) (node (lf 2105473) (lf 7305793440084505690132) (lf 2105473) (lf 2105473))) (node (node (lf 1026919682631049378) (lf 1144026466477916236) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1459212463857270853) (lf 7527091329569755938856) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 17248337958) (lf 1826977) (lf 1826977)) (node (lf 3227943) (lf 108863060230186) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1155211) (lf 3195235) (lf 1155211) (lf 1155211)) (node (lf 97318524510351) (lf 7526974227183351070744) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832738445) (lf 7822347324439237607470) (lf 14832738445) (lf 14832738445)) (node (lf 139654084542638) (lf 6272631650169745866760) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 79724190736521) (lf 1144003925214478352) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 7822320290746845429784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 9371873840927309676616) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056315) (lf 9076536752677232869390) (lf 2056315) (lf 2056315))) (node (node (lf 119859250970762) (lf 918828892922937388) (lf 119859250970762) (lf 119859250970762)) (node (lf 16980091037) (lf 7379454321087469649950) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1157560353560641548) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 1125993373518610454) (lf 3482023) (lf 3482023))) (node (node (lf 2751782949) (lf 1144034163059310682) (lf 2751782949) (lf 2751782949)) (node (lf 1468229559387750471) (lf 7822338313941447966760) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1876131) (lf 909820594022334506) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 135253487173706) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1207006484530069517) (lf 3473779) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3288719401) (lf 9371657641756916432920) (lf 3288719401) (lf 3288719401)) (node (lf 13893197967) (lf 7527172400960118521908) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867061) (lf 107761266884616) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46731190542357) (lf 734173611149213724) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 9372080980121890029592) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 9150666037728258162766) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204713140411) (lf 111060204470286) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10551816850933027094542) (lf 837768497676632116) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12819292319) (lf 7896026205547059920926) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 10805739540) (lf 8523604059) (lf 8523604059)) (node (lf 3408145) (lf 7305676355290286866468) (lf 3408145) (lf 3408145))) (node (node (lf 828759099802173576) (lf 7895891089861657165840) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5973286981) (lf 9298275998224501112872) (lf 5973286981) (lf 5973286981)) (node (lf 2023655) (lf 16778215457) (lf 2023655) (lf 2023655)) (lf 3522881)))) (node (node (node (node (lf 13355786375) (lf 3342667) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898317) (lf 6862900443329807499280) (lf 33538124898317) (lf 33538124898317)) (node (lf 1486246157188956235) (lf 9371846803936382615596) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8255266891) (lf 1157562559697469558) (lf 8255266891) (lf 8255266891))) (node (node (lf 1216014783430770703) (lf 3473789) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 64325255864357) (lf 8043555118842196099096) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948557) (lf 9371909858729212428340) (lf 16174948557) (lf 16174948557)) (node (lf 65428660084791) (lf 9224137725765430362124) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5838725143) (lf 837759151492251678) (lf 5838725143) (lf 5838725143)) (node (lf 12685107371) (lf 7895981168451274506268) (lf 12685107371) (lf 12685107371)) (node (lf 14564270233) (lf 738678858701897736) (lf 14564270233) (lf 14564270233)) (node (lf 69827243728991) (lf 91269397528596) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1351717) (lf 1144014371850010678) (lf 1351717) (lf 1351717)) (node (lf 1548465) (lf 7527055300772736909352) (lf 1548465) (lf 1548465)) (node (lf 761937) (lf 882795695575695396) (lf 761937) (lf 761937)) (node (lf 3440927) (lf 108862791794726) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110511187370119) (lf 3424599) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686285) (lf 7527172381168909221904) (lf 11879686285) (lf 11879686285)) (node (lf 12249052440094493409292) (lf 7527082325669036064814) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 138553767592108) (lf 6051198663690790535176) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 6420178585566483398790) (lf 810737552788455440) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1098981675520925844) (lf 7822230218754297856024) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 12544308438262711230484) (lf 9372062982216054931510) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2039929) (lf 9076464695083194810382) (lf 2039929) (lf 2039929))) (node (node (lf 12550660253) (lf 918826693899681832) (lf 12550660253) (lf 12550660253)) (node (lf 4094009373) (lf 7822257242551085383708) (lf 4094009373) (lf 4094009373)) (node (lf 16846119115) (lf 1157515273583230988) (lf 16846119115) (lf 16846119115)) (node (lf 1056881) (lf 765702099425329174) (lf 1056881) (lf 1056881))) (node (node (lf 1324114369164148775) (lf 1144027565989544014) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 117111747322053) (lf 9150404808059149271080) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 891803990382395425) (lf 1810593) (lf 1810593)) (node (lf 3424553) (lf 137450362978346) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11476787339) (lf 3342691) (lf 11476787339) (lf 11476787339)) (node (lf 11879702671) (lf 6198817661073102192664) (lf 11879702671) (lf 11879702671)) (node (lf 44535523139599) (lf 8043735274921919152174) (lf 44535523139599) (lf 44535523139599)) (node (lf 1974481) (lf 9076536749378697986056) (lf 1974481) (lf 1974481))) (node (node (lf 114908697043081) (lf 774708756306296856) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107989974287311014) (lf 7600977376260437671960) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1761367) (lf 9150566955237920948296) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 7305658328797149446158) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10478164998020239958036) (lf 1144008874291871788) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8523341883) (lf 7527046288075924013086) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 738668406630522894) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 16375513110) (lf 3211529) (lf 3211529))) (node (node (lf 89462576903014139050622984) (lf 1144050655733727352) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 118210990497927) (lf 7896134297435675148328) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876165) (lf 1157562554597195818) (lf 1876165) (lf 1876165)) (node (lf 3473717) (lf 137455463252086) (lf 3473717) (lf 3473717)))) (node (node (node (lf 95118293082253) (lf 3162487) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703085) (lf 6715371531134182948888) (lf 7583703085) (lf 7583703085)) (node (lf 14966972559) (lf 9150485879449511854132) (lf 14966972559) (lf 14966972559)) (node (lf 13724936103172250681396) (lf 135249057988616) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 117108525703317) (lf 810737553593761820) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639157) (lf 7379409283991684235292) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 9371909876321398472788) (lf 5973401673) (lf 5973401673)) (node (lf 139654890217658) (lf 7453376396575170412558) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 12819095695) (lf 954862087988478004) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 7822257243650597011486) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 90162369667094) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 108862657576996) (lf 3522833) (lf 3522833))) (node (node (lf 58827026571307) (lf 6198808649475800924176) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912455614661) (lf 7379481350381815316524) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 891820487016497220) (lf 16577781927) (lf 16577781927)) (lf 3227973)))) (node (node (node (node (lf 891803995215036551) (lf 3490125) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11068316686594672508940) (lf 7822131135164449013776) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 981897982156300426) (lf 9371864818334892130348) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175112397) (lf 5460875831733246869512) (lf 16175112397) (lf 16175112397))) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 11363464596172608667668) (lf 6862972505321892069400) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948497) (lf 7896107283534492270646) (lf 16174948497) (lf 16174948497)) (node (lf 113038991888536552793096246) (lf 134149814779916) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1253401) (lf 954852741804097566) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 7600842270470639566876) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626206978123) (lf 765700456466169864) (lf 67626206978123) (lf 67626206978123)) (node (lf 17114816759) (lf 93468420816916) (lf 17114816759) (lf 17114816759))) (node (node (lf 160532187676709) (lf 963880282359513160) (lf 160532187676709) (lf 160532187676709)) (node (lf 1515681) (lf 9371729708147047514152) (lf 1515681) (lf 1515681)) (node (lf 1056857) (lf 1157533966891794468) (lf 1056857) (lf 1056857)) (node (lf 3178789) (lf 137450094542886) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 110512261177481) (lf 110512261177481)) (node (lf 6936768500368374268044) (lf 9298122862643030704144) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980293) (lf 7822239238048180518958) (lf 13758980293) (lf 13758980293)) (node (lf 17114734799) (lf 738665108095549448) (lf 17114734799) (lf 17114734799))) (node (node (lf 7600842271574581174406) (lf 918823943845543952) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1499191) (lf 7527091320773662916632) (lf 1499191) (lf 1499191)) (node (lf 14564368533) (lf 9298059835337991585850) (lf 14564368533) (lf 14564368533)) (node (lf 136905775554745) (lf 891790796242731022) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373277) (lf 981877088682983464) (lf 14698373277) (lf 14698373277)) (node (lf 12685107373) (lf 7896134290838605381660) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 10805673996) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 11140382742) (lf 2105585) (lf 2105585))) (node (node (lf 127004935774343) (lf 1144030864524427348) (lf 127004935774343) (lf 127004935774343)) (node (lf 125358017413317) (lf 9150422822457658785832) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105553) (lf 1157560355305472038) (lf 2105553) (lf 2105553)) (node (lf 3244331) (lf 134153572876356) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13624500363) (lf 3309929) (lf 13624500363) (lf 13624500363)) (node (lf 12819226795) (lf 6862900447727854010392) (lf 12819226795) (lf 12819226795)) (node (lf 12322848423588720623630) (lf 7527091336166825705524) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 7986913395) (lf 7305658325498614562824) (lf 7986913395) (lf 7986913395))) (node (node (lf 7674638256168252833928) (lf 837759151089598488) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135252682399910) (lf 7822347312344609701912) (lf 135252682399910) (lf 135252682399910)) (node (lf 12618104422856315822102) (lf 9298276015816687157320) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 68727731871803) (lf 9224119712466432475150) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12684861589) (lf 900815593925050414) (lf 12684861589) (lf 12684861589)) (node (lf 4228243487) (lf 7527055295275178770462) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 17248141326) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 1107993268392067094) (lf 3293453) (lf 3293453))) (node (node (lf 97318121824393) (lf 6346364587667236257808) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035945575462789254) (lf 7896161319033439420456) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15369543845) (lf 13556596769) (lf 15369543845) (lf 15369543845)) (lf 3391803))) (node (node (node (lf 774704907479523466) (lf 3309943) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702701) (lf 7600815246673852039192) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 7896125296833490157620) (lf 5436465225) (lf 5436465225)) (node (lf 136905641074869) (lf 6272532573176966791180) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 116558702772373) (lf 918823944650850332) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416622761) (lf 8855148809891132719132) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 9372081014206750490710) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084829) (lf 9002920913168100835342) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1318945) (lf 1116991674574110772) (lf 1318945) (lf 1318945)) (node (lf 499745) (lf 9298086841542593069086) (lf 499745) (lf 499745)) (node (lf 14967070927) (lf 2105366) (lf 14967070927) (lf 14967070927)) (node (lf 3408153) (lf 137449960325156) (lf 3408153) (lf 3408153))) (node (node (lf 1342130966965370923) (lf 7379400270195359711248) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 119310502125705) (lf 9371729710346070769708) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584145449) (lf 1107993268392067105) (lf 7584145449) (lf 7584145449)) (lf 3162439)))) (node (node (node (node (lf 40134926016521) (lf 3490127) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686315) (lf 7379481334988652527632) (lf 11879686315) (lf 11879686315)) (node (lf 1679437) (lf 7896161321232462676012) (lf 1679437) (lf 1679437)) (node (lf 16174915757) (lf 6272532570977943535624) (lf 16174915757) (lf 16174915757))) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025317) (lf 7822203197156533583896) (lf 134702591025317) (lf 134702591025317)) (node (lf 1753300) (lf 8855364996966898057270) (lf 1753300) (lf 1753300)) (node (lf 136905775440087) (lf 9224254819355742208012) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 84628054252200188107194376) (lf 1134996726899245086) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548349) (lf 7379508363183486566428) (lf 1548349) (lf 1548349)) (node (lf 14832853195) (lf 1157533965012746248) (lf 14832853195) (lf 14832853195)) (node (lf 17114816703) (lf 111060607123476) (lf 17114816703) (lf 17114816703))) (node (node (lf 810742502202319010) (lf 1144024267454660680) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 2105505) (lf 7822230227550390878248) (lf 2105505) (lf 2105505)) (node (lf 1827037) (lf 1157562554194542628) (lf 1827037) (lf 1827037)) (node (lf 3309861) (lf 7453376409769309945894) (lf 3309861) (lf 3309861)))) (node (node (node (lf 900812294115631238) (lf 3490145) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 34637770743823) (lf 6198808653873847435288) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027432133) (lf 7822320302841473335342) (lf 14027432133) (lf 14027432133)) (node (lf 17114456239) (lf 882780298318888968) (lf 17114456239) (lf 17114456239))) (node (node (lf 82209907356971112272592904) (lf 981874338628845584) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 65425170161703) (lf 7600896311467144855576) (lf 65425170161703) (lf 65425170161703)) (node (lf 16443416773) (lf 7822338331533634011208) (lf 16443416773) (lf 16443416773)) (node (lf 1153058410315284664) (lf 90169483231246) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102265185861770) (lf 1144006675268616232) (lf 102265185861770) (lf 102265185861770)) (node (lf 12685058205) (lf 9372026939125384740892) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 1157532865769537548) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 11408850966) (lf 3318163) (lf 3318163))) (node (node (lf 8486322024707295297670) (lf 1135024764781297750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 7896107275837910876200) (lf 47834058006599) (lf 47834058006599)) (node (lf 942183) (lf 1157532867782803498) (lf 942183) (lf 942183)) (node (lf 3391789) (lf 134153707094086) (lf 3391789) (lf 3391789)))) (node (node (node (lf 42334217707533) (lf 3457393) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226767) (lf 8043492068447412797464) (lf 12819226767) (lf 12819226767)) (node (lf 14027448519) (lf 7527109350565335220276) (lf 14027448519) (lf 14027448519)) (node (lf 2007157) (lf 7231889363602151653384) (lf 2007157) (lf 2007157))) (node (node (lf 1946361877) (lf 963859940656201752) (lf 1946361877) (lf 1946361877)) (node (lf 3825655833) (lf 9371900836136794882072) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415303) (lf 9372062994310682837068) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827243499579) (lf 9002776797980024717326) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117414157133615890572) (lf 1080959579020197934) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325103) (lf 7600869293167915466782) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 909815644944941070) (lf 16980353181) (lf 16980353181)) (node (lf 3260687) (lf 7231871364596804927524) (lf 3260687) (lf 3260687))) (node (node (lf 6789194545579406164104) (lf 7379382255796850196496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964805) (lf 9371909852132142661672) (lf 48933166964805) (lf 48933166964805)) (node (lf 843815) (lf 16375881844) (lf 843815) (lf 843815)) (lf 3408193))) (node (node (node (lf 918828892453732493) (lf 3449251) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879686313) (lf 6420241640352802766872) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 7896134304032744914996) (lf 5436448785) (lf 5436448785)) (node (lf 1135043461982617780) (lf 90169349013516) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 954862087519273109) (lf 981874339434151964) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622825) (lf 6641584557038233780252) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 9372081028500401651824) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025499227422780) (lf 1098959680723664916) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270353) (lf 900819991971561526) (lf 270353) (lf 270353)) (node (lf 1056817) (lf 9372080983420424912926) (lf 1056817) (lf 1056817)) (node (lf 17114587351) (lf 141303753916438) (lf 17114587351) (lf 17114587351)) (node (lf 3522841) (lf 9224281854147646013476) (lf 3522841) (lf 3522841))) (node (node (lf 837765199746654370) (lf 7895909104260166680592) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 972888033719779464) (lf 7822230229749414133804) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121098313) (lf 909835987185123398) (lf 8121098313) (lf 8121098313)) (lf 3293511))))) (node (node (node (node (node (lf 10872766598) (lf 3195211) (lf 10872766598) (lf 10872766598)) (node (lf 26941055131685) (lf 6346391609265000529936) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829174317131) (lf 7527172396562072010796) (lf 58829174317131) (lf 58829174317131)) (node (lf 1621361844068073512) (lf 1157560360539963508) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 43433863667727) (lf 3391869) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686353) (lf 7600833261072361553944) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 8855392017465150701620) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511255) (lf 93467883945996) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830836387863) (lf 783715955963707422) (lf 47830836387863) (lf 47830836387863)) (node (lf 1414164371881812010) (lf 7379472334386467536924) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 16711885013) (lf 725160912994074632) (lf 16711885013) (lf 16711885013)) (node (lf 16980549821) (lf 7231862348601457147924) (lf 16980549821) (lf 16980549821))) (node (node (lf 1351843) (lf 1080963977066709046) (lf 1351843) (lf 1351843)) (node (lf 1564833) (lf 7895981175048344272936) (lf 1564833) (lf 1564833)) (node (lf 9371950412022486253726) (lf 11006910500) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3490077) (lf 9076563787469136674854) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92918464454791) (lf 3490133) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992683) (lf 7379517363785671557136) (lf 12684992683) (lf 12684992683)) (node (lf 44535388872717) (lf 9372026947921477763116) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554573095084) (lf 9002650693891923230728) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 113810124955783) (lf 756694357259911184) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322458773) (lf 7379508360984463310872) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327672045637) (lf 9150548930943806783542) (lf 64327672045637) (lf 64327672045637)) (node (lf 1144050661371592886) (lf 81373390077966) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 972878685320454280) (lf 819747502097350696) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094074925) (lf 7822239228152575868956) (lf 4094074925) (lf 4094074925)) (node (lf 1827035) (lf 1157506477490077708) (lf 1827035) (lf 1827035)) (node (lf 1056895) (lf 9002893894868871446548) (lf 1056895) (lf 1056895))) (node (node (lf 1368103) (lf 1080977171206242382) (lf 1368103) (lf 1368103)) (node (lf 178125984563269) (lf 7822239234749645635624) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810649) (lf 882796790993436705) (lf 1810649) (lf 1810649)) (node (lf 3260711) (lf 111062083518506) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11476770955) (lf 3228003) (lf 11476770955) (lf 11476770955)) (node (lf 11879702699) (lf 7600761203478323494936) (lf 11879702699) (lf 11879702699)) (node (lf 8117504253868195217548) (lf 8855364992568851546158) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139653413453998) (lf 90169080578056) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 114908697059469) (lf 734172511369134104) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669479) (lf 7896107267041817853976) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 7896161336625625464904) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827377979507) (lf 9224110705267177717774) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 1286173) (lf 954857689941966892) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 7527028273677414498334) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 725160913396727822) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 13153894422) (lf 3514795) (lf 3514795))) (node (node (lf 3288670247) (lf 1117024659922944112) (lf 3288670247) (lf 3288670247)) (node (lf 1468229559387799623) (lf 7896125290236420390952) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1892515) (lf 1157536166317735978) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 137452510462026) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1207006484530167821) (lf 3178869) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7583703087) (lf 6346436649659320827928) (lf 7583703087) (lf 7583703087)) (node (lf 14966972615) (lf 7600959377255090946100) (lf 14966972615) (lf 14966972615)) (node (lf 66528305913909) (lf 108860778528776) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801155093) (lf 756694358065217564) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825541145) (lf 6198817663272125448220) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101254) (lf 9372026966613175435342) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139105067032763) (lf 134149948997646) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10551960982613844549654) (lf 900818892459933748) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 17114325175) (lf 9150404802561591132190) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 17248190484) (lf 6376087583) (lf 6376087583)) (node (lf 3440913) (lf 7453250307880231714852) (lf 3440913) (lf 3440913))) (node (node (lf 828759099802157192) (lf 8043465042451602014224) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 48933166948361) (lf 9372062974519473537064) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892551) (lf 16778535034) (lf 1892551) (lf 1892551)) (lf 3547567)))) (node (node (node (node (lf 11208351879) (lf 3391821) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 7379409277394614468624) (lf 26941055082509) (lf 26941055082509)) (node (lf 1486246157188972619) (lf 7600977387255553949740) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8255266859) (lf 6124949611188743929864) (lf 8255266859) (lf 8255266859))) (node (node (lf 87420906365067) (lf 3506557) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538661720085) (lf 9371720692151699734552) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432081) (lf 9372026952319524274228) (lf 14027432081) (lf 14027432081)) (node (lf 69826975031351) (lf 107761535320076) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838921751) (lf 900809546275553310) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 8855211860285916020764) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711884953) (lf 1157515273314795528) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893577470014) (lf 7231871355800711905300) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 29140078370853) (lf 963872585778118714) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548449) (lf 7600842277067709333544) (lf 1548449) (lf 1548449)) (node (lf 1056861) (lf 1157532867380150308) (lf 1056861) (lf 1056861)) (node (lf 3473695) (lf 111061815083046) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110512261111943) (lf 3359067) (lf 110512261111943) (lf 110512261111943)) (node (lf 12684992677) (lf 7600959357463881646096) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082885) (lf 7600869301964008489006) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114734823) (lf 6124985639985762959368) (lf 17114734823) (lf 17114734823))) (node (node (lf 7600770206283894702214) (lf 819744752043212816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098979476296204436) (lf 7896017195049270280216) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762974726248130400518164) (lf 9372080996614564446262) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147509) (lf 738668406630432782) (lf 8121147509) (lf 8121147509))) (node (node (lf 14698143901) (lf 927833893154439208) (lf 14698143901) (lf 14698143901)) (node (lf 8389107757) (lf 8855274910680699322396) (lf 8389107757) (lf 8389107757)) (node (lf 1794251) (lf 747686058225090572) (lf 1794251) (lf 1794251)) (node (lf 2105599) (lf 11006148630) (lf 2105599) (lf 2105599))) (node (node (lf 1324114369164197927) (lf 963886879429279828) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 125907840344261) (lf 9371765736944066543656) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777873) (lf 891803996489564198) (lf 1777873) (lf 1777873)) (node (lf 3457321) (lf 9224263843047671382058) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13624270987) (lf 3178857) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 6346391613663047041048) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 9371900848231422787630) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974449) (lf 6272640657369000624136) (lf 1974449) (lf 1974449))) (node (node (lf 7674566190327676371080) (lf 783715955561054232) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135252682408119) (lf 7822338305145354944536) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426915254343) (lf 9150666034429723279432) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727732068443) (lf 7453232281387094294542) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 10478164998020239958028) (lf 810743601377476654) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228309039) (lf 7822194193255813709854) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 738678859104550926) (lf 16980353243) (lf 16980353243)) (node (lf 3293449) (lf 16509747222) (lf 3293449) (lf 3293449))) (node (node (lf 97318121824421) (lf 1144052854756982908) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575865450695) (lf 8855364989270316662824) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1876133) (lf 13154656324) (lf 1876133) (lf 1876133)) (node (lf 3506485) (lf 9076689904751377694788) (lf 3506485) (lf 3506485)))) (node (node (node (lf 112710479126669) (lf 3211639) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670225) (lf 6862945483724127797272) (lf 3288670225) (lf 3288670225)) (node (lf 8191291231262545068174) (lf 9371846808334429126708) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724918087124272185396) (lf 137448081276936) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 117110136316053) (lf 819744752848519196) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639145) (lf 7526983236581629083676) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 9372026969911710318676) (lf 5973401625) (lf 5973401625)) (node (lf 138555311210682) (lf 9002902898769591320590) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 14966579343) (lf 963869287243235380) (lf 14966579343) (lf 14966579343)) (node (lf 9371806279240076607646) (lf 7600977379558972555294) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604047) (lf 90170758299670) (lf 8523604047) (lf 8523604047)) (node (lf 3391763) (lf 111061680865316) (lf 3391763) (lf 3391763))) (node (node (lf 1342104577880981547) (lf 6346382602065745772560) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 119310502125765) (lf 7527055302971760164908) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 1157533969039278148) (lf 15503777959) (lf 15503777959)) (lf 3260741)))) (node (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 11068316686594672459788) (lf 8855148803294062952464) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 113263389532298) (lf 7822347323339725979692) (lf 113263389532298) (lf 113263389532298)) (node (lf 16175112365) (lf 639585915353808904) (lf 16175112365) (lf 16175112365))) (node (node (lf 96216999387271) (lf 3408255) (lf 96216999387271) (lf 96216999387271)) (node (lf 11363716799950966136852) (lf 7379481339386699038744) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8855378520966094717072) (lf 8855337975369133785142) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204444672231) (lf 135249326424076) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 13745439023113) (lf 963859941058854942) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845889723) (lf 7822203199355556839452) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195851) (lf 10805641224) (lf 67626341195851) (lf 67626341195851)) (node (lf 140204578889951) (lf 9224137730163476873236) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 99517413531813) (lf 1080973872671359048) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105529) (lf 7379508369780556333096) (lf 2105529) (lf 2105529)) (node (lf 729121) (lf 909817295487451172) (lf 729121) (lf 729121)) (node (lf 3195173) (lf 7305793449980110340134) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 9372026932528314974224) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 7822257252446690033710) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734767) (lf 747672307484508168) (lf 17114734767) (lf 17114734767))) (node (node (lf 7600842271574514024582) (lf 927831143100301328) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339772698647) (lf 7822239225953552613400) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804037) (lf 9371846811632964010042) (lf 14832804037) (lf 14832804037)) (node (lf 136905775325369) (lf 909805195020648462) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550660235) (lf 1080956280485314600) (lf 12550660235) (lf 12550660235)) (node (lf 12685107357) (lf 7896161312436369653788) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 9396297740) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 909818389160312854) (lf 3187075) (lf 3187075))) (node (node (lf 8486322024707362447522) (lf 981902377450422358) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125358554284229) (lf 7527172394363048755240) (lf 125358554284229) (lf 125358554284229)) (node (lf 1712289) (lf 1157562554328760358) (lf 1712289) (lf 1712289)) (node (lf 3309867) (lf 135253084520516) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 11745452175) (lf 7379409281792660979736) (lf 11745452175) (lf 11745452175)) (node (lf 12322848423588720590862) (lf 7896026217641687826484) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 8255348851) (lf 9076545756577952743432) (lf 8255348851) (lf 8255348851))) (node (node (lf 188437) (lf 900809545872900120) (lf 188437) (lf 188437)) (node (lf 1515577) (lf 7896134288639582126104) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215052822) (lf 9372062992111659581512) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827243696219) (lf 93468018163726) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 14832345237) (lf 918829992434565166) (lf 14832345237) (lf 14832345237)) (node (lf 8523341871) (lf 7822203200455068467230) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 882783596853862414) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 1107994367903711254) (lf 3326221) (lf 3326221))) (node (node (lf 101716168335497) (lf 6420151563962208682000) (lf 101716168335497) (lf 101716168335497)) (node (lf 1035945575865442438) (lf 8043735271623384268840) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1892455) (lf 13557309514) (lf 1892455) (lf 1892455)) (lf 3522875))) (node (node (node (lf 918820095555379338) (lf 3342711) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879702697) (lf 7822176175558769311768) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 8043699249423435006004) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 78074720927756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087519273109) (lf 927831143905607708) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416622745) (lf 9150296715071022415900) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 9372026973210245202010) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084797) (lf 9076707889463073259534) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270367) (lf 1135006073083625524) (lf 270367) (lf 270367)) (node (lf 466993) (lf 7896161313535881281566) (lf 466993) (lf 466993)) (node (lf 17114587355) (lf 108862456250390) (lf 17114587355) (lf 17114587355)) (node (lf 3424537) (lf 7305793448880598712356) (lf 3424537) (lf 3424537))) (node (node (lf 102816082665643) (lf 7526974222785304559632) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455598217) (lf 7379508371979579588652) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121016393) (lf 1157560357318737988) (lf 8121016393) (lf 8121016393)) (lf 3211591)))) (node (node (node (node (lf 40134926082057) (lf 3539279) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460059301) (lf 7600842263873569800208) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 8043735273822407524396) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980418733) (lf 78074452492296) (lf 16980418733) (lf 16980418733))) (node (node (lf 113811198713999) (lf 3539327) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702591025301) (lf 7895990173451506008088) (lf 134702591025301) (lf 134702591025301)) (node (lf 1786068) (lf 9150512902146787754038) (lf 1786068) (lf 1786068)) (node (lf 136905775308983) (lf 9224281840953506480140) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 101715094446217) (lf 1144003926154002462) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124085) (lf 7527082315773431414812) (lf 4094124085) (lf 4094124085)) (node (lf 16846135515) (lf 909815644542287880) (lf 16846135515) (lf 16846135515)) (node (lf 17114783967) (lf 134150351650836) (lf 17114783967) (lf 17114783967))) (node (node (lf 8412526040113757855906) (lf 963882481382768716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445588753034933305504) (lf 7896017203845363302440) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827033) (lf 765703206922960934) (lf 1827033) (lf 1827033)) (node (lf 3326245) (lf 9224263840848648126502) (lf 3326245) (lf 3326245)))) (node (node (node (lf 900812294652502150) (lf 3514795) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11142112670088899674126) (lf 6346382606463792283672) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 114912724033677) (lf 9371846805035894243374) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654084739278) (lf 891787497707847688) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 82209907429036952849072140) (lf 1080953530431176720) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65425170161687) (lf 7896044216647034552344) (lf 65425170161687) (lf 65425170161687)) (node (lf 14295802005) (lf 9371864833728054919240) (lf 14295802005) (lf 14295802005)) (node (lf 9445854497302812229816) (lf 7305649321597894688782) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119857371906186) (lf 810742501865848876) (lf 119857371906186) (lf 119857371906186)) (node (lf 16980091061) (lf 9372080982320913285148) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 891801246301208588) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 891806189405683734) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 1144031964036055126) (lf 1384489) (lf 1384489)) (node (lf 12027736550504854519879) (lf 9150485872852442087464) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 942187) (lf 891806195512819754) (lf 942187) (lf 942187)) (node (lf 3440941) (lf 135253218738246) (lf 3440941) (lf 3440941)))) (node (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 8855148807692109463576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858267791) (lf 7600896326860307644468) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306159669) (lf 7305676339897124077576) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3557007381) (lf 1116982327987077144) (lf 3557007381) (lf 3557007381)) (node (lf 8120639543) (lf 9298122867041077215256) (lf 8120639543) (lf 8120639543)) (node (lf 14967038151) (lf 9372081008709192351820) (lf 14967038151) (lf 14967038151)) (node (lf 114248065300118170422165562) (lf 9224137726864941989902) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1302559) (lf 1116988376039227438) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 7822230222052832739358) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 1157559254183215118) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 7305658340891777351716) (lf 3293455) (lf 3293455))) (node (node (lf 828759099802173604) (lf 7526956208386795044880) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 4899528773) (lf 9150666016837537234984) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 17248977012) (lf 7986798663) (lf 7986798663)) (lf 3440961))) (node (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 6641602569237720039448) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 8043708256622689763380) (lf 5436416017) (lf 5436416017)) (node (lf 1117027413064843444) (lf 6272640659568023879692) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 2080579607) (lf 1134996726765027356) (lf 2080579607) (lf 2080579607)) (node (lf 16711622809) (lf 7527028272577902870556) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 9372081032898448162936) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025498824769596) (lf 1125981278890541076) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319071) (lf 918834390481076278) (lf 1319071) (lf 1319071)) (node (lf 96718788214909369626001440) (lf 7379472340983537303592) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 747687700647411745) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 93469628776486) (lf 3375389) (lf 3375389))) (node (node (lf 783720904639398026) (lf 8043483056850111528976) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 972891882211819656) (lf 9371756731943835041836) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121098281) (lf 1157560357452955718) (lf 8121098281) (lf 8121098281)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p28658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22543e8510387360e5c1c8838920b21cd439789c90e6633ec0228007005600b48745101a0de053a87fc83f0ef543f639a872f0bd2096c32050fb846a43be0c38006a1db0cc40a850bf899a127268cc665217d06d68778d1907c637ba0d9c1e5036a06cc84a50bb8e661cc485d50e98e6a1cbc87485fd21d943a639a872f21d2334a83ec39b072e41f287cc77710fa20e23a2c7450ed12f9e66b860117cd42ee2e586788f1722543c54753a1762092049c093000d1cde40287370ea6019a87bc5cd077143d62e59008a1e70474868815090df220443750f18e661cc42e2867aa1df0fa468c50ed8c062f8a875c1870ba6068a874c5ff1781439e2fe8cd8a1cb1ccc398872f19fe1a2c67a50e381e219e2870c7350e661cbc67d8be30c06334a86fc3ab21bb32ac0c94fe7809a3f9a86bc7490ed942e61658baea0c3002c0034fdd9fc6170268ec2990f921dd266ec5b50b620e6c1cb802f20c1336e2e08fdd0815066e39a87311a3a435c14487310e6a18ac102872f0e66337466f8cdb0b6a16c486e86630336426c2e185cd0d5e17f465f83f91fde37dc85c8d9a83371cc486b87350c56066c84d50dda1ae1cc439a862b0e5e1ccc66e8cdb21ba066c31250d78e621cd4397873319ba337c66d8c7921ae199486e85cf2135437639887350c5608146cc909b0b9a37cc2fe85ff21b70e9c86cccab0321435e399873121ab172c33d50d38b96426a868c78111121dd268ec5cb0c4921763a2885c9a3334741ef8d189007217c40150cf8462189a866c027000d0246048800681330e6c1cb8fe703c9025e04b80990c89432e0cb82b2a193014c00350c78bc643161e290c3875243067f887f4a17f0cac37f50bd9112221a7f0cfe103e542e61d287f30f3e0652656c7b9035932ae3ce8c5990661fc25d7c72f0e6632b439a8cab131a1cc42da85b10bfe17f45d78c9b18b2172c31386250cf242e41d683f8a0af17bc2e44c598e5e1ccc6568731195e1cd465585ff175e0e5c85e862720ae316285ec72f0e6632b43988caf072e0e442e782ab18b331643328ddea17721f4445477d8e921df285cc7330e620e6c1cb85c90cf617bc0cb81dea16f00bc0034d6b8d5e35aa85ac3a70fd317043f490b390fe210a858c5b1073a0e5c09250af809a001a856c051000d42ae0258144a1530c6c0a250a78bca18fa852c5e707ad428e0228006a0031094800474b90fe1d2a812c7310e5e14c437547ab8f5640941e250a187360e24009801104bd427e0258006a13b0a4c0ca509b8e6a1cc431250998e5e16042dc5097a0de054284ac72f0c81424e0988006a123011403c50698b3641a4257508f8b3641044498834a10f06042a89086a11b060419b835b073d422e1b190709fa70e4c1c18fd2a11302140418a50a10f15d42dc5079890a15d484090790b72104428283b89a7734ec69e839ea10b168c2d2839ea1070eb42a98446a103152c2a683b8a0ff10442374a5b94b6020454d47dd8fba0dfa7efc5c11fbe07c283cc48520f216e2831d06306fd41f60cb81e6a0f7061c0c481dca0f30fbc23750778796001a83ac04500e941ce3a48840a0e306c4165506f8b361e04444883697132ebc1ab8b88a0db1f74835c8890f7941761a4905ca0d320dc411c889104520f63a3883d0b35419e2cf846e902b151410b842d0f8620fc40a506585b21a3c1bf904120c71f6c449c8951125417618f82d906fe417414a47c991121f22830c1e500260ffa82fc29906fe41763e488890fb9362e6c78d8b073d34b6531866514c134ae13e833b032e34b4695839ea0b709f419d8197046941660c190470b620e7a3c1c2990f061f2e43e87caa0af065c6d0c33b0555367e6cf8da1073d41560098006a0a7061c14d81d10345413e079904f01f5414617d904f8a12411a826c40b20973ffc0f950498b9a1722823c183024d1d663ac8881100d1e8e2e087a3035541162f385c890e317942e4475b90e21d6a821c7150bca1aaa3e9c8950fa51c4e393856f0e2541063938712a07f22243c0503d901e222442d503b90e2220a81cc5d30b91205e44a8816a06f0a9c0d24bb38bca1aa23b8c8590ee12ec639a8733176a2ec42fe8bb2a06b40841e147fd90661ff2819c23b03e940c600480ae8f7340343d0473f8e7e1ee2817c611205b103c7ff81f4a0573fdc1e150298e7e1eaa813c7ab078e409639f87fea04722043ac50218ffa20cc3d44ca98e6a1ccc30086031951401680285c0901321c4404479f8e7e1e7a80bc7350e62405a80fc195203b40343d8501b8e6a1cc41118626a03317043d1c7a31102211280bc4350c4940560e28192a0270f7c1e150118e661cbc1cb838905961a92807c4bd0cf1403643f8794a0171cf42064fdd9fba2022804c7330e62130433c50078052034a802c84b2007202c2075001881a3fce7f983a69fff1edc405c83310153ff60e28d8e8e7b202c2e0873d10953fee0e28d989ff3010c00880069fef1fdc4034ff5881a0eac7f9c8051fe321fc3f44fef8e661cbc27186a29fdb06fc0d547398f661ce43d181aa9fd70b040d64fe980863f9e00480069fcb17041e38fe3908a1fde44087f68f6b21c43da473b8e76211e42385c09fc317047efc7b51fbb21c44234fdb8f663f6644087a29faf1cd439782510c813f561cd83891fa706240c5825e9fa30e6c1cb81b103bd) (q (ReplayFast.packedGroup 6 0x1640718c29032e32423b3c09709021cc4397873319fe2b9427d82eb02f61c942c6c11d0ef620fc430864a8567015c04b872f0e621ccc67f85fd19b217fc5f480351472120401b8ae509f60bac0bd85b50b620fe4803801719ba273c2d182b3023a1ddc43e87670182359c2c6800701ea4324237812b19a633a22c6c0570e621cbc4e7839b07220eb466f805d185242b411a42b383321cc4397839d0b560e5c1c880db02ba0acc59f80e319210ba600b81990e621cbc3998cff012e0e742da85b10b560e6c2c9858d090211ec51c8cdf01a200d4019807100de015c5f48ae518522cfc174832d0fbe03946be5007812e1cc4397827104e62fa401a8a389ad70664398872f0b6216ac1d084ab1ad53376398872f0e6633fc04b8cdd21cd35f606d8d6b899633c266ec5b50b6233741e58d6b07fd341639787350c893376398872f19d235ac67d8a39073a16c42d183970712049c0b98ae516fa020c682801919ba2fa26b5c0970e5e1cc43998cff005e33ba690c86119fb20fc3b54cfb873a16d41cd900699ef09cc24080be99cf05cc0b18b7c83331cc4397873319fe025c0cc8ce719b23374677c5ff17d1339e39787310e6633fc2fe809683331cbc39889cf2146066259ec52f08311a9e65786a71679334e0418b7c991f2fa43008cd8984f174c81b47478a921d1c8764be3872e0e440c382a921e106660cc8a36967b1cc439790e5167a33d20ccc19907360e445f190fa829b1524198814c97cf223c3c3c83f0f0d2f8e0c58199000d2cf60848d7c95c708dc3224793912205a43a4c7490f2528de39a87310b96189a3dec5d10b91066e2f3863e8333434c02980510b6a1cd439987310b9642ec84186270cf6416c07ed0e9012e1ccc3978be6812f0e4404b85ab073a1cbc39a80fd167a057487a8ddf0722025c2d5839d0e5e1cd407e8b3d02ba1cc467e873319f6198c332910681fb025c398872f0e6a33f43998cfb0b6a0e741cd839707220e240cc8cf701aa416451b8ae301fa066c02d8d03022e00646938be321ea350c3328c8f20fa18aa07ec72f0e661cd467d839b07120e441cb8cf720b22b8c17584fb0b6a0e7404b80d5146e1ef43988cfd066215246b580fd0cc619946778c8f2106334c870801b1a06339c02c80db2196309a07ecd6b0b6a025c3de872f0e6a0e6c1c48391072e066467b905915c60e7406a8a37028e34846a181170036006402c8d6919a62f8c613908320fa03f26b5c5b5012e1ef42d582e5088d33de3de872f0e6a025c2da85ab002e35ac6778cf7201e066c25e8446a01f10748698cf78e621cbc39a8cfd0a920cc400b8cf715c61ccc67d84fb05d6339c06d80e3191e0e5c1c882ac99cf05e46734cf78e621cbc39a8cfd066215240bc87250b620e741cb8125220a33da6b5c72f0e661cd467d873119fa198c198854902f21c942d8839d072e33cc571812519ef036c0a6c14d0e8f1d1c3c34cf389e605e417580e519cf0474868814c8f7b1cbc39a87bd0a5e33da3dec5130f79221e11a86268f7b014c0a387350e5e27242d1839d0712106c09f8173014e001a3c0c7310e5e1baa3a3c747111e1bfa3a0c7350e6218aa172c5d10f790666398872f0e6a33f4198854902f21ccc67d8725072e0e4417287410f02221c0cc8d190dfe323c32e8ce7056506662e7909b0e6a1cbc3988cfd0e6633ec19882e50e82221c2a487250dfe198c677865d03321e040bc85b10b560eb42658ce781b60532628c5d5076d0666397873518a2036c8708199191e038c8588ae2833306640cb87310e6a189a628c2e50e821e04398872f0e6a33f41988549102b05e40a6467d809e001a172c7310e5e1cd467e833102f2025c3998cfb0b6a16c41ce839b0eea0b94647867d15c613ec175811b0232005c07280d519de28dc00c801b17c6334c628818d032e309c02c840104d60e841d6819b08fa2052628c39b072e079a33ec39d072e16c4092910521ea35ea172c72f0e661cd467d877505ca2b8c85887310e5e1cd467e873319f619941448d7b098219f2172c2e502f213ec071811896f735ac6b447af90be1eba3efc17b21e51ef63998731201d09be43e877684231f7c1bf4097812e1cd439789c9214506ce836837e812f1cbc39a81b3012e1cbc399873519f616d41ce839b01a600a401390e883671cbc39a8a3704de06cc0178cd308fe168c0048389073a05cc5bd800b001a005c8818ae307360e5c0ef821104be314404087bd1a96179467947bd8e6a1cbc0d9800b07360e240048a37002e09bc0178cd308fe0e5c0ef821104be1d0a108c18d0e5e1cd48818ae302f6015c3988cfd03d20884613832f04d6084406187bd11121d923a1c735212906ce137873507360e5c0d944378e5e18fa137c72f0e6a28dc8818ae317c609bc87080190b6a16c41ff80010e6a1cbc4e485a3073a0e2483b801119ce34140b9808316f509be3978735146e2f8c137910315c600643998cfb05d613ec0bd80570b460e741cb838900120034005804102e62dec21b80c30ece1d0c3bb90b9023510de39787350b6a16c42d1847d08ee066c673846f086e0fe2885c17b023a030c884c77710fa1d9a85cc1052171441e67780f1191d33ce39a872f0b62168c1cb838909ce0b4c6798109175d209e3a38826a20b1cc4397873519fa1ccc67d86630cca33bc0778c8e8fa3) (ReplayFast.packedGroup 6 0x28ae1ef8a29a1860f0a3f8d0c1074d1d7e0178fd70ebe1d8601790108ebf16d4397802f0e6a18fc2d1864104ae11bc2978cd0873b1f643b0409990661d7a017c39b072e171c6148b67005e17bc65d402f8bd22d9c04c8c290b8e1ccc2d885a307360e5c1c485e503ca0b343f8839d005e337c0038bad09ce009c5d78a2b14521a1c5e78dfe94532d940418a28873b026403f839d0b460e240b9402f87362d9c1cb81e507120b3461485c70e6a1ccc0038bad005e327c64e85fd19251fc62f2809900fe16d42d885a30fe211ba666cdc307be36f2661c7330e6233543658ccc96cf17a45b34ca586321bb25b3c5e516ce378a5e7c4511c092d9e04c8ce70bce18ec6148b67179e374c2288cdf1bb52d9e04c807f0712339c2f28397059a179c31d8c290b8e1ccc1ce85b10b46001c2738bad02e633ec6528baf0d0e327c515cb67010628aa660c6af0d292f3e39a8bcf1986180c2ff8cc099871cd43998ce50c02330a673c5e719cd33a60e481ac99cf1cd439785b10b46179432284e7013201fc2e185a309422cfc84d4cdf8a5e106a654c7310e5e32a23f8c4e70fe121ce42c887299770794658c00d000d2f3e39a8733179d329639a8733194932a629986ea813317a404c4bab832a1e562e090b30f2902662f38098910740d40d7473b9fb21faa370c7e907551636370873b110502662f28d5507120e5c1668c290b8e02642c68bab175b2eb46d24bb181fa1cd43998be10d9a2ec465d860319612f8639a87330e622f8264cc7fd078d325e08b8a708fe314bc25046db90660f7c3f883a68da71b4c36d8128909321242e04bab8e6a1ccc5d58ca9192e17fc64c4bad9bc60b046ba4bab8e6a1ccc5d58bad0bfa2e8a66ed019035932966528ba90bfe329a5e8c6cd0d9640b25e7cbcf17a217f45dc4cd98892103a668c5b10b46139c25042e59c0e0b946fb484d909a1702422c8450b812f8667c8be10c0633422c6cc290b8e16d42d8858c8db31b7436a81288da31b64368812899a710742064caf8c224132648c3df074d30a6614804d0b6a01542e187350e621cbc2d185e708de19140fc86269853014c0258c28991f17047f183c298a7110c3124c298b6a168c61485e708dd30a639a872f07360e24322863f0bd2097a5f4c17901ca0b9c08e4b7d84fe03425bdc11f01f1049e015812687fb125414380d287f70fec2d783fc967f120c83f4ae5891615342dc4a39830605ca4e7c49301a1099e133864a905719dc2aa870882bb06040ae479386621bf229dc78b0ee50c9629d87290ace05dc19286d506961e4c37e47ab85e21a9a3bdc5cd07691dde27f857b090a16e23b6c3a308f210b23b5c4f107460faa3b4c4ef020e04620a8c179065a01640a8476785263c6a3a0c4c1093d1c962cd90f90231105602484148d4f140c09244f38b9e18920a4c5e30f5606b2094c7310e5e1ccc67f89cf012e16d42d88149025213ca2c6c00700120ffa279c5fd0bfe33645f490b707fd04a60258128856717341db4199849e080a0a4c12900221cc439789cf213d04a6094814903321cc4397873319fe058415944d7a1b20ea20b1c047000d04a60b1812902921cc4397873319fe025c1ce85a307360e5c1c485ff17d2079c01a803714722b940b98b7d0102020c6298ce91fa20f2435342e9846a111c31542b39abe1abc6b0412985d21cbc39885b507360e7415980d3147205f409480db02920eec2d885a3072e0e24093817315ca2df400d801919b22fa426b83c919d234140418d4b020a41c465744d78e621cbc3998cff09f60bac0cc8cf5020e15b46bd81190ee6225441586af09ad0ba615987310e5e0e742d88397024e2b9404b872f0e6216d41cd839d0566034c51c82730252036c08a876685671cc4397873319fe025c0b182b302c605241f882e9200e005c09480db0e621cbc3998cff012e1c9451c817d0bfe2fa401b8ae505d613ec2c644a98b9e406a094c7310e5e1ccc67f8097073a16d41cd81291472034c87387310e5e1ccc67f8097056700d4677412982920664398872f0e6633fc04b839d0b6216ac1c881290566057459f816307e2132c3a08cf11ad2350c07485ff00b232445f4819718510ace00b8097090209cc0be87310e5e1ccc67f805701861db43b487e710be21043bc90e7002e05240cc87310e5e1ccc67f80970e4a0e742d885ab0b460e241f884cb19e213cc15987411abe37cc2ff84a917d2166c01b8ae505d6339c08d47418e621cbc3998cff03320acc6b586af02c237da159cb7b02c317ac7f7412999ba1cc439789cf21461cbc398839d072e16c40948ae5031a066404b85ab072205740b08b3f01ca038c6788c9109960acc02c805b1852337c0cb83ad191d0ace398872f0e6633fc04b83970712340c2fe801919b22fa41d68d2b0e81058e39787310e6633fc873809682c3349c68480bb1a910526398872f0b6a05243998cff012e16c42fe83ff19b1052666e87310e5e1ccc67f89cf012e005c2fe85ff19b22fa48038037006a2b9451c817b05d613ec24082b30186442c3b5876d0ed220fc3f3885f0fc621043bc811b21461cc439785a307120e740b98b7d01b61c942d583911a4605740b08163167e0dfc0a4859a85671cbc39880970e6633fc2fe8cd90bfe2fa401a8a39006e2b948038017073a16ac1c8805705661d9c06d815d167e))) (q (q (ReplayFast.packedGroup 6 0x1cbc31581f70dd9330632a8cc0a23700341ea51198452011c0ff51179c1619540b08e0c9ff7061c7fd4d039a0607ca887c1910f3a443c3cc4d9583e208146ca51158946444e3f483a8a007400c3db506da0da182a841c5c11016213439f87350e62336c207841d0db2420c31551118d2621cc424510f90161ed420786d903e5443602883190405425e2ec9096a20f32b40c8502b908a212c3054e01a056102a6e6cdcd1b92195c6474c53840a07c2443c5cd0e6a1cc462988869b2b107431548878e6a1cc41cd8391030e221a36bc1d321f51b3e70083df1bf104a636786d702510ba639a87310b6a16ac1cd839105d135061cd839707220e246c583df1b2934ee1cd839707220e246a083df1a7544161ef90daa207012421d8416a1f7002c0dc50f98ebe211c2e087b518b207c46de8851074d1e5610587949bc7378c0d550178b9a405a87ac3df0fe143ce86083c28fe31fc41e14ffb8b9e17226d9c5db191d344e0e581c51a25350e0c68ffb1b6610dc0098d4308c6380a6a1c18921e6428c6a150f3883a10946f985cd213543c617986c086ef05f441b88350e8a09bc0608377023943b62848503093943a600981bca1cf141427e83cea1cb1abc30350e184f2035286cd0bd0fb93fb611d8feca1a7021406050d1899a432e251849ca173128c24d50b78a6212826b3c2051acd42ce29886f0a1630cec13a839ea15b179c1e950978d5e182a336c6af0cd93fb642388450f6a3f640f882051fda068284ac2051fbd422e284812485ab211c2e088090ffa0b523d3c8730f4d42263248608a10708140f9507f8bd2172283ec4510815418e8318710a0e70bd40f250718c860a1c058429d853a43aa836c3d9099a0f527edcfdb101941962e183d2a0b3127c24e84d90a493f5e22e8fd68d7f0bcc35f504d881e40e6289849ea06f12e424f489587b206fc86d42d588a22252168c2d507060b4244ac895078540d6289841d19cd407642385c110123164206901b8a26127c25183aaa02312f41db500f8a62127a803c4bb093d296e1ec8a5a9fcf13347f345258a3e14942dc4ff789fe12727f9c51f096e127a7f7c4bd09393f9e28984a09fcb3fc41d34c998b82114464c43e787ce41ba7f1c31f0fc93f761d380650eae1fca7edc73f03e13f5e1f683d29fa3070c0c84de39fb607c20d7c23b035d0af615e82b90fc9370e40d88369b4b3f741e24d7d8a021afa6bdc303027935d6423823b0f6a07c26b5c23b03e135a61f183c49acf06fc0d04d61856a06fc0dd4d5f8d5e19ba381c703062f0c4418b47038de21bbc38e8703073d35562ea81a49a97123c0694317862e0e7a6a4c50f01f10a8615081a49a5715741a2815c9a4f02ec0324a5b94b60f4a691cd890fc934660e581909a13096c0dc4d05837a06ec11b81bf03e2340e80e819099ff08dc324864299f73fcc2054cf78e7e0644679c1f1037e08dc0dc4cdf8d5e3366422886f0d2933362f3888897d317541dc4a5b8892102a44ac40b07b210741da4889830e40e2441c04502a6050a440c6470a26336243fc451078d21f60a980fa90d30d4c832486782f2425a432c5dd18511d1e0bc874690c70bbc845485f8a8633ca0a6c179029921668448a5a90a31d7c666483f80a6337a419c5e31105207627a8be884cf1cb4133412785f6049a3b5c4790ed51da60bd87688edb14fc3b647938e521e4a3f3c72b1a31053e0bc814e829705e40a547118e4e1c42387c7270e1d02f60be80bc8d631cac35840c382fa030a05fc17d017d04760bd811c823305ec08c411b82f6046a37dc7290df51bfe39486fe8df31ca437c46fd8e521bf2325c72d0c951f5e3f387d68f8f1f9c3e347898fce1e223ecc83f10391e4641f87908eaf1f643ab47518fb21d423aac8330ea91d3e419874e9037217c40d481390be204a3e0c85f0f8120b643e882c904b21f4412480190fa200241cc8891071036644480d890632224418480f9112203a3eac8890fa920be44a882e909f2164434484b910221423a6c8810e99210643f8866907721fc427465b90ca196a41cc8630cb5170642585c08b3721042cd48379076166a41ac8390b351f8e41b859a8fc320d42cd437f8fc60dfa3b7c7e106fd03663b780d8886f1cd4017843682cf05dc0b3416982ee05a20b2c17702c903060be80c082d705dc0b54a398afe28e259fc575167d33c62f181ae90571cc44154b7d830a2df24e7c185139d1a9e0c186a699df05f467b4743805e1d0a06ac18501a9033e0c280ce81a7061406940d1830a03420b9c17f02e507f60c581fc99cf184420641238306048a092c183024906e60c481b88d871ccc36141bb831206ea0dec189037906de0c481b68d831ccc36046bf8e661afa35ec7330d791aee39986ba8343061c0d041a3830e068a0cec1870339067e0c3819e834b061c0d2420183160802101c18b040507fe0c581fe8e471cbc39147098e621c225d6c04717590ff60c283fc8f57060c3d54ce58ebe370a668c5e91fad1eb643e87ac9977192422486428fcb0dfc2cd90730fc91f6e3ed837e993f0dfc3f387e4993b179c235801107ad324e02180c500f130a60e281ac979f062c7f347c5912a1f125d7c3c316cf1fdc3cb47958f2a0642421c8430b8106660c5804d03311cf639e840f0a262d9c2504bad831608a41004b67899a3f925b2cff7081d) (ReplayFast.packedGroup 6 0x16d40da80d101a6011c65841f999a2025c21b84490e8608dc3d088050812144c3c085a31b6d06d609484a907360e5c66881df0152028c1ec900d1fe20eac33481931a26003401e4161825212a41cd839719a2077c05483d901fa16c40514097812e028c0b084f2812f1b44051843708920b943a18237036a07a40fc8611025200bc39a87330e621cbc2ec85f70be617ec04b8bdf19f206c45e886a51c1906d630887310e5e06d2368c0a30c221d0c21b846b1faa112411b802f0e621cbc2e485cb0da206d488b46d18cae377a363c5cd1a7516c6398872f0d8e329488b45a3838a06aa0dac6eb0dda144c181902c81530f64399873117c218042fe8be4814704a405185cf0b9a06d421b812907b21b3c3a185b50b460e6c1cb846f013e16c405486c983be00f2051c0a3086e16c636785b50b4643f423740a38ebe04a43a182370e6a1cc41cd838904be10dc84d80a90c4e1124051841d040a07ec2d888508d270a4c0c945f5841642722d8c887000d0f2e36787350e6216d42d585cb146e18941e4c229088d04a609486cf0e8616d42d18161086e11bc12d876083f718440fd43af840a1d0c11b84a919a236746db81c503221ee40d542e58e8608dc39a87310c22213466d873f1b2904a609490251bd104ee2e585c8825304ec094860f0b9a0ebc1d082e50e8608dc39a8731212a189a1d7c6cf0e8608dc01787350e621cbc2ec863f213638143138449083a08140fdcfdb081504a609d81290b6216d41fc81e90e8642840fd82e9800e011417441f98e8600bc39a872f07360e240fc825e83f700bc39a872f1faa07e6235863e827704a43a1813b03161d7c0fd8bad075e07e483b8436875f1b3c39a87310b6a16ac3158627075e111a0fdc75f03161d0c39a87310b6a16c40fd81f70c56189c1d78cb108010b9632b82e4827713cc0948dcb0276372432c85cb21361074397802f0e6a18fc22486cf1b8e183466d413b8cb21b3c6e3860d0e8600bc39a872f0b6a168c357813b0c7e11241e5825b08de0f243678dc70c1a211c4248809109e103c28986cb217219aa1e5c44907360e2412f846b0b824494672413b8d5e1d0c01787350e5e0e6c1c488490b82211443987fd10961a4c30582b5037e18fc224813b04be11ac1e18ce482771cbc01787350c7e1b3c3a185b50b46096c0dd83cb08dd04a636c86d10cae1b3c3a187350e661cc4397813b09e604a46f88e051b8e1abc66a8cd70d9a1b2465985c103ee316488f862a825304ec27986d90da2195c30681291b7a37dc25486af108a212c3058cd11ffa36aa094c13b09e61b6436881290e861ccc2fa90a11b960ba43578999214517d630686d10cae19743a187350e661cc43978397072212a42fa86af19aa335c2e086cd18b232cc0fb862b055610746368669074917d639a87310b8231641d3841d084a18ac1148d4489e717642ee8dcb19a236d209dc6d90da2195c0948743005e1cd439881e90c1e42841e984490276420c2ec8df705d213cc6cd85f5221e0814315841d19f517d639a87330bf217d466744f38e6a1cc42e790ce85d31b3c39a87310b6a16ac22384f305d104ee094874321421b6436886cf0e661cc43978e050d5e266466a8cd70d9a330c659813b214643bc17446d998a6173469e46d182521b3c5f18e031c0e183432c85d90da232dc6e4884d108e210c3cf88091fe21b6465a8df30b9a334c84d4cb58e6a1cc41d3841d1a8632a6891862a8db31d0c39a87310a261b640fb862b0c4e10742e6849f195237ca5f1c02f0b9640245f185c88db31b64398872f196934f60178d3b8316172265bcd990952372265accb70d9632d2094c75f0252314e44386d38b9a00bc2e442e58cb20b92368c60f0b822134405873f0da104a6367875f0da604a432c85d918a6371c6de8dc90c1a172c3998731222a19e2629c60f0d9e1d0c11b88430b8221347f8880b0e7e1b446f88e0318a61cd4398862b21761074654c4a307491b463078743046e1cd439881f103ea081436c8cd30c5504a63af86cf0e8608dc7028dff1b9618342ed8ca921061b44094902c995300bc39a872f19511b4e3af86cf005e1cd439786570da638146ff8dcb0c1a176c8418ca9889218fa369c6af0e6626643af86cf0e8600bc2da85a3086e3fec237912905d11b3e8939017195234ec36988510c1e1b3a369d1270ebe0e441c48ca9063634ec2d885b5202e0fe4398872f1a7a1b4c65b86c9196934ee69d8d3d995237a269dd1271a76176c6e94d3ba242195c80b91270e8608dc39a87311a76173c3128627083a081487c4d3ba242195c69e9017224e1d0c11b87350e623734315841d087637bc4218ff1074e34ec6a0820b21f137be42890b49b9b448432b86c5202e449c3af865d0e860e6c1c88235220611246f78ce510a237326f7c205046e3f7a6c7c3df191d34f680b91270ebe44843a182370e6a1cc46f78dbd0bb634f431582051b1e32a46fc86571fbd44a605490a29b1f1d7c6de860f225d34f689490171b1e449c3af8dbd22421d0c11b841d087634f4105912d225f32a46fc512d8ebe36f46f785db0cae183c87c512b8d5e1a42894c02f1ff5449e01787350e5e118c31f5121a242377a892c7fd0785448e1028190a2431cc439a85cb0c4a10ec51b802f07360e447fd85c9031608d288fc41d074d44763a187350e62)) (q (ReplayFast.packedGroup 6 0x45428b9c4d3078945c62a78708a2df09d412f516d82f60b8c3ee4d41847e350410a516b846206828b4c31f05b21dba8b3c27706c606c412f47d187260e3415447738912034c068800700f6003459f42c586ae13bc084868f0352046c16287d10ee54596190826b193d458e08e84af10461dd28b0c48122a1457e11181fca2bb012420c515b8d5e16c28acc7150de1455e30c863e828305fc0c08140a26f013489b515589c612828a9c46508354546139864a97cf2f9c0a7514f809210ec20c514d897a127a8a5c5b5018545260e29104a28f11448a2c23b03f5450e85e86fc81fb15c407e482d8d321b02161c7db0fa20b0a26ac835105a13528a0c5e3035944fe1058190a05b44d48164aed82f205f40bb89eb00662bb26d2c3df1b4901860bc817d00c134460e581c51a2144f62aa834501da057289dc27f01a944e621a8418a26f095c101513587aa12141eb5133868609d411a50c3a1860f02898c4190906106a897c7010ddd44b61f481cb1a321824894c84b0f2d449e1f8911aa24716143914e0d8b9e3832890c3ef076d334624188870942334424f511f8b760e9c20383c2a23b148c271839f21ce127288bc185030201da5d1c3d91745445638a90a6a21f17a41288642a21306140c190e9007540c60c2817f206143a600685b3030a16dc0c183f921d20102880c7b9032143f60e190daa1f3000c438504b9b7e0f8468a477f99ce18448254167902a059c3c5877ea1d30e541cc81e70016077a680c57106b205a25d1c185030606fc00c80411a012d160bf8183168a04145384a27830a060c5d18ab30032289a68dc3e907be346a86ec2f505da06ea867c5d9095642361f486af0752423430550bb8462069205ac3e1029102ce0598001016915462a8815c9fbb10947ee50b985da42d62e781a2a16300fc01c84ff09260e7a850d1090181427617586b0a13716140b950958a0a13f41ea422f845e08ac158482b867e20aa846cc5910a9421e2f7801319a60f5c27f84009a13003c2f48d08a10717b42e45079884a3a1a83bc465082d416628086baa07710ec1188078a05b10041ea502583fe00040dc85c3034104a61108128a02f18e411181fea013173c3144a3785e60ac2094c1ff040228dc0944ffd8aee1ba43914fdf86ce1c8a5f4c5d517d210641da85050aea152c242839e8eef15cc3bb4e0b884a0e9a6fcc2f1059504a611081291bf2382c0d24fdb846e07fa706c001040207fc0d081a51c0a0ccc7064e0b8666382a7eac5e70c8538361ae8e0b84ee0ac2703c55702b938160d282f50341380e0ed81a29bff0fa41d34df9844204a417a81a499a7004c6694df7817600826f9c00f0bd2096c0de4df18aa60e7a6f7c01307ad37a602a84169bbf1a943558ddb8a021b0a6e9c7510fe537361f083a69b9717bc8744d9d822e008a66accd50c15093e2ba857b09410666026824f001e17a46ce81989b9315dc3914dc78a5a12826dec203066a07fa6dbc25103fd36d62f486468eef13fc3bb4d9b8bde004c6cd4db385e604ec3614dab861e08026cdc1b91b36080a6cec1b91b3707fc1ad82ef1a7936661b28d958afe05ca6c5c3650b0605ca6b0c35f02e535162c185850c8d350e3fe8cee9a831f143dd4d3d84fa0cd41584d3b89560ea2687c00f1a1d344e0c2817f1a1f093c0564cf9863604f2677c5df078933963138629067e15643844cd78bb60f7c30483c319ab1ff442a4cd38bde0f4a668c4fd199f15ec1cf4cc38bca1c543514cb78a5a106265acfd90fee0f1434581ac996718fc04f86408d7f1a7c35f4ca58a021b02636c34905b21f72629c54900be2f960a78be70df92f8e136864a8297016c0a54be18afa0d9c350872297bf10d420b4bd1850e03525dac50f02492ec628786c295fb29ac5ce80e515f92cf6296849e95cb094488c4ae388860ed251bc04703fe0d7410048878a9a154c24f4851897603ec07a82f7208d10e60248439082d00be01790b08e0700bc3814781805e4162292c02f0a490c5e01783168eef00bc5724761805e1dda3afc02f20f11d0e01790868b7300bc846439f805e16e2158c02f073d0abe158838b055d087610e81fe8e6b00bc0ff81b9037a0874177839e8e671074398c449082d1cbe86e83a88dbf11241e146d995c607c2369c57106b21f92368c531027d1b3e37581390dd91a56062803a8bef0c6410045f3829e33bc2dac7450f0916c62ec884b10de182c6b086948b5707240d541638316058a279d03b0dbd052626982c1029112a62f181aa886f19642e04409808e01e21e5c80b0f390ebe2128cda873731641d44397808a054c03d43918bb60f0a1c4c3df1b650ba60df823721f50b962e2800683f3014c59e41b5897e12720b0c01307a904a611081a081fb0d6438840a982ba04f2051c179065a017c88040978012427a017c6cf1bb6028c3a1802f214210dc2358fd505d21d0c051843708d63f54369402f8e86028c21b846b1faa00bc824809709520e6c1cb8743014610dc2358fd502521b3c2da85ab07220e2422380470152362c1f48cb11a1d02a604b841d02c1025e09484a907360e5c66881df01520f6407e80970e861cd439987310c5644740fb83af17621b3430085fd176905861e58161012e10dc2248cdb0c1a07e417281b5204a37e2172c3cb204a382a0dac39b0e86028c21b846b1faa) (ReplayFast.packedGroup 6 0x3ad25accc6316b2041c5524c878b8a12645128c868c57363c0f69195074218ac24e91a70b5e16cc2cf850708de36aa5aecc7d16ba041c5554dab8b861aa416382c90b8a2b94512824b0562034c119815900fa10748c086e08497170c327824b0c8518ae6c781ed1d7a4624572862a990f0e841fd8c6907be0fa47114a258016428a315c4db0ae612648a7862b144a14848db4a258882193485391150e420c6c1198daa8c57136c2b984990a42453c8db84410c9a429c88a8c87213634840228a25027a01b40ac87090c55453e237864d0912321c6908a2496c346b45b08105155d363e0f69195229e440c572852d1b1e3b8a8dbc3a107f20e7c8848d1b18d1466e77a919b1b4946d67548ea51b4946ce327863ea35b04440848a52a35701dc1a0807896bf2ab40838b5ea33f0da40b9519583da467c8ca91ad09c646aa8d8c4bb02b603ea8d7c183030203ca8d6c0130b8612746f79135094212ec84a85750e860e7c0c180f2a32b07b48cf919523571764774519589c605841ec8ebd23120ea439787ef109e465477351a984f2034a8c4d1891dcd469e24e84a10a96132a8d2c4df1aa60e7a8d1c7f30755468626d843188620e7a8cfc5db1dc5467624486429b7b09446de422d846608b4158519b8c222b9476e4eb79d6e184475851998c7218aa8cbc193232b17e4337518985263a9a8c0cee50c223b5a88dd00d1fe221040c983a90c0619ba77bc7150d4932a68c0911898533bdc3d38eb6842b0f841d441b383660852435c54b0aa610620f6cee71d7a21ac0f68c291952128c759849d099a3a8e0e287a69953128c76884ab10fa3a8a614c4a31df212ac43e8eac90d73b9c0f68ebd1dd23b2c75985e1058230a43f9885710d60eac20e81c50d5e06b4872866b0f421924379900d195130a68148c28a07b141c35d50138c22103a7edc6490c551e9e2f082c1035a1e9c2644eab89b21272752ceab0c223a9276fc3df22f1351e24e84398872127a3a8c75110ad10c6024845b0862105a515c449145535061f090c6874b08147ed41c79d8a1abc1ef8eb90bc2071c76083a91d8a170c3f58c590fee212c2e08cef0786181430884cd0892192475d863f175a3ff425041c787be100c80987f51fe220ec42083a50c16181433581c708f6192c2a2903d085510e62b984e6844b14b465b8cd1083507b621c8d41044a351c2e285c31d96462477181ed09c6446c30686111dbe410c66191939b664646283849ca23717742e185c118b20ea48bb83d907aa003470f4edb8a960e7a0f6cedb038a1774271911b0fd61fcc62c8fd90f3e17042d181ed0321446e2e183a922ee0f6488d8e24a31344641148ee3046e138c204873b0b451026023821b0b860eac1d4841d07b20f541e7800d08ba034c2044a378b8645dc1d491891c35089675c8ec11d7e177427190cb044a3aec30885c118b24642112c4e30bba353c023821b2232095411291911d8e316430685c0844b011c8218225146e330a8c8c5c322ee0ea470c918987b2446a6a3c4a31a8e3b8a8c3c4a31a8f138c24e4d41887235047688ef51d86178c0e283df1a8e08dc88c8edd0c22460e8c4917c9a8f178c3d184a90f521ff462c911e9a8310e47658d472306350425184ab230e46443068611201e3b7a8c8c5e3109a21143cf884b231f07141ef918d83264506333860a9a83178c8c7917d0c2207141ef918d22ba450426b8291069e35028c7c5e31db607141ef918d09ae0ea40f687e8a3073b0475d86111b4a133486585e32305351e76585e30776011c10d9119046e095475e918d094612ac772918f0c1a351c0238ea71dd608940b180f90562047c00a518f838a1e8a8c6c3df0b461cec1d4518b8bc61fac62c87f71fb217048bc8cf10c1a133415a90431d8d4626251849d099a36928c3c87d1d5546161028396a30718448be5181846e168a8bfc5db22fb0f7c8894439a2fa354c21c8ee2a2fb1dcc765917d0bc6440c6c7c4491b1d45760e283df0e5d363e76b8eeb0c1e363a809d1030892404a6a3c183030203dc6a347738092086c3b94dab867218aa3b9c43b175a453c11481350ee508961128daa8ee701242e2915d082e1dcc03e517d8a5a453a88ec463220510e602485c308c6138c1e784170872106c245911c8437086c12381fea23b179488e517b8c223fb26a0c2631a81456e32a915a8da71c9c36948698e4e21a26d2c5db1b49028e2a380a2a2d30d248b442c585b60b128b2c17d22c931b618f8c6c9b37366c6e54be997d2105a336c6550cd943962ec90e49abf19546af512b8bb244aa3a3c3310e8d34861398d20a2e7177c8b950b98bca04ea660c2ef2171052e2a3814a98a70cbc62945a38bba168a264c5d919810536394814c83c7174426483b683c3078c1c981e09c1b088c706509d89f6427281dc049207537ce1788124833306646f94d13809a344a687c04d1a1d36d61288db48817184420551798bc60f12093c183024d1e4e2a48792a2d7173c8b54def8bde37ba85dc5cf2175448e1b69122a1370db484d41618bde05825d8c2ff17611afe28086be97a312545e84ae38b9a2b8a2fbc0510bed2ed617f8bb49ffb0d847fe4c27830e309a65accb50c1545de1f483a8a2830f7c8a087a91fb21ff462c88450786101c1d2517580aa106282bc18920ad45461c283930595348624080bf1a42)))) (q (q (q (ReplayFast.packedGroup 6 0x1a0288ecd9b20a60ac288dc5070d814406289912ea1e7088c6db477f884a082c3bf4dab851236ac33f50df9e26183478850dd98b245da86dc205046e20ba816c5fb074d366e10f82a08e9309446cd416ba08205ac3a4889e9bc70a9c6f18c269fbf0fa40e491771ba636726f1c1a3040a06fc6f14fdb9f5619647d642219dd6195c7734129825208845154ef98d0219e477ac2f919493bce7b986591ee93bc677486591dd53bbe7ca86591f253bb61608f209dbb0b6c8b24ed38caa3f123d3c4410f4d3b462e58ee690530e2c09247898f1220a2234c46908be0e7a766c79d14b731644058a5b074d3b1e11d85a29d8b119c1eb4d69838a35a2761c5cb1f793b060b18e769d7f08dc224808c9d770d8c12f4eb98b963c7a5b2c45116ca21fa75bc59f02e53ad62ed8e2a9d5f12ac88d4ead838a44fa417c1c52202168a37ec82f0df938ae71588429d5300e44e7803e9d4b082c679913e905f2214417851a9c573fc464845338a66106a654c3e119511cc620e873107851cce1e18733192136ae356860a9b1f07143ce87a91ad306441d285a29abf06f417781b8995343cc6e64c8b837206f417781e6985307247ad4bbf838a1a4a5d5c1cb23192abe1f083c2946f0fa444ac1cb21b5210601d889500711fbe1f08d3a8e5f176c6b441c7838e092c349444587c228a20f6c2790561071e1f181cb1b3906ee12881bc82c7170c0f68289038e058c00990dd08620abc3f784e305562abc1c0833d067e08cc1678dcb037606fc75e872f094603d4018807d088211148d2472f8e5e437c1ec841d2332334a3f7c01308620a241d085c302c237bc24e84a1226a40b41ec84a3097603bc2ba839f030a353c01c81bf0e5d1e9e222839e88130f642248cd2879b0f64266816082c7071c0f68289223a1024251849d093e133427184d90a261aec0b1879b079a07140c98797201a3f6442187ef0c223ba46548eb70f4e3b723f7cc291de90f363cd8ed11d9e3b4c35783cd008e3b2430888431756402c41d8841040a10741d1866d0c0a1bcc7ed43cd8b8a363c00381e11c360f340e583e9177d1e6e2ee85d91da5058e75c8ec31b563b047628eaf0f4e0b040e484c91c3221cc006884902c6184475d440983da071c88e82890b8a322c3f78ecb081200348514409838a1cbc0c98ea50f3a1e6c8068c59109e210c30883e91c4e38746af82290812138c71447ef8512177476885d91da6138c51b87f30fde1e7c4279196991707b40e382890b863ae47618d4f1b5644747608e2b1c3200346c78431008e322c75d8611108621046af8ec509c61a8c24e84a107ae44d42a590989d4b0fa47124e2b83920fa48bb87eb0e9a212c0108e159a4218226d5c5dd1d71363e2e28cb09ab70d843234d4b80ea352c03d477385560cf407a41c783da071c15787730946127402285c5000e002c6438ccf82a603d2645c2f90d85321e17b8b5d8a06411a3b9c045051217143b98ebf000e002c71183e916b91dce3b985db15ca46048be4c638fd245da5aec1cb0e5d28ae0c0818500e91dce21d81f88da713f4265424b8e9e1e7210dc3330555071e0f68289038e086c3698ebf1d9a3bb412581c503261e5c8068fd9108618446548ed88da73b2c251849d099a0a2475e81c507be064c5b391788cdf3f642d145b182ee1b4a1dfc60d1b490b960ad80f48437128c24e849f0ae61334144851d0a5a086c1728ecd1de60efc0e281930f2e40347ec88430b46183c11b91191db10efe6ad85e123423bc2172c4a3093a133424f852d04360a24881824b08920b941e387f5201a4052172d10308923b541ef83bf0fee211430787731d91086e75f8ec71b4a183c3b98eba838f07b414481c71d7e3b3477785b11dda092c0e290df032610743cd900d109e210c6af866f0c1a184477886ad1de63b64172804704522eb410d82ed0b7201ea2d8cd5b1d9a0a2402482251de6092c0e28193201a210c30787731db1071e0f682890b62071c8ae8eca838f3ae47618ec10bc6071c1ef917d0c223aec88c823723160ea22d8d103049628aa123c24705610b962e18ef68497176c2ee8ecc83db07b412584a3190e21f400984a30b8a0b94512849d15ca2d7426684e318c63b9c2e184ab1d4a176435783e90b622112172c01300920b92643c4a310fa128c643849d093e1334297919b0946127424f852f099a12ac57291b4990f3bbc2558ea898c73be42558eac98af0d6c1584b6187c233ba5aece150956389a557c381071a0e2c16781e70375092e022824a8863170c218424b849607b400982e48863136484a849c849746540f6824b08622b945574a3982e633e2218ca39093a12d425091af2362148c2184aafa3022aba51cc87d093228e2557c5c118b20ea41ef8ee2947301140a98143027e03cc1af8a388c2f106c8988cce8497092c30b84a08b3b16742cf84ca8c5716a42d784ca8c2f07b46c784cd15ca3acc06b91b48c2b170c31f86130dd5092e6c781ed1d7a18ac8c483a10b8a170c5728c87093a152c8d385af0b3e1414284846f049642dc51280d316ba2abc7fe81350c7e185430b807c96bb170c0b9909b16b30da43234aaf808a462409e81590e122d647598b5d16c2318c6458c571fbe2aba645c3bd09a61cbc0e58e2898c7035c7544aaf955e322c8da8c8d022e1b347154b5998c6317c62d8b59077a) (ReplayFast.packedGroup 6 0x9fc13c8a4f14a207ac0988a54822705d417887ab02aa044c012803103da1d7411387ab022607a40a9815503a62db45a0817505e207b4019802501da03ac090815702ee16e45a98b4b076605142478743016e03420e9c5cf1aad044e0e987ab01da03ac06d85970b220de41ba817d02ee282c50a8a190cd2044c0c682990f9e209c25641138f5603ac0bb817d1416074c50c80ed142a19a4452815502a6036c11381e903c600ac8498113140e14a613e823483c716441bc837502fa05dc50281e3140e063c6c286fe83c705dc0be8a0505e2089c0f48235070a09d41408a170c02283c01691ea83a71eac075815502a60bc411381e902fa05dc0f18529140e074c01b802d0c3e44cc11a875d870a47aa0e9c17d02ee078c2948a070f5603b450a80eb02aa054c11381e9141e1d74628861f0056074c48a804b10c6188c5048a611421187e30f81a28ebb08d4140827d142e1804502452983c60bc4089835b026304c48f24113840a05f43d580ed02ee03ac50588a502aa0bc4113817b02ea0ad450681eb141247644318a17140a06740c78d6d0c02283c01689150266012c6a680890eba1dc408984cd0935078e3d580ed01d605540ab815305e2089c0f4817502ee00c40198e09033a2d040f681e302622d2c5a941e382ea0bc40f680330062009409082270766123c1cf81e3028a0d6c8f541e38a5645c429481e321692d2e0bb813100a60acc69c90b516d507b61b181ec968300cc018802502a607a40bb8b5d009634b45a08b4b0c022d4285ac48f088d382613f861f1aae08d25b6c27f04692dae5b583a316d904ce099800696bb05dc0758b5d122a0d0413f806d006242d411a491582fa05dc4528006876708140bb8031006606741d98d391c1224541d18911000d245648a80069c13243c0034b699192001a5a9cb6903d62d4a69ccd39041636225b6cb6d03d62d5a5b5cb5503d62daa6c2c88b0f960a626abc03101d6068a5d6c5d503412d76482800694c7418412f4a618746355c11d8da69497063c6c24885831e353411d8d7e8faf01b45be47d383d62942113cdb900a2089a186c0d104f21912185c03905de335a113c7d306ca47746dc837506e2162c0bd817502fa0c345d68203040209d411382b105de292c097888513b6279c01c8009213627a436e830b0e221f5c44f4a4b86ca05ec0bc817d13a2221604d8884861b1f4c8ee817b02f205f409689d10fa60d946dc830d04522f3c442cb7d0b4205ca186cdb90fa60d948ee818b02f605e40ba81ff14c22214096830d05620bcc1778a4b147a180c5218029000d22168ee817b02f205f44424a6182f605e40be8279110b04b44e847d3a3ba36e40bd817d02ee274c3e991e902f647740bc8177147636e40c585b905e60bbc526817b02ee29840be89d302f228ec3018a570052424a3e9c7d302fa47740bb817b13a605d46dc8179147647b410191e705e60bbc526817702f629842ff863714bd1f9e26080f88fa705f48ee817702f6274c0ba8db902f228ec8f68a5514ca08048f382f305da0bbc5308a53149a1f4c8f7817702f60bcc1768a6316ba1b3486a8e088fa705ec0bb8a550b220dd41b886c523e2298c3f387d3110947c60bd817723df186c2ff8a5ea3db0d8c1ad8202a3bb36e48ee836306b6014410151dda3ba36e28f5c2cb059e17b40dc51e984fe09e40ff51e78406080413c83410561479683082caa3bb01448308df88f570bc484587aa9a5b12548ee41d983b206823d5c7ab0939335e1a082b104fa09fc01c4b5d82f605dc6968a528f9b0bc45ae42df85e2411a0d6c1c50bba0f7c87a8cd7078628a423d87f50ffe403441d90290326182c0d681ab064e0b7c33380e1052e1f34133c85d04cd0d561aa8168a3c707241f1814898af0bb462b51e18c9e33928efc74f18b2008c1d4811510d7128c07c47b98a9615dc1cf42558386064c3dc84a881df03bc092424784aa091a30bc86b0c2d40960e790248fb70c7c17087daa3bb0a1c06850258432090c81251db893a17448e051d986c609ec15851d78a161aea30bc4fd0c2d47562a584fd0ae60e7a8e9c679067e0aa28e0d1c1076d35266a4867ea3a3109420651cf86be0c6a8e6c3650599472e33d86790d520cf417680f10551472618d835f027d471e0028153027d47162be86f0a387176c1e251c187721ddc24f51bf8aee12824b5c96712d60ef44b74df1876e0ed427e8df0a37b04f42bc8142a37706247bf5061831241821d2c1c31fa20e940d550eb854e43aa883c5dd220d44ae0a98d4a82c7015c0b1508d8bb24232434c56b10d143d62ed90f4a10706248414d138caa44aa3a3c7290e8d33a62ee8ce8837717a40dd4a258312289234ac0090d2932de0298cb68a67014c299430d80a20c320ccc199001e344a6b1c183030203d46b151b999fa02fa8dbc153027946d617b82aaa36314a420d51ad84a217a40dc5017a02e19028d3c18b0275469638086ea9bef0fa40e58df6a20f071488350a588c64292094c047025146860268200a33715ec3555199831621c28cbc7010c59465611187010c4d46366c787338ffa316439947d38fa60c2a8c5c4fd0d5145f673e91031edd0e6e1ef839b1b1d35a68148d68a2cb1c04312430d844e0c34100515d8506034a7a2c6110c1a3d1288dc67b1c06446a8a7c03f00760a0c0ef51318e02)) (q (ReplayFast.packedGroup 6 0x15740ae429785fa09f40f24249801219f2113c2fb0d4d079e1ef90c483a710947fa41b1a1da04920cec573093d05d63608ca5232104de0de800b03cd03be28480ee825743dc1fc411389fa15541cf40cb97661c8a049c6e50e45024616c8296811f120c22385590c4d00b620285390fc600ae418851a805300a4015802d06ca0bc4098809680d315e4250402d80560024034817902fa05dc4f588e5012200b2039c3bd08ad00b60bb817900d200a4015800915da05f44f5803115ce01cc5788175005a0b4457c869b0c062bda039c17902ee23940be809313d500b6034817902ee00a40be89eb00622b9c0158aed00fe0bc42cc83710b1605d416886832082226c40d8457077a06c4579402b805201a40bc817d02ee032c01589eb15da00c46968ae70c022bd2015c02906ca05cc6cc8583011e15e41788131213601a411381e902f205f4016802b006200dc8b389fd13f227fc4fa89f1000e0ef409b80531bf627cc322840503d627dc30e89ee805b00a41b281730af2168417881312136032c03482270b220dc42c5817902fa01cc08989f5140627fc0168007026e27cc36e8711112e20c428c4113804a00cc0688b7d04f22c1c0038b1303d604dc59540739b320d940b98583011e16840658069044e05e40be807313da2c0c58080d1077a09e46ac819d15f501ce1ec802906ca05cc2d082f10262032c034822702f205f430081131a5a01cc01e4113940200940688b7d000e09e45878137163607ac59740cb8196362c065802900d205e40be817713d62bb4472803115ce18043018af515ee18c42878db2819700a4034817902fa05dc089812b004a032c576811302f205dc034802902fa04ac01280cb15e600c457382f10363180c57b869f194904ae4f58d9913f9044e0148069044e07a40bc817d02ee133404781130002002c016802b004a27ac4fa89f900ea0d941de916f1ab206744f84113822601a4095419d846e08ec6d681758bd243ea095c17902ee239485141138052032e17883650262428a047c02905e201a400683d107ae37bc1ec85eb239a2bb2014c17b00d205e40bb8a3b011e0d941138d991492426c0b985a10b06044c022817d13a2032c52381e90052298c520402982f605e4463817d13a2001c830800d0052290c1de8d59047636b2089c17902f605f44e88d2d061902862e781a0811f01a40bc817b02ee28ec0be89d1011e0024463800680e7002c16540698532044c113817b02fa0c2c1d981d3031205d419b806900e60de4050800680e704ac034817507160ecc089836500e504ae0348175066e074c1d9830b0532044c113817b02fa06c41bc808f0b2d01a60ba8337071a0c2c1d982990226089c0f4817b00d2459c095859680d30a640348ea882eb0c2c1d9829900d2044c1b2822702f605d4096812b049210540ce82b0882b0d941c982ef0829092608981d307660d940ba824905de3422124c2b103aa09248f541d38c3e044c1b282ca833b06740e9827904ee00e230fc3b306160a640348113044e0e4c1778ea9025a00e404d808f02f6165e0ce81d383a6001a20ac1730b42034401c43b386160a64034811306ca089c0f4817b02fa002c00481730b4204b416583931d7603441bcc9d713aa07ac4ed430b82ea089c0f4811306ca01a414c834106160b2c0058cd686eb170c312430b8726330411a429982260d9417882cb025641820f6c48d088d01ce04d91ea80d3044c1b2806905e201cc098c189059501ce089836500e63fa40b94073822601a42cf85790afe37cc076849a80d301cc0bd817d00d2031402188a1000d01a6089836502ea04c4065806902b20ac2034c227022604c4096806900da01cc0bd819d000e3f4c0e9c8cd03d6233a0cec8d5000d04c6039811306ca089c0f4817b02ea05f4185803913aa459c4eb81eb025a276a039c00b22a2044c1b2800902a605cc2cf8df302b204b42c185791b32426c005822703d216441b8858b02f605f475d908505da0bbc09889e713c2276c4f489d70dba07ac38889d5112e01cc41889df080a146a098c00d02f601b40378029033a10540f6813115322a6c54f8aa103a62a5a0f6c17b151a2a1c5458a851506074e20283bd1bf504c60bd81eb157629bc5528abf157a063c0e94113844e07a40bd817502fa05dc08989d30262056403680c50196293c0f6800b1d7629440f58a5518ae009c0bb817b14a6293c526819d110907b60bd811302ee04c40228b68826305f40bb817b0226274c4648131198207b4527827f0b720de40bd8177022604c4660817d13a607b4527827f02ea0d04158836714ca16e452a88c9004e04cc52e86dd0de237920f6c17d02ee05ec08989d31192089c0f481ed004e424c52a83750fa507b61028131044e33040be817702f6044c4e98175033a068419e85c303da1b5c52881eb14aa45442dc413182fa05dc0bd811313a6232411381e90262078c5278299066e0cf452a8a5303d629441ba8a4b14990dd6013837522cd0a66089817702f604c40be89d311920ecc2dc909305de00a414c8a568767089c089817702f607a409881e3149e05f44e988c902ea29540f58a5103da0bbc1bcc29914ae00a44e78375826642aa14cc17702f629340be89d307b2180401f8a5f001234b20f1c3410469074e1de8d90826305f40bb817b0226274c11383850726) (ReplayFast.packedGroup 6 0xac603582b086e301ac2e183d70aea44d424e84311db508ae1f6842f082e0ed4000906483e7013c8a9418580e244ea0c1c22b050a2eb20c0c5d90dc105fe38a85e50c8d05061938c9e81bb17ac351406b83e601ac1b88d6480fb138c85b406b8a3216b42db807d088e01ac6e7407d9b9e03741cc807c81bb050403e852d22e901f60c18141030a06040bf80dd00fa34d20bfc17f0302102a0c1c14102fe06040c1840b80a21b420c1cd7301ba102c2cb80ff0305165e2128dd68817165c20541838302060c522818503062a1402c89de8b2f06140bf81810b2e2bbc02c8a108b2f06140bf818100be01744f5458b8b96465a28dc04f20ed102e0c2817f03022d34574805b140d0e562289124871f10946734387a03e35aa0f9c0d71ae505060a085191bad05060a0805103e606140c080771a6907ce0a0805103e6373c1ca818502fe06041c38183084a146c1c782cf0816291452c89df00b22a140fb858b01022a62205cd7301fe06140bf84250a36343c028840303e635cc2d281810b6e28445778059169a07dc5aa858b081611bc08184e316e1162e0c2817f1a1e354a1c7cdcf084a0e3a28dc395070e0b2c1c7cd7302fe060c1c78b6301fe2ad21c7cd7302fe060c085810114b105061c783870636373c6f38dbb0c1e146c0a085130302060c28c806b1bae34d407a84250a77128c7fa451b9b9e14ec6ee838f0b660e542d682ad09963594255851b0a3201ac6eb84251a6914ee6b981810306035c6b284c101e914660bf81810a31146e0c0818318e62ccc0718ace8a3314bc029813e898f14ec0b244c38f3a3f42050c223014110468068692881f070c0c9440d8ff621cc264440b810202145b7406b808a06140c08a2b00d601da1ccc05308210dc60c08183097e03d2169c4350ef508f62ec8cde81bb03741b881ef8bd23fea0cbc61103e103766d18d73072a0e1c16581ef047a0dc426180dd00020e540c283990306065c0d181bf03ca00ec1ec8dd10292378211ec371030e21c20f7c5cf06e1065e0f78001030a060c0cb80390b6616dc1ff81831ba2345c6b283e30392325a0f7c0010b6606142db8183235e065c01c83ff1ba2345c1f181c9168a289a06ecda3098637440f780dd0012130c2d985a5072a16dc1cc8387081617940f283ff0d820b4c2738de11ae6134c1608ba9192a180c65341ef81ba06140bf80ad015e18ec20540dd81ba35742638db1047608140bf8181047a35ec0f7423d81ba35742638db10476130c6fe85e3070e45bc1b887b30fee3f640d784a9037e08f400a90ee847b06140bf818300820f641e28d790212044452840dd86e2130c1c3916f0b4a16dc23784c701ba354a0f9c17f030204f206ec205030a05fc0c180dd08a236bc11d81f31412275c07f8d7683e718446b587b7101608ec228817f0302020c57581f3081a107402d91171a7d07ce289817f030204fa06ec611040a05fc0c080dd0a3207cc0c1817f10b2081420e911700b634bc69f8d6b04761ecc3fb8fd907222e8c25441f382fe060458a808115e103763088205030a05fc0c08183143e284c4f089f9047608f46d7851b083a151c88b8d2f0b9e10942ed8da9076a0f641e187f90f6a20240f9840f01ba03fc191856702cd146e0bf81810a3335ec65744c7898616942db846f070e45bc1b88dc51b7e35442638dbf08a206140c189e102fe284c07f8d70898f146422885a502fe06041c3808115e208c4698805b16de188c30e8b750c8a190c2638b728a3311441188185143e060458a85a5070e34c402d8c410c46187462486450c86311c263c3310a9217948b0872310b61b148a144c386e210562f38ffa882305fc0c0838f070e1b4467c440b9ff60dc21e8d00303e10f2611d882e86e30dc41cc838f046a011488b437186e20e641c782350886373a1b8c371079201540bf8181027e0f24208883e87930dc41d085b70b5a0f221d9c3e10bc61fc21b8c371071e0e6403585ad0b6e0e842238235030e43221bcc01f13c50dc6000817f03021b44000817f03020e3c1c38cf883f708ec254406b846201ac0fd841d08760dc20fdc62103f60c360c4907e83f716b42db83a10806111c30e86230c4208a41188205083a0e1c0fd916f076611241868d811b0645146a7430d840a0e541c78399070e0de41e88d9f061a34521e8c611195e102c1818805028240347f88513032a06441d383ab07a217ec80243d189460a2433086811bb90ece1d085b30b6e190c2f383f92212130c1d9861107a207cc18181410a26105467343d18f6e31641e844c39b02360c6a791471b2507ee2d685b70742100c223806b045208c4102841d030a05fc0fd9031016602bc11b8011098636046c18d0d1b2635bc30881f107c21ecc3fb8fd922f2043c67844c38302060c1d9861103e21edc3d88c59201a0eac0ca81910946038407a8d630386341a0fdc41d0b6e16b41d08403088e08c4114806b040a112423584c3046e07ec6c183790765130e2358449083a06140bf80ad0012130c6c08d831a1a364c30885e307c23802261c449083a0ecc2058415900a3fc41e8cd1b074d0ece1ca838f07320e1c68a8d9f209643f21bcc3a1040a0de21b8c3a1040a365c1b88379a1d206140c1884086e3365c1b8818920aa347c6fe83e111290dc668f8d971b620c361f490fc8617130c263839e8533))) (q (q (ReplayFast.packedGroup 6 0xe2c1c98383128608d4036805700e2272c18d81670ce2351a048c31f0121059e3e9894b0b8e000c1e9865d006617143408625092a0ff41cc807f02ce1b742bc8915064a1d1c4b3896b12111d1e0718efa864b171c00183d311e623dc4844167894215fc0b388ff0e8e23c447e832511c9272e01985c50e02189424a83990a4a1c6c375494385f20bf446386b90fa6171c00183d31296250c49289671387007c4b24971831225c24a1c943125626ce4cd89ab9cca0f7c733499b87c60fa47d84991830e391c1f18f6c928706240c38965003e250c4bbc18f185125960c4896512e307147284965830e391a3e9c03309261f4c1ff494b8b8a40424a3c927003e25f23a3c0e30e8d2426484893f003e399a49fc927021224ca48ac915130a041448b4915820e042448549099ea60fa471f48f791e623ec1de88f691f3039c07188f891ff25c4484832512c9059e4c5897711c2270c48e899111fe14f41a881050646038c0b348c78d72000c17e82ff007200fc24988c7122a12f41fc49158066000c01f803909261f4e3e9839891ab15ec2be8646919b00cc1cc87d307f1231e35c803305fe000c17e803f0072124c44fc19d073120c646581a9119d15661c585590916142c1cc82f323ae1c2438b86ab0c3215ec31f47fb97aa14fc5e347ed8312061c3fd47b38ada15c44df466f83120b42254c24f0952149c25044a9895220c43f68003000a061c2b9857f016e08dc7b988c7060607d433787b283cf00140c5835d03cd12a60c4818b0b8e12a42b9857f0afa227c31f827b04be0d74463c0050289227e254857d100f171c32344a98952171c00183d71f7d12a646388071dd212a425048078316062400285c70ae615fc2be863f04f6097c1ae81448953114411b855f10621fb40c485130aee15e48179013135a244c1a58807101a1c9c82082d120463f6439f889f1302022c2548edd1ad5231e2e386470afa46fa44dc4b50939225627e900e910f26141de897c910b09dc12f485b8b8e455c37548598066000c2e383d5215a15ec420c45d073120c60c58faa8fdb062c3088faa833b067424e47d38006171c26f8ec48fa3137c1cc47878a0a3fda3c2c23b1a411bf607480e7118d16a64e589b30cce25da2adc5c5030e0abc17b91d28aab24dc49c85fd125514d613e907a829f0ce418d40338b5215542e28553029e00cc316414f8b52152c0028557028500ce2d485570aaa154c2a580330a6a171419a87d30c4a1f3c36286eb00ae156c31a814f11ee23fc47a84050ac60cac37e414f8ab616a42aa8553006614d4194814f0f0a1e1c409888f0f26268c4d5840508e610aa2adc5a90aae15542a580330a6a270c47e832b17c900ce3f685a90a96155c3e880330aae23b42a9854b0b8a156a417c2931cf1156e2ad862c900b061c0c5827d100920460c3818b100b0cd411a407b85f6001403d807704fa00c483d47fb85f6077a3f8c0e702391fb62aa854f093d1f4e002818b23911f4600281428bf3158c22ac473080a11522d4c521093d156e002818b066a04fc8e7803312d225dc19885350d8a0c446298793127e223c3e7878700ae053a019c8870065056e002818b06664722019c15b0066171431644b9934a24444ab8d0100fe020406888b485cb0dfc3c3881482b7153c2fc414780b2016c4a24033828e1c140194147867612e40c3818b055e36841c982f705ca08d2061c01d018500ce25c9039028e00cc2ad854d11f900ce0c3833b0972171433c82f90552036c32e87d10a6a00141dc87cf02b601dc07a88f911ea00cc2d488f2828f061c19d84b90b8a19e417c82a901b619743e88535000a051c07a87d3138626cc2a6908113461f3c03b8033133616a627883a30eda12bc4128810806716a42d3803308011f3e2e2818703161f3a3e9c7470fa30cec0c58057030e08d4140839305561c142e288870c491f3e3128281046900b62b18473005917e60c39007206e0aba25cc187097212ec15744dd830e1f4206ec0030b8a06240c385c70b4e167c84a894701ba140427f850309ba252c1e98943119a0b4423589410f9e187c01d828303be0e0c17a817316f624fc33f89050cce039c0828efc81bb17142e38003212a44840c4818712920f5428583f50a1a252c0f088cd12421f4c06e86a912821a2c08485ff0bf23d54720912d1e61037600185c707aa142c176818905a20b2c1b380dc8fa7061c0c481e1124223344a589470b8a24fc33f80f90cce039c3b881cb1e111f3e0c4818703c2180c49047b98392342a3d8c27301811eae1c6839305591e9e25f806a8f031fcc3cf87ed0f6a000475247778bde37bc89a85750731079e09f83370635075e2ed81e683ab07540eb82b08ee3391c3b0ce6b052638c23afc57b076a120c3a1406b80d612723aec5e3204e12a23a4c48509224452035c06b2381091e03582468e8701ac6f8430b80d60c2a089c06b0225185e03586168e6b01ac8ed470380d61ee236ec06b23a91b5e0358c568cfb01ac88e466180d61e9a31dc06b0e9111a60358468844b01ac112422d80d608b2117c06b045d18860358e0c8c3f01ac85845fb80d61dda2dbc06b19a116ce0358d3c8b5b01ac5f445a580d61cd2017c06b005d166603587028b2f01ac3c0452580d6149218bc06b062d14660358760881701ac3af439f80d642621ccc06b073d) (ReplayFast.packedGroup 6 0x27862ef85c088b7116c6f449df8b820f8c3fe91c28c2f14bc029861693b743048e149d78a0603d24eac0850041185e30b849e82a3054402c914a93a73fec11a49d18e2a1902039c47500e51c960bd854301ca1c92049c57d0125273e1b58722939718948998628932313fc1cc437d86b60ac21bdc33905610dde1bb837b06fa428408e4977898212724b8c56f08ea20f24a5c4f1074641a24a1c6710d8524fe30985c886970d2c0b44909820a0b7408d48f385fe143c82345538aa623362458398830b123c0c24107919a041c53c811114d9041e0828107175123365a48a4d02122d0a23dc47b0c9501ce2b4807291431a646be409386c2024a3d8c4810f611fc617187f090d7041c08d483189c212823e9c6c303c2079413e8c268e6b0ccc38fc35d05611c5e21290f48b4b094410185e903760d6c2d2463b80a218ea374cc8701e9102e0c983a9051221aa169cbdf0b9a44e420582d28d9712c41cc46b7897a1cd22acc1890ab21a0e2728e508ab3234c48a8e3a88ef142c1d6c485073101ae4b280398fa611dc450402d805a0eb44b2803900d600cc00185c705fa0bcc17f803f0a16475c1cc871f09c21aaa272ce3b058239b2200c83111a50fe644e87911a010cae2bf806880730eb417f82fd0656000c01c8493007d0eb637f802c86572594016c06b065600b435d416b8afa18fa016c02d05fa000c17982ff0a02142c01f816a865700b417c82fd124a0bfc465806b0006061c0c582f305ae0e2c1c986b7075a0cac2448485090e120c2388039114e24ac49b88c30ee213e4139823501b6015c88543ad8d6e0bf40198003000a062c17f838b07061004341803f09260e641d687170aee161485443ad8d6e00cc20082ff00060bf4341803f09260e6449782f9124a232c179892700d600142e3893d0d5613942bf857307f2240c20d8935020a3d2c202892d0ab20eb449d86eb01f224c436580e71dfd1a0e20086b7005a0bf401982f305fe05ac34c86830d7313841cc4683892a429a200c2fd0d6e00b401980030b8a171c17982ff007205ac34c90a7058615fc1cc848d09220ed41e989ab12550b0e4538003007224bc4658927000a240c05781050106385a0b5c8cb127e38ea016c2fd05fe232c0bd82f9124a0bcc49382d707160e0c0b588cd125e100434186b90926122c24888a7125a24dc139872d214e1a64499893f09de00b44948349063e0b0a016c18b06361ba4362802d12691ae646588cd000617142e383d31256006c453848f076a266a200c40100d61aea0b5c40100d61aec17f82f305fa100401983990abe005c465892707261a0c35c84e50d3215fc1ff893d120624ac1a981050036229c069807f02d51ae601983990b8e46fc355432b80660e642e3839f23360caa200c01705fa0bfc46580030b8a171c17985010a16141c49583d5076e0f8c484432b9196249c0198399073e160c2bd893d122a24cc3478f4e80d700cc17e82ff0d7201ac19588cb0802158c466c489090a231e45386b5803624aa200c2fd05fe0cac465840100d6231c35a86b900660bcc479839908e21224466848509f224aa479c8cb124e160c2bd891512661a3c72048cd86560bf445382f9124a0bfc465806b0b8a061c0c582d707160e4c2438483126e09cc46182350c4a015c338910b01ce24c2461c5c50c511f9e0c481870fcd219e0c481870dfe1f9e71a81c51c6d100603586b9080200cc2b1c24f0731100646382ff05fa1ae403585630912121420087d312c9158e01985c5119624f41cf8489090a117424188a712560ed44a1406b8d6a171417e82f9070601ac2af832b125e15bc2b48563127a24cc49a87230dc6126434046ff8312061c0b34477803a235a035c06b080110b60e48f0088030bfc17e88cb0657231c138c189030e25940b3c1cb185101ae0b388c70d7219740c3818b05fa0be417f82d707160e4c4798271124a24bc453847700d608d4490832704d61004496805d085a19c4195442d924a00cc07c893102ba13d4073853f11ce349443344018066000c2e3848b073210041ff83ad07ae24c42fd857f0afa13d449a8903127a14dc2d8406b85fa09c44978167114e11dc47988c70d721714216806b125910b602b82fd114e0be449282f3124e05ec46386b90cba00140c582d707160e0c20e8079065619c4380861b12620c6c49b84f50a7e24a4396827312e10cae20e85c50c4a0cac49d42718fce23cc0b388c70d7219742e2800505f20bcc16b838b07260e0c00c88af115a22dc4668057129622d403c847304e219c4461862506570cac2a284910dfe100444683a1102610b2138c8ad02f617140c5868111721c0430d84f50a7e0c6c45f88b10e5a09c44b8c3491fc5252e2e2806b891610041d6806a919b22b40c48187031608d44bb88a88fcf23cc17c82ff0fce231c35c82fd05f223343388965124a24c40738e30919b171434084bd119a122c248862491e7252c2e3800307a6059c46382fd11e60c944538943803626aa47fc1c51ca60f7c72a48fd838a38ba47bce4b07be3922479c8c7030e0bf449587d312e2391a478c92f12560ef449947d38032007c459416785f20bfc3f388c70d72000c2e382fd05fe1f4c1e9894b02ce235c19288ca8e8f15f437543259322266c4b841678b8e000c35c88c70fa60f4c35a818703160bf417c82f305fe)) (q (ReplayFast.packedGroup 6 0xcb4190811d163a316c06d8299026a015c6358241880a10aa00cc24118d22a9c6158c6f17ee319c63284f502f60b9c13283570e4e11cc2b7853f211e1f8c2cd87e5106e20f440790d70642206c44e87110cb200645118bd107fa015c03f842b08aa101c27988468033099400c90d284831924120845706ee09a430243779816286c6068bed1812301c27a80e700320214239856f0a7e0dda302c327031e1da435d8e4d1c96181442a87fd217e33ba35dc17b05c2007400c86bb09ea28cc50e8a2f145a129c393835708e615bc3f247699c9207247ae445797a20ff402b807f08ae09a414a445782f60b846058c0d17da302460384f501ce1c9c1ab84730ade14fc41a908f0fc620dc41e826f101e206c44e81190856115c38884070e0b45cc3fe8436852b0b84193818f042e1f0c3df87c10f961c1466480e705291c160bd87270ede0d5c61e8c39187613d429f84730ade20f2120c2e1152e2a0c5658ac3158209941ab8327031e1c9c38289dd17a20ff402b807f042e1eec83587c50fba1ee4120470588e60994170817d010a01748dc850c87d70b84193818f07d51aee170801901ce28cc50e8a1b0e4e0d5c193818f20bd181e47e8e2c8b230b845698a8515320d5c286458f8bca2ccc1c98ca509390846393835704210fae0738d1d0fe1083e327820e86f31c9c831420f8bca0bfc5998b2f02562cac33985d70b86192431886190c3618bc31985e70bd20ec40cf858f0a0216441078bd917222e745c28bd504c60c9c4348ba705e605d2107c2ff1666164458086730d5a083c5cc8b8d14e62f0c5c08bcb178e0b8c073826308ea0c9c3938357163621a41088543174a09bc57f82f30ed20d145a3828b86ca0ac2107c4790a7e0a2c1078bdd170e2e4c5cf8bcd0e4e0d5c2b78378841f14fc23c83eb041e0ef45c18bd3171e2e6c193826305c62c6a107c3a31eee3f3c7cb8ded0c0e215c3cf9029041d0fae2b4856b17a5083e29f83a308f22c3c41b81911006064c193820f07d60af4674428b8a7e0e8c23c8a6b14ea299c53d8a6914f215bc13183270e4e0d5c1de88350fca3ddc412828b051a12ba2c8c17b14ea29dc5398a7907460ef46f5458f85fe2ccc58086730d821aec878838b05ae19743828399168211e42c787fb02ee05ec2c88a4d14da29dc53d857f07462be453c458f8e4e163c5ec8ba114f60e8c0738a6f07c637b23fdc4790abe2c043fd853f12962c3c06d805702ba2bf407380e914791fee2af8b1517b22e445ce8b85064e098c3fd87e4960313c427c8a768ff714fc5808ba70ae621a43fd4b418abe2c545e28b99171a29cc5e18b81174a2f2c278817b08ea098c19388690e4e1f945e38573160104ae2f28b330a1618642f3812a965f179433985c3050a186c2f48b2e96572cac30c8bb69657179417f8a7116662eec27a817b0ce614fc318861b0c5e18cc5954b338ce240f2339c2f90ce61af217fc50f05fe1b02597c2fd034a077a595cb7f17722f045c58b9714e215bc239872706ae0de613182e306f12c6e39383570ad61f9258acb8906a60d3c5ca428f88f213c429f894b051e1f92589c327031e348a587c53f09e220dc409876c94633d741ef8f5e86f30c9c3f2401d803a0de4518401d803a00645624a21808230f45c88a9d186a2d5c510801d020a38fc1ef8e3c960f2f640d48ca296032c0429c853f17ad2c065e4853717892bee00f811c95f315ac39383530d1e37d48474af785f219cc1554af58afa4692578c4e1222a2bbe2468398885f10bc1cc4aed87be34ea575c3df12552ba62e591308d7f330c85c88710d7e410a21bc5df086d08ae22c822a852f0a9c61390eb052e19fa35fc5c50b861afc8c94ae782a603ca567c3a9218233ba55fc4a1093e2af626f84b7073105461358150957742942f38001079e154c20b4aa58b7a4312550c3df218d2a7e38e86ec951b170c33f4a6f89ea458a532c38307160c6a531c2c119b929861ef91c294bf0f7c4f88ede94bb160c055919e94b315fc6b048418a4e20c2233c4671081285e2448a1694af1cd41b4813c836f17b40e882c7036d29562e79103087608c481d846507fa18a2529c5af20cd1d4e2f584e3094212741eb91350aea152c84a839886130c7c63687d506111436134832706fd111e28685090b5e169c15984468df71bec3a984ac94a30d742d946d786661b5a527c57509060e62525c21905620d841b58202948f15ec3a14a458a0e462a521c381071a097a4f0c65513c128ee2f289d0945711441e14a278af60c2a50fc49f093a147450cc4db0731285e04f91a8942b176432a86af2055065e105819693ab0bb41668381055508064ea81aa8143014411180a1040207fc0d28e0504ee1cd2509ce05048e07fa508c3e3175e3462125c24b0041283e16984350a3528362fb90db2219282e2dd842519f50c2e1da83b709060c2a504c0f905da1dce3b980f8940f32b40c94a03827e35840a14a01808a054c4418ff91ac204fa4ffd0dd1b1d27f60a9887d144a1ba24fcc643139e066a4fbc9f30b811cf6228873c93eb0fa40e581932252182a4f9c7fd18b20f144f8c4cd21960ea229dc49d0a2614ea4f7c45121e927b61c68393055527ae0e584d68e63211475a87f70e61185e2978617094127a686884c886e30dc425049e7897e403a4edc3df13b632424f1c4c1201d) (ReplayFast.packedGroup 6 0x6ce0a99074822b1d2c8068ff10046045420541a99cf2035c73d40a58316014418c910d000e051405283691b29067e23f87e281c70b8c19480e30f06205209bc13703bd05360be817913f503a633480e9029905061498f4c8257193c158411d867e2bda08dc5010939006600c80f781ee464407b802d1286127207bc02d006614044a1889e80e7038c072896c8083045446382c280530a140ef4019927e170c2f2867316662cbc095820f0b1e18c430c861b0c5e18cc2f385e90762067c00c802902f60b9c27c801f00e6010407b8bf917fe2ff45fd84790a7e083427980570efa207408e8265160903de3398b330282007c27c82e702f603dc08d872706ae06a46088c1708f215bc0d987e5106e0ca418f881316163014695813500ae090460f41b386ae1c9c29c8547183e2c2c09a8c05025e1f6c5a7878b010e34020d4c72709f205ec21590ff0efa0dfc194831f0366303c5848c0108ea06a427941b381ce0e8c29f8a6f05223c1a08dcc1518420e8c0738f0f038a3c1a07bc4f902f62ccc33982ff01b603dc08e87750ef209bc3be88231006046c60a8c1b18420e8c29f876b095e0ef432e90591849046e108831f023606cc6008c0308f214fc27941b38e4e06cc60784790a7e20d42b28135183106ce23a84f30a7e06a629b81351825046e6088c17180a11e42798539026a307a020c0730ce62ccc0a0801f09f20b9c0bd811b031e0c9c51888f7035201040e68211036609bc06d811c839b2ccc5838ce305e6329435e8ced0e0e0ef4158835b03fa32e40f58f6483670c9c0bd872706ae08448b6826f20d6047410b821301c6015c0f58d2b165a2c9c19c82f306f9046e00f84f905ce05ec599867305fe07346398c8918f611e439383570ade08fc0d984f30fca1df4196832102362c8c630828f025a2d7c64141b38a72151c6428b23026a34ac6308057064207ac0d9423f8e4e05ec06d80f7023a43fc137837f106a0c8429c8c61026a32120e6c01f09f20b9c0bd8b330ce60bfc11f87750ef209bc3be880f1046200c0e680db01ee0a54108832105320a2c63842998e4e11e429f84f3106a317c2b2813518fd0a5663c8c81074614fc3b584af077a197482c8c8c839b0a5463c876d00be073214ac211065a0c840e6876d18e22c7c145cc5d08ea13cc09a853718ed08fe00f84f905ce05ec5998673103a047406d81cd047e3204638872708f22c3c147856b18f908fe27c811b02f62ccc339823f068a0a3c14a820d18ea04244358c5516b60bcc145429588ea31e464683a30ad20ef46f68b0e851f140421c420d88ea083211fc475163e2c94106c7270ade2c3a0e6c0571a562c845928b1f06ae1c9c29f83a308f215bc2798835106e1f943e38801102608343b5842908a208fa039c6731666050400f84f905ce05ec03981cd186630c46168c2f0e4e11e429f856f106a2c3c137805700be0474588826581b634aa0e6c01f09f20b9c0bd8b33031e0c9c47b80411886313c62284790e4e15bc0e6811d01b6038c58b83450aba057402b82170f8641ac4b887dd0a720d346268135186d073639390ff04de143441a834d0a72151c61b8c4d026a2c5a020c2ff00820c9c0c7842b0eea41ac22b821680e713e40bd80728283007c27c817b04d20994039cbf317de2fc45f58bf5085611e429f877d09e500a617f802904d2099453e4029966619cc17f8029153a2a445518a9914fa2a6c27882e10e4e11e41d1853f0ade2c4c0a08b0f06a60d3402f8a93152a290417985b880532ccc33982ff00520a3c68881cd031e2a140398a88839b2ab40e68aa8851f1da41f488f6839b11e41d18769028201cc0c78ab115561c9c2b78b0f00ae017406a89d880e714fc23c84f114fe2a3c54382e10e4e0d5c2b7828f05221f92014cb330ce60bfc020802914fe2a145448a8f150e0b8423c84f1074614fc39383570ade050458787e500ae0ca418f80d1147e2a04004909280532ccc33982ff00522ab45588aa915560e8c39384790ade01cc58781419b1207146d3407388ae0102014c2ff05c20c9c0c78a31035207340a08add156e2b54393835705e600a464f87dd194a207c835807315b507360d4818f064e0b8417f8ad3159a2ad4393835705e600a42c887dd194a1f648358ad100e701cc11d8212828313c417f8479074614fc6c48f771b1a050455c8ad905e60ef46528ae082830d5c58d87e50abe15bc56b850109cd006659785c30bca19cc2c7861b033e04ac5998619076217a42f386330c5e18c410782ff0bae1bcc3568019002e0a64170829502822a5c5418ac515962b0c5608327031e14fc2b78473039a35fc01483ea839b0d5c39382ff04221f943d684e9039a43c41f5c1a915650a56134826517d905060bd82ff0ce62ccc00b829905c2050465e8c07197e30e4215832704de08420a0c17b05fe19cc599801705320b8414a842b04de050461d8cc518120c9c108414188561df429f84f502f611cc0a084f3187d050621587790f5e13d40bd82e1028213cc606818f07d6073432e81a90d7a0bcc64d44f38e4e15bc2cd42958082302c14a845780ae03441bbc009007d05060bd877d06ee10ac6648c0b06ae0502215c4f50fe10dde39385950fe2332214ccc69154e30ac6378bf718ce319427a817b05ce09941ab872708e615bc29f87e30b361f94407877d063a))))) (q (q (q (ReplayFast.packedGroup 6 0x1552058c187023a00b485b86cf01622282049d0b70afe00cc28c8093070a09340b940b1830e19d408e859101e901ce319807311d9024e85b857f006613fc1cc848b0922146400185c5000a171c38c84e707e61ce405883690c7e1bcc04986248de7403c2988189030e078421680050dde050c59986f305621d2418080f10cee0aba3a4c0ed02451ce685b857f213635848594719a16e15fc0198718885b42dc2bf803303120b44216871989fe1d241cc442da16e062416886a10be60d9416582f105da03cc2bf80330d3e136c1cc900f0d2e1714216862a8e0f000c2e3845f07a51bf602f8e968df73ef43b38f6c877b061c15788dd11be234446b88e111b219941de8fbc8df306240c381e08dd3171c37486408de70d142c846e98c360a0418bc3170dd9093600180050b8e093483840738c6601cc46846b58dd200e601c88a70d6a232a374c1870d7b1dc44b289248d7706240c3899b02ce24aa356c23b12451a5e2e287010cf51a1e2e386a90d0e1a5c46f88d111b6199c3198f1e8d2f1a5c4c489631306199c0738f288d2f04247a74687937626bc4b786670dfa3c7a339c4b3073118ce37e88f911b518c60c481870ee2045c171462f8d460b42303c1411df5051e74a882f1cf9017e0a3805f128918162e291648be704bc09686f088572d9c0c84429885610a44dd442b885626fc34489848bd717ac4e38601133117ae2ff8603132d16e624188c280bf051c02f88e8828f16e402c81468b73228c02e88f48b6324dc4938929124a1cb48b44591825e16420a3c8b500bf051c02f88a88b37051c2f940318312061c141803103b9165602b8d208b1f000c0c481870b1d164609686ee8b1f0bec01d81e08ad309dc321430986920c222aec1890316171c24484570c85152622a85391b8515062308003000a171c05884950c8514de0c381c51ee5021629b8907010a229229bc087010622aa295c0411195142e016850a8a1b000c24a84910079142e0c48187005113ce0e58f6089e3031c4e544af800600140568489016d12a629e853911e911de2e28483090e189222bc27904bd10e60018189030e453a152c2a5122a232221bc5c5030e0cf415490e3055510b621e83b488571a1c345898c8853273434789888817125431f43eb89523d621afc33305510d1e347810f1e9d0b1627582c513290c961b1864685f30d6c09842e7891200f210dc18704350b1627884ed135d0986230839882eb09a41bc414d85da04c2061c72d0e56271a00ec65d0d8a1c0457485cb0cf20be4061833b05ce187414082b1068e0ec41f5831506c246941af86d702ea15d42438631111217240a689d321ee000c0198057073211dc2878501026e03d401f83d500da00744be892b132a235c0848866803b0c94205889704c224c451089af1306236c00e82c4864b0c9449e440b8e2203f42b5891684c342f440782610eda268a0bac0c305ce172c574833b0e0219e417c828105620ec40ba420d8b92274c496892f126224ac49e805704190fae3808a9e87630dac1ae86ec82eb172c380867905ce2ba4061833b05f20a04158871d0c8e17940ba437d91fe23da1abc6ef0aee1bb218cc17702fa281217fce1b038a3862179c0390fcd0b9e57485cb0e0219e41738ef509390b9e38085cb15d2030c19d867905f20b9c15887190dda1cd451d42e7818609d451d42e38c0e072c21642a582be133448a811111a509862a086f8833f05f4276819e825715342b98398818742fc2c585cb0e02189c246867915d20be4152812b0a9a030c1cc85770dda0ccc0a685c710e21b02061c5cb0e02189c33c8ae90cba1b14274850f0a02030c19e83330dda18bc2e489af05c6237407288fa81872ba42e587010cf2189c152812b05f2030c0a6c8890551030e2e587010cf21404285850f09d2189c57482f90cba1b1417f86ed026a030c15886310dae1cd41af814d19d633b460e8c4b198e2b6c59b8ce119422ddc19882630a9209820a6c37d0632053459c8b3b166229245868b19166a2ca4579832f04c6098623a82dd0b6105360bc80e5158e2b8456f8ad70e4e1be44b8888e81870984142827b050e05341be80c31996308c56f8bdb146a2ce4173801f00b20cb407287de81871ca437c888b111a22444128745095a030c5248b0d16062c640bd832f05ce327c1ab8b3a818703945638a8b13ca29e402c847f01850536675814d19da30745ea8c4b15b62cdc394832f05ce0d5c86c879282570be48d2912f06c20ccc09542a58b16172c3808627091a19e457482f9054a13a417991a50e361b041cc869700661722179c2a50b16172c3808627091a13a42a6852b07310a9606d82f30b16172c3808627091a19e4152854d0237046c1cc437d8a86150459c4319895a20844138893111e1be45bc80fd19e90bfe2e587010c5e189a152cae9054a172c38086270cf20be48d2912f06c204aa179c2f30e364692179c59f0b961c0433c8ae905f21974362857305c642e436042e3935e26f44a4832f0a821bea170c01f0ed2071472942c98bd6138c1e742c79a8610da161cabf0533149c1cc42958a4212ec24d428b87c245e2132c2c9058e0ac2120c6e9093908fe296841281df0bdc07740498092061c8b590cd2075085e2e7812884270a9c07d4211802242b2107c5e11fd507ae3f78cab0d25073611d87391ad5) (q (ReplayFast.packedGroup 6 0x171c35084e1073219340a9863f011e18a21d8c5c50f4d0a0685b80330b8a062480784fd09960ed424c85b715e20b4213fd0b70312061c4f682ed13aa1b5c15586a1067e1bb209bc4fd0a06061c07a82af00e613340c484db05023c7a072c4ff09260e62040d0b70ae64712038d0b70066171c04080710a3213fc24983990afa0f4422040c592162604043895080e304dc040806d00e242dc01980030b8a0ed407280cd04fe031421c803f05ea0ec407986970da50ec600180c501ca00fc21c82ef030e020417a813700da1714066827f216e13340c485c701ea19fc0398f1f1dee0a067908f051df63a8c78640c5826e020407280cd018a42dc01985c70a060e642bd84410762186c321427fa16e00cc01685010d723292106c39902d715ec0b540e58312061c0f081370102039450b83b1018e42dc01985c7041a32cc2be83990a02115a106c137010201b4072828111ce05e450b83b1018e01c413f90b70b8a062c2e3861b0c6e08cc37586dd04190a060408a170762097409b80c700da42dc0198189030e0a0430d8637088208b43758399005a1b7428180f50ed601cc1714281826e0204063806d00e242dc0198189030e171c659857d073213f428180f505c601cc30282ae81cb02041408137010201b4038801b216e00cc0018189000a061c25780b70af60e6427e85010a0603d437c80e505c601cc3b582af0c361812072c0f50b8a0ed44738931119624ac49680e5074638cc1f1846b1e490a0613f85c707fa467406940818036000c0028281046e02b485b808109fe140c01d859f0b8a16bc3a1850109fa061c0c585c70df200e423d84570c36117433c861d0c8e0f4c20b80850e2a38747118e211c3238947138e2907be07143088a1488f742dc040850309fe000c01d86f90072140400d8005050208dc05681891c36021422b845d826e001430d86350c3a1bac376813500ed115e2f585548503000c85b808109fe140c01d85010036001437c845705020d542f58639015e0ec222bd0b7010213fc28080030a0600ec37c801b000a11240578355076306240c585c722de0ec438e83d18c3618fa1aac95512be180c4914281925e248c31c855484eb18441e840818502186c00d90b70066000c0c48005030e062c2e3808104fa077c1c1858f0a32115a040c0810502186c00d90b70066000c0c480050316171c13a831922de190c32089d10a321b8c24f8b330bd50c66057846d04c109d604082810c3642dc01985c707061c7431f87010a321b0c2f540818502186c09b8057003606240c3818b0632229c49b8273010209d43808623125a11ec690885d00fe45bc7e98ebb06ba36842d84081926e1204139801b12061b144918081017e1d8c449878b08ba1b8c49a856706a9117607e893c850300cc22083990c9a1104140813688af02bc8b78642885b1bac09a86ec86af117427342818b8a19843124137803600cc0018189000a062c2e381370c3a188c220828106ae0e6423b80af0c860ec48b74357850204dc311842d0c3a000c85b8503007614043194281830e062c13f8b6d06ae078c19d8280885b42dc27f842c888342dc2b9874686af04dc311803304fe123c4088357073110b685b8033091617ec3a38398859b155401c89648503061c09b861d216e062427e85010a0613fc07d80730e32000c0c3818b087200ec1c58b6c826f062c0c3801b00060014216861b05021f3c40881e307020e2c19d86ed0c6e04dc6968635016d04de37783570036000c00280ad216e00cc0c481870b8e126400e80fb08820b343268399026e140c27f8ea90d69110607d80330006136c1cc86a7092200ec03986f9007238c2042c085122622dc0408958885b061c0c585c70b8a18941a189d30726272c374801b000a1b943718144803714c400d40938732140c216401b8036426c049442d81a2033c141861e816306240c584568127006c85b8a590de1006e85b88950036026c85b857f006615041cc401b885a42dc2bf80330b8e024c00d8503073202c439c87071dee139a058c187216e006c049850301621b3c08e8bb5005a17cc4a180fa816315fc1b684410d32139a00dc01b0162403c0c380f1055e19dc2c844418afe00cc1cc870702e510fe002861b0c3201e2058d00f003617cc1b680b1068a024c21690b70afe044c21f8441005a2282220c003007609340c481870ca61db4158443f8e0202c62c8801b812642dc2bf85c5000a006c03b8075016203cc220843f0d02187403980f30ed110fe85b80330b8a13f41cc843f0c5619ec24c802d105a1baa220c005003601d431180768163001400d807500ee188c85b857f006602c43b584fd08820e623b5c5c5030e03d433c82ae849b17ac12647698ed61da23b6c1e106011dae0168dda8ed3000c01d8189030e1c6637c82e30aa919d685b80330b8a1c0400e858b0c4e13f4577401b803642dc28086750d9e1c0401686c28ceb42dc280802d105902c60c380b1055e19d480746f3a0de20522a2c003066300ec37c401b8006024c01d86c50de61c6437c801a80b306240c3818b2376390c1058e0e8037000c01d892b1196229c473801b00b20cc4490405980b2384a198c61b0c3a24ec496854506621e4c02d8be68ecf2624301897c8e33000c049803b00d51bce0018093007618ce035824d8312000c01d818703c2) (ReplayFast.packedGroup 6 0x21cc4f483a889ef3a0427785cb0bba071474a8e9107be13dc3cb87eb03260ea43338cd514bd13ee32b860f108513de2ee8fd9035608dc42587f70b860f7c27ac3c319761822277c5cd1d1d0efe32b83be84ef06b413b44cb838a0b0450344c58c1e183474544b980aa090a249c60f07dd0896029822488e713342898b6488d70064438446589c60dc222ec6bf0e2a445426d86150c9a1492174c5c30f3a1edc89f82e9032d0e963ce87a9074911562128ecd227d110628487488257140c095437b86ba0dea21fc48f025510ee4918006885b13e42778bbc8817012c05b43f98876146a0c2c05503e6146c232913704ae04e40ff8185016507560ea90fa87df178480c81ae87a301148db43b18d5e1954888437f802617bc1e98a2707a90de61f784d907a90dce0de8d5f19160e1416743599d7e0f4a1abc79f1ad10cbe181851322b1090612080fa864f14741cc43018032179c09d42fd8d5e41b426442eb87c607242ef884b19690b860e18a0685bf1414381421d8a96425410e42dd8396064a16bc4f50e490b161c28a56855713146a4423d8caa08f2142c4870b710a061608536814b14c4052427f88c62aea10fc21f149509de2ed8a1084db0bf43e94263802242ba06ec4a301b9090e6de85a4843b004c3bb421b89460b12050c5cf014108462f38fd6841b11ac108419d8a9a293a0bdc5050aa505d62e98de282d7409433e41698d5215f435240ff8486087201ac493006a4572047c1870c42001a040c6111f4101c62ee85aa80570b7417589888033006401580710b3e19d2015c01900e2162c0408019216e00cc0154081a16e00cc2e3820d0b4200640388674805712341cc812b15e9006e0bb817b1191006600c90b70312061c015801b0a0211748a8805985de077a00dc08f00b2006400d80f10101023e0158059003242dc2e3857b02d6191c285886308b900ae02c8019003642dc0c481870316171c36280ff05020204078855f0af615cc220816b0c8e0a141ae825f0c3200ac0ef4059803642dc019857d0e3a1c5402c8393011e22541cc4059a16e1c5400c857d00b2140c27f813788721be206ec19d0b52198c4ba40598066171c1cc80dd00b103fe0168d7c81fb13f424f40f18066000c00285c7073203f41e88189031603c207ec46108160c62078c35d1109039627e89d68103020401982df07310376328827706ae190a047c5af0066000c0c480050316039442c84e680b306240c381de803342dc0c3800300360064157827f00b20aac19f821b0dde1bb438a80dd0a060e0404789ed00660624002818b01ca0ec206ec4990ee5016600c808f030e0abc06d827f13da006c85b803300060624002818b07060b5c01682f708ba187c02c80e501ba03c449388d301fe219a078c17700e20d44138892b124224e446584f70e56041408c90ff01e20dfc197832112761b9449440f184da098c49b86371245037606e890281cb146427f80e50732139c057849104be3f5206ec2f71192270c4874059800600640478033216e0bdc30f801b04fe00b416b8187055e036c36280590b120374481891b123e242c46486890ade0d4c3878913113214641378afb121d037617b857102e901660018019011e00cc85b82f70c3e006c13f802d08ba0b5c1c18187055e036c4f680710b8a06240c585c70d8a03c407e816900fe097c320864707fa14642438a4700720e6427e8137085a10fc30c8cb7097211bc06e805908021394493897d13060e8c17041698d8a006413f8187055e036c16b802d05ee05a40784175927a2634471810510cd03c600c82f7003609fc16b8187055e01c436289051206247c48588c904d20d4c0bd8379065e0c84196891d121a239437380f1093d05a607e81691a020d444c640fd8f1a1e44137889d01fa27344c688e3020a13ec08c408f830e27b400d90b70312062c2e386c50abe15ec2b9857d088202040b58647023a1cd41ae825f0c3200ae03f802b122226941fc80fc803301c400d90b7006606240c585c70d8a023c28c84cb0b42157c2b9857d08820204180816b0c8e0d7413d86190562097c00c82d700fe00ac0ba8968805700ac19381690f1e1e4440d889d0e2226b422a89c48057244c48c853908aa10140158818864f05dc1b9835906a226b44e689c5131a11cc2a482f109f6238a0bac911128a26944968177064e0d640ba44cba16e023c27f803300e217141cc848b092218a20cec6690b51023e0ce864f011e42dc01985c702d60e64140c895216d023e0ce8393011e16842d783b0833b023c85b82810a0606741c5830107611206001803d0a1a11ee064855c87a319042438646833b023c0ce828085bf01c42e285c70c9a18fc2418628833b42dc281885905be00b422e84e708820f440ce913d01da2b8c2ce445d8b8e3bda1e8c01b216e00142b9813e85bf42dc2e383b1056215ec2be808106ba191a140c08f216e061c2e382df05021dcc27e83b10af615f404083010e3e191a140c281201d0ec685b85c710b2139c38a8dde8603110419c808085bf00b41804281a16e00cc2e284fd099621641da84990b6e2bc4273857d10b5023e85b85c7011e1c741b1835b0c82191c37884870dba403a047d0b705020b7c3e6808f01f10b7e00181891bf200fa047d0b709fa0a040c482df01e60ec41688005044a01c485b80330b8a))) (q (q (ReplayFast.packedGroup 6 0x1b416891510192046417781dd014e136c05b4119831201b4168869f22a203242bd80331432000c01f848709120b32036c06d048a15ec01984610732140c21c406d8af600cc036850104c1039e4be89270c02261a036c06d0b8e1a9437c831881ab235c46f8603119501b6122805900fe15ec019845f073213a4280850309fa0be437c80d500da0dbc200834f01ce09c446540e78df210040c3802b04e224c4481810502ca1e34137811901b6039c1af89248803251c469436f850e10ea06ac0330af6117c1cc850105f21be4281809d00720354143c1890d0503564be89890c06249a036c2f90af6117c1228059046e006400180050b8e02b409e806d0e4619041438bd102b20ac2036c005027a17141c2836f01aa18d4036806f0c510be6019857b08be0e642818439048b016411b857b0066000c002838b09520914234845f0732140c27e80a7007e1a5409e82f501f20572122c4c7005a162412288df11a60e0c02c82370af6006401985c50e46117c47183990d1213f446d82f905ea234433f86671f910be60c481870802232c2798e56848b16241c98059046e15ec0198003000a1be426382f908be0e6427e84e501ca333c12280ad09f304bc24f44e58312061c1718927044e01aa22fc57b0b5e117c27342f98df215ec17c44c780b208dc234c57b0066150450c42f981b600b42e383830312061c03583510d4a11a40b3894705f224e2234c4e5087725944934351805a0c6631a845685f3036c03580190e46139449e81170a75089e7768efa80d7062479a8e51022e3c3202cc06b00b21be44aa857b0066000c002843b06aa14041cc84870c02257204fc4a905f10166035895500fe005c04f80a7119e241c27c80ab00b22542055c351020a131c484409f802e01ac03f857b0066000c28183190732254c02c8487090612244a8895d12ae22ac01e872d04e61ec40be82270eca1d1406d903f22d2052c4a780eb11d501ae23484cd0892000c04f80ab0eba06fc01e858900d502ae04f81890156162437c80391ca116262bd80330b1112a600c818b14c90c6603f857b003200cc001818b0a060e6405b8487090612240b68139025a257401e88ab0636256c47584a905f616cc18e859a815700cc00180050156027c01d8503063116461c5813088d3062423482d10d3e01642c884870df2115a2c8c18905a215ec0198a1880b306248a880c90006061c02c803e819315ec01980030312061c28187cd05e20e6406486c888d315ec01984690b13140c13044698af600cc13084691e92000c0c481870a0216244a8809f007618e40f084568b13162404f809d119e04144834589800600ec73386f9007111a601984d908d10cfe19f833d0ed502de0198003000a02dc257857b07310a9648a82a511b915c62bb86468abf43b41cc45559d623cfc2288f408aa706240c591511d75153e44389808a9b46441cc453b8d123d3a25bc0330b8a0edc1dc84ff1199050677d81411e5d11661f1807120420e42217c5e9031204ea209d0ed02450c9e25b8327073214cc25040a7813a029c01d419b89b2137c217841309b2116455e819a882708ac19384128867174477c854f22990eb61f683b6847f10bc25b823f075a0ed2217c433085d14ce2b9857b082510f621e83f70ef5148e1ec8ae28a3b1e2440a4519897a0072265c4e30a76455210ec5ef093a087425044638bda4554271821d09390f360388cff08c909fe2ee84ca83a33f640e8419b864e127a0bdc19b08c6179c873817b0002106c291849904fd066e1e684630bce14742d0819b215a0b240008519082d066e2d083cd08c6179c24886430336127427189ce8a3b147424f43278a460c9a28ec5230a3a3aac1cc417b88c6179c1e990a509be12640bd84128a3312344fc44a59f463b8411d8f8a88cb07242ee8608881b396c70f823b1ca10f36231853283a308ec03841cf839e0744158437784161e7c67b4253942a0f3411e424581a20ddc06a402f848a094c017873523410a4614685c31ff639f210ec01304390a3e16084d3081a3b7a146c5cb1d2a0a3c14682911c260d66006846485231734747918722ee3fc43f9915508ca000400985311d023a642ee835709f63a1a146c5cd0b9634dc6998e951d1e3a5c2ec86af1cf60d6470983e90396152c4fa85370a32182c4368291051a128c25384a5057e215442b849f093a1d3c62c879f0a6213340108dff1a323a64689847d04d60e7638687e486b30a3c2e58e951d2e39ec0068371099a3a8c74085c5196200341b884cd1cf619542ec85c300a2185c04b8e871d2639dc085c611047a213442282b502160e748ad8dcb07b20d622a5c83b201a17641f481cb1756423228cc5d90d5e146430545498cb2183442645378396423228dc5230a3a1b2c24e43b18bb20ec2277c1c50bba08ec3d143bf85ba2d9c397428f8b963a541df8e971cf63a4427783bf09a6177c1ef86af159e27cc2518875093a127c2648573051e040427390ed09fe2b221dfc4ef09ee172c1df851b00163a5474885db07be0ea43f58ff10fee298426684a10a623a6432b84fb22fe3a1c30684b91d25146e1df83a11d2239ec70989b3039645dc3f587f70e9a298422dc10300450efe251900f093a138426685cb1d2a3a4474c89db0cae0efc20e8da51d26183c50f845b1d0d146642a885318b2) (ReplayFast.packedGroup 6 0x23144a6847909da01742508139026a247c480856d022234a405140a7900a171c35582fb0062029c34784a1026a1bf2053c56b0e4e25f4457897f128213b423c817d00ba028c58780fa80f702a402d806f05f600640198189000a061c0c5848300f60e640ce8583027e0cdc053831a80db01bc05482fb006601b4241807b024a0e640ce8583238d01ee876806e80db016c03780a905f600c42e3800300b20f54002807b212204b409a815314a202b420c8a530249016e03780a905f601b402d807b02a606c2036c06d00de00cc241855e80b7016486580d3013a01642e380b70d56016c4bf83471349016e069806f01520bec018809d00b622cc46288b1117213b423c87270ad603bc84580ed115a036c451831f02f2151c379405b80da02dc03780a905f60274019817d01d226344da89930a1203bc84580ed06920e644bc80db1202121c16c831f00b6151c4e48d3701cd03a6069809d00b2171c05b86ab00de02a417d80e90a8e0d1c07dc98311de03b484540e981a615ac39380b700de02a417d80e912fa260c0cf908b01da40fc06d814b11dd03a6069809d00b2171c05b86ab068d034e036809d00b2171c05b86ab00de02a417d8031006622ec4c289bf133e263c0be872706a6034c4d7850901de422c1cc896f01b603b424382d9063e23ec4dc854701cf09cc17240d39176265423f899f0b8a0ed40c3818b043614fc1d180d3129209f482d823503c60d0c4b788fb01d226f2069c72702fa00640c4805d04d60c8474d8e831d3a1c3415e40b7815202742e3805903120b4443186a30a161902054c06f0066000c87680a9013e0bc403680b68153027402c85c70d5601bc876800307aa17140549047024612a4036830b01931aec1b740a980de43b400c8033000600140c5803d09120e642ba858300da04fc2548337024a0c6c0a9838508da034204ec06f21da01640378581013a02a41c18033000602de1cc82e7208d02a600c80a901960bc409840a98066143c4798481073102762c0806f00b20064019818905f602741cf850f01520b2c06540a98312061c053c38503bd027604e806f05f6016400285af024a029c1b6813d01da1272053c06f05f616bc092809d003218f42c080590312001416580cb0a8205cc05b80ed0279027603782fb003217140c583610b6618d418d83390c4d024e0c483eb1e7101be03780d3012612242c74093813a171c02c806f01a60bbc35482f501261284297849d049e000c1ea8033030e11bc1cc889b0966029c14380c8814f12a41c58033000a1a5405380a881a704dc037409d80de000c02c85c5005a142c0698483091200ec29a8628812701bc00b86f880df024c0378059013a039c01680d302620d8c25740e780b2024c0c482d10b8e1a8c39083510595027602c809303120b4403785c702da0274165802d0d4618d4126409380de01fc001803f0b8e01640498489013a0a9443388cb124e240c21680ab01ce034c35440e780b224cc49585c700060f54073868b01a624e2073c3e31ead034e019824f0a99024e01c806f000600fc02c8033000a061c2e38093015a05bc06986a90d5600b431a8541073229143598773055e1dc449289670c0225ca069c039000600fc1b74093800600fc02c85c70c7a034a037c003007e01642e3806f0072024c31e855301a718e4355828701cd03263b88962812703240498487000600fc03780390b8e01641ea80330b8a06240c380d301f60a941438583124e1d9c4be83990a0e0edc1be40d38072000c01f818903160bcc71c8e370d5a385a064c093090e000c01f806f007206242e380590066061c168809f00da0e6431a86a3005a141c3598773055e1af2049c003007e01bc2e3805907aa1714126802d0192024c2d784830d820ed406980fb0d36190207dc5c70d56426c15240d38072000c01f82f31c7e2bac71e40c9805a171c2cf858100da1b0404f86aa8127000c01f806f049a0164019854c80df171c001805907aa0064002818b0912034c1c2838d063601b423781730a5e0512036c0050aea160c0a24059803200cc00185c5000a062c2bd805900da03241cc85010a0613f401f80fb0126034c1fe8ccf070a0e3426e8173063619fc0a2870900de189207dc18900b201b400180330af603241cc8503007e14040c58039049a18e42068354819301642bd8019000a061c0c584830912032403b828508ee0d0c11a83851471032603684890af617143af80590b5e121c24180c90072000c01e800501f646ac8488205023a11dc00c803302321c2208ec189030e062c7108e531cba0f2472441198072000c01e8965125624b41d189310ce2115a07dc06d091215ec02c85af090e120c0648019006600140c3818b050a078c1a08477070a05740b9831b028a126407c811d04990326001803d0b8a061c0c5904702460e0c1c9838b095205cc1e882350c5101b62e2857b006606240c3806d0a060bec1cc84870906077c13e8628816f0bec2418487024a061c0c580b702aa054c29488c2816f061c07d811d08ed01b62bd8033000601b41cc8489066101b602c857b0066000c2d784fd00da333c049833080db01b409b406f89b22cfa036c0590af60e0c0b986f900660e2c00c84fd0b8a140417a867f0e120014254813d028a15442d7800300761f5c037862c80b306240c38059046e)) (q (ReplayFast.packedGroup 6 0xc2e38f1f00e613f42829095007e01ec1de8867022e18c44b58e7080e713e4039408383120b442e38d9921361a8a035c05b003e006c01985c50b8e020c09785790732027433d8093013a00cc02d80830af20e640978139003e006c00c9123010e1b74039806a810f171433d80310006171c1eb84290d0e14141de8f4f010e04244dd89bd12de19947e4409d8066016c0418579073204bc00f801b030e0abc259876a8107016c041857f0941024e522805900e63c7a042c5c71a89020e019839901fa128202dc031003200140c585c700b604fc0a281e7066e356c18d405b80b61b7400d8187003e171433c82af00b23c7c00d801f00b61b742e28679030e0abc02c806d81ae3d32035c5c70d4a061c2e28679055e006403582271312262c4bd898d12c619943668f2a80d70624786405b803e171c24e806d00b60a94354806b0b8e1aa400c80051ffa15dc09e80cb0702381a02dc189000a171c04f82d1027a1a8c02d8e0680db006c00f849d000600c42e383d70b8a0624002818700da027c1689151027a1a8c8e5815906ce0b7c1de82b105de00fc03d886705c6045c4b2407b830e0abc01880030b8e0f5c49288f10df501b62e38005054a1aa4036813d1ffa01aa036c5c7054a006c00f849d000600c41eb80190b8a061c0ac806d0aee0b7c0658383055219ec7a48031030e05044b5406d8b8e1aa4152806b88523d3a02dc36707160b2a00fc01b003200cc2e281870b8e007c02d812f00d601b433c80f90ee60bb41c1807b054a1aa47a78dc9085101ee2b9899080db01ac00f805b025e00cc28286dd05be01b41cc406b803e016c0978153003600c400180050b8e01ac01f807b015e00e470f80851fa610dc07c86dd0aa61aa42ac407b8062000c06790e1081501ae00f805b025e054c00d8031000617140c3854505060344205806b0dba19e407c82f50ee501ae00c85c710c60a943548f4f085215dc4e7405b80b600cc034839901fa226a034c0050656051202dc01f02aa00c400c818b0b8e04b409a831b03ce356a00fc019006603cc00f83990056016c0ad836102e215cc036402b800a46f200fc4b501e9006e07b807b0036007c019839900321c8c2e384db00561aa42c8870880571e1c26d90ed0966144200fc5850aee027200dc0f70066006c00f8069010615fc1cc84ff0a06171c001803107a615fc25b86a5093e04bc07a809300d600ac051803f019100ae07a85c7000600c41e986a5003200cc2e281870cfe01cc3848227063a0d0c4c088d3131226344c1897d12c623bc4a0847500561cac2b786670df6150c16b80e310be063c05a8f2680d703d40c4806b014601cc78640a3830e0cfc17a82a880d7000c01f806b01a9024e0698093030e3dca049c0f51e9e3c8407a8003030e01cc19f82a905ea00fc1b781170386232a041c49d00d3007c07b801b010610a401880030b8e0f5c00c882b0d4a00cc0c480690732024c28285090e120d1407980871f7e25ac7c98187044e3f241498f72812700cc33940878062000c2e383d70a9e3efa00fc01b00f603dc0c485c70262007c31780838afe044a00fc019006617141c582ed0cfe1c2200dc07b014603dc00c80330b8a001409e83450e12029c1cc80ad022619fc0a680ad096e140c27f84cd09d200c441f80b70036020c00f89a90d1226b200fc0310312062c2e3801f00fe021c04991b304bd020e48d8689123d007e00f89990d12267200fc5c7000600c41e9808311be02ac00b801f0df224e2041c68911c6041405583e31e91006e00d80a3006226044c4897b131a242c4c1897d0ade1cac23a808306961e2c3f0853f0bfa0372041c90b0062260403f8083018a02c445740b78b8e1a942e2803300320014051813d068a1c2433f80310cba027428980d3016e2604469898912f6263484e834d10f2224c38940dd92fe18644c340d383123e4a05bc5c7000600c41e98019000a062c7a78fbf1f6e3f347d58fc50bc6183c5b28ee9015e102c13c82b105020bd457540ad8b8e1a8c337842921da0a947a740a780f6149c04e40a38032062c0a7409d803200140c5813f028a0d1418d407b81ee00c401980050b8e0e0c1c2807b013a028c1cc80a9014e01b60c485c70d460b4403640a9800a15dc1b08144814f15cc0a2837b0c8d024e4b0895f0d122542036c5c702d201b415284290125028e019801907021c24259809d00f600cc00c83810e120e141c180f70062000c2e28189030e19fc1548ccf0f0e144405180d10076077401c80a706d62f8404282ff0a55029e0c3818907060e14001803b03ba00e401885c7064a171c352836e81470274018800304ba102a04ec03106da171c5ac407b806601ec0b8855e80f70e0c07b807b211601ec1c28383006200142e380ed027a0dec6ad407b806600641c08709070600c42e280050b8e19fc2ad80eb058a356c09e406f9396190a036c031000a46c202cc0dd00b225b202ec385071a0c6a02dc01903160ccc18d405981ba16a433289b0806300c424280330ac61e1c018c05900de027405482fb006202dc02d806d100a01ec0538995117626fc4cf894908fa1c9c02e8575027204d448b88fb0f66028c27480f080bb0bec01888bb133e0174393847d02fa26dc2b28539161e26bc828908b01da005c06d815111f5029e40282fb0062029c4c689a5133a) (ReplayFast.packedGroup 6 0x1e843d287fd101640343da81f50606047429890b7201e1bc437784cd0e36044c43f814b0caa1a4c74b88831e41052e74a8fbd1106179c03d862a828b3eac85b84cd028a3ea47518f3c828b0c0428c8108823b44bc81a858a82133e8c08e8fa4817f08947728a0d02123e9c3d480f70ffa3a4c29890b7099a02fc7dd8edf2386148c7d940bf89be3d2c05f814181ae3c72052c0a5216d04ee3fe89e0826f13348658214826b434476f41338b9a1e9a098c61103e904be23382c8825b3eac1078f3c824b19547da41238a26455208ec1c508a2178c1ef81ad085628aa08dc09b08d5046632a8fbc822f10948d14111819e0034034843106e2137c01541099d8e3e9a082cdf71ba637fa010c785004103f62518aa08013002400240fb8a5a128424f84fd086a14cc11f40f784160f2207ac04d04ae07fa079c425030103c6023906081df18442e087fd108620ec3a581cb07c600843ca8a2b1c2903b61f080ca81d7134c11e40e9802609442e6808506e5039e3a787fd07c6072c22d872e81c7110c64940dd84222af42cb40d5861e0752069cfe72025034643782b5021e0afc15d8d0522b6344c104820707ca0e7201cc1cb0f3a215401c82dc819f147c80340cb872228a43fc84a310124132064c44321ed031608b841314e1025e0e183e11b39000e00180968187000c35f40bf8006280205ec00304c502de00182488163000c09940af80064322056c0031ff102ae00190b88153000c43840a780063fa2051c003213d027e00190a2813b0f7c64890f50fd6112442590892229026e00187150d7e024426684db08921d7404982371475024e30984870a4a1baa048c00308b9021e3a78022810b003489383f10ebe0f4a041c3e3142901fe00187bc807b00f47f7407b80064122039c42509561b82037c3e905ba072c035c28923bd01a6001904480bf10944f7405d884a407202dc4a300390166426884322261e7c41d84a31b56064a02bc38b209d01063f487ee807f000c2e4403d89c6137c26c85d1097a10cc1d68398807745dc39d80708073197c30540338536380a018c0031961007e266801e805b147c81b402b801a0e6423383f3215900a622483cc803f128c0eb4019800604ea003c7ff20521fd441d85bd039233a4342860a800b001c001c00300560064002848b091e00f424680310b8e15a400c8005000600ac245848f00761fb401e4005800a171c01880290c8618fc1b5802b08f60062002c5c7006200a4321863f06d6001420b801f0056006400185c50312061c0c5849707b20fdc01c820522de01fc05789cb045a00cc03b802d025e127c251803f116e22fc46088bd080a3ecc8be85ff09ad00fe0188003000a06242e380290c8618fc1b5818b007245bc05781870b8a272c03b812f003e01fc019802b002e006423880bd1a421d8c4d389c1102e17e201cc8c3005300a4015401f8056006401880030312061c2e38029003e122c247803b007a0bec2b481de803f00e402b801f0b8a061c0c589cb12ad00e602b80310b8a061c0c585c7083a01ba015c0190c9a1be401540339342348445a402b8062171c31f864306d600642e28187031600ac24784f10ab900ae01588f3003216bc82384a905ee0bc409180db0b8e00c43218fd300fe09c4061801908e224dc4538927125224e4492817d04e60d2418f8c6d061245a482e87c90faa1d142f88091060e02fc89f900d09f500ae01885c70c7e190c1b580190b4206240c5802b233e154c8b7803312ca232c020848b118500ce2e380310c8600640c5863f06d606248b785c50072122c314402b80561bfc4b2802b803201fc01885c70c8611c449b88a704e600ac0608cfd10c2192a015c8a7126e00642e28187031600e42458595139500a600c80030312061c24884950a1a00ec17d8028803f08dc00c80310b8e1934321401b88a240ba00cc01b003e00cc015803f2136157c2cf8829003100fe02d801f0056006c7e981b0805700ac00d801f006200cc0c4818b0b8e047c090839900b2290c01f858506d218fc13d82b0807f062400d818b00b2290c019802b003e04841cc803f00620064293858680b300cc015801f02420e6401885c7000a016402e8571027d0176019802b003e0484042839880b300cc015801f02420e640aa8059025a15e403440598062171c3238019803200140c580a90aee42a2015c01f0066016428483990a12110482384a90055016624e803f8066007c28183990afe00142b981450062171c2be801903ce191a00dc01f006200640198003000a006c28183990afe15cc20581e70289006e00d801f00660014876839902de149c0a2401b80ba00fc254801f003600c400c80330b8a00140c585c7013e1aa4035864708520d7439a831b0cf60cdc19a8073027205bc04d841b073241d4284844700b2017c7504073803200c42e3805d013e1aa40358647003e00cc0f390ed053101ae01880190006448c7fe81e70815017600f8031003200cc001850f073205bc20581e70066007c2878298807f00640c5805c803f007c019803f003e00b42cf88410d8100fe1cc8507007d016e0188806807f00cc24f85270235007e00d80310066000c2e281890b8e007c02d806b06ca0b2c17782ed0cf6020c0b7839900e6016427e8505212a00fc03d83bd10ce18c44ba860312cd01ce2e2867b0062)))) (q (q (q (ReplayFast.packedGroup 6 0x279c05285ef0026118c10e84cd00b23d1c7708fb71f6a3e8c2ec810a80b3004c04f80cf201e128c05285ef08c6087426f84d9099a03747748fab1d2e184421281bd07561fcc1bb802b00b23dca06ec9e30026027c067900f094602942f785d901ba10940de83ab0c221fac7d4816107b2456a06ec29120ad00c6018806e81a33d3406b8f1e80630754018405988c6004c04f8e9707420374736816107d202ec5058fdd08920814843848b0c9a4022018c21108c6004c018809d0bb2026c32c8059010a00f404f81a91086403406880d71e5e3d342fa863b1e79034632c85d9007a211c3da8f051e3e03cc11b819701d23c52042c1711e3101662ec8843037210940d48a25010a034406b8f2f1c76172c02c40d18cba3c147188eb900b3072c1f48058810b021406b8f2f03123d32042cf051c62152c78f403180621734042403188c603440e387410a2600c4116cfb702b319647dc40318026027c10885ef02b219647b98ee91d2e10948e88105101a00c473641598026027c10885ef1dd63dd474c842523a204144068e6f00630ddc01880511fb50346009809f0422118c0688fb71ed63a3c2ec88470f6a05642178fb482b303cc11b81970c763e8a068c013013e084423185ef01a23dcc7748e97084a06e40828e6d006218ec7d581590f0240b2108c63b03bd034600985d9013e06e44218845083e108c2128e7b1d3239f4068842f1d290346009809f1a6634dc2f7854b1c26085431d84cd1d0e034411e416182c2334c26c8466810b004c2f78379010a0dfc25f83ed01ba08420dec4250373210c7f88cdb08120e9a079c0130bde06f40dc82b5037e094a037c06f01e601f47c940f380de01c480780a513c6279c0a284a31efe3e447c58e810c221954079421b8b9e02a210ac00d052a0f5c1ea83f508cd01be2f3806e84231f4424e406f9ff601ba106cce5037e1924872406f80de138c3a99155093a00342898071094612fc7ad8f951ca23e2c306816707d2132c0e984d7083a4614740406f80de17343d3807080df3e547778f931f1618342ec85e71eb6210c80685c100e208340378e50841b003404f8a5b084a3a020fac6110c1a3e22092c1251f6d079e02e8ec083c7017473b414b807e08441b8814b0b2d077e308860d1f5907763088e6283ab17bc7fd41c7838e195c32a8fcc838f3f2432c8fca836310947f241ab814a3e8a0cfc4b1064d03762d380dc81df176c077418985263aba0bfc0452255055e1c182c481f7173407d414b89622af209ac5cb232901260248a54810f0634043411b8ba60a5a074c5ef08c603a2080c1011e75045679980d71e15040606b8f1281cf08441618521157d03760ab8850818b0e64290849b0aae280a05fceb301ae3a9a04ecf4f01ae3c8204dcf5101ae3c8a038cf3501ae3c32010c1c907d201c40108464810f021c2f180dd044a1b140628101038a02741f191e3013602fc07780e70f52215401c88650b46182c30488390cb60adc43d82670b261ac205fc6b71f86071c4f38f1c813707147db809b02f90276062809d01ba02fc08989e7022a029c06b8e30822b000c70941139d1e029c73241018202031604e80870bc60eec06e80bf044a1b140d383a1022607141ef8149022a029c0f083fb023609dc22480c501de112c07380390f52215432d85a304ce1822062c1491f8a03140a5823702fd03160628f1c8237071408d8e6c822b0eec0d381888227021c06e81c507be28340a4811b1f55027604380dd017e02740898ead0f3a035c07380031cca279c7184113813a040604380dd038a02947d181011cb6039c3ce85190b9a3ea43d386931e290276043809d04163ab45b38134813b021c2f180dd044a071405283df1f4e0524212809d1f55024604880a8810f02fc0898087015a0a340344101800602fa043c113033e037405f82251f76062c0d5808713ce3ec2043c6110bba07141f481150f42210c4f188651f7a040404380388357035c78d4113833e071406e80bf044a082c06b91070582044c008807d044e3f144f385e702b23eda089c19f044a044c7dd419f831e037405280d71e2a42dc03e89e3099a3eac7518fa8831f02947d240dd81ba02fc29890b7201e1334251818f0006279c71d8d411e8d063e5508f470006453471d8607077d06061758e68826b07141ef813509ad03760c080bf1e9200440e285e7041a327427f80dd1e8e029479e8159015a39ea089c6110bba0714756820b0f2a1e743cc8d0310161ed41818197046e044c7df86551f7a063c28c8fb0831f44041c7418b9d22029c73341899d2e13dc054405b80b63f0a0c3c1c50f2906061128f4a82fb11ac7db417981ae38ea0b8c0d71e8d05b678d816981ae3d220b2c1411e95056e1e8809503650566308845482ab070c0a9839700ee081405c824b1fa1054610281b2829f3b4c7e1414d9d2617d47e141378ffa316409b828a82970f840e185e304aa06ac14491df0f5105160a980450a6242dc3688a59110504762358e6c8227179438a888122b1042678a80f781ae3cf205fc0bf201e128c85b84cd038a03dc77381091dd2138c054809b1dc504267518eb281ef0c0428c8ee315423b8205fc0bf141a03dc2f2807b021208ec30885a30f4a1ed40fa83030a624562084c07d021103de2ee81c5028a08ec30883c901ee13bc2d182050f52) (ReplayFast.packedGroup 6 0x39947da80f11f72183432b811081e30eec85b81ab099a266c1e085db036a03ba020cfb50cae1cf201cc201006e10bc0bc823507c2185c7e180410bb6072c4f9879d10aa00e45d5860902ce28a43248449221e44540624041885e185c7e18dd91baa0f847e2865504923f1c07880c5008103c67e28ae501e23a4a124d00f094614da11ac6171f6508ce2698f4682f3185c73441559f86195c7e3413b80a2090a097c0a9038d047e04d865701a1045e0bc8e308223176c088405380a60b4a07fc97708e61d0206cc6110e7901061f085df058e1c1407f8041222613ac26880d9089e129c3f140ff8bbe04ea079c0a91d2d03c60e58df70ea2425a064cb3d02aa371a01bc00d1eda00dc512800d048a00dc73380c91f6203c40a9823d046a05fc119823f0946266c4f540f1848a00dc102842f02a608d40bf40c9897e032201bc245022e00347e080f11f4a183c7718e910bd2185c7dd80f31cce002c01b8fb100560ddc7df85d90a9100de00585e90416183c09784bf1a0a282408f85cd01520acc167803704b243ea079c20b017601ec7d8899b1fb903c60068ee30c2e05a478d80f301e203fa079cfbb1d2201448308e67049203cc7d842498bd21b1a122c00d02d908fe66791b510f908f62608240806b00d484840ff808e03fc114817e846b0e4c4f6904e8457175c01f4117822e063e0068f6c822f00341008fb1031e08942f481171e92035c0a28f1a822f3eec7718e91022e0876251900e822f184407981170016399a0c7c00d031d00ae30885ed022e0ddc251880d0056127a10ac425220906e625081b9093d084674b86551d2908062f4807a83c33f0432c8fbe83ab0f8470541d19d26082c6798794837b0f8485b900f037313342518aa48027004c7e241b58ffa00e208bc377022d03160ef80c51f4d067e79e860f1ea1015e18d833300ad066e1ef89f12385064e1f0873082cf0f844fb4161884a3ad209dc13b155d057e297849f094213f4273857b107d055626684a3159d0536224841d1951052e24c84e70afe04fa0a0c00f014504be2e887a6825b185c7b74123886a173421e819f077100a61f18029072104461f18c8e821b196416390d12225041617588448113057c04440f3884a0412074c7590115039e2ee818681ab0c5412880d48103183c04040cf898a3a32008c1c519b90036006801101450316308860f1f8d00f60838f668057144c8e840138cb23f1a006c415001a033c0158f6f001a033c006802b018a3f14009800d00563d2c01e85e70bc20b0407391271f8639a41708293036a3c72073c03d099a3a8c7e140cf8456066c28d84a0802705ec0158f8f001a179c00980e680773cdc06b8f10801b00ac0bd8ee5019e3e3c7b78fb301d23f142718753093a000400684a31cd200ec8bb823b0fe60d5c7d340e982f600ac7a58f6f019e3e3c0438fc71dca196416080e909263e9a074c02b02f6033c7c78f4b1ede3ecc2f38051058217840e2835710ca215c43b87a1234e3f0c2a582fd001a39a2067c02b02f618ec7d38fb308c63f140098f6f0bce3d2c0678fc70cb2183c2ec884d06ee027c74940cf8056403c251817b08c63f140a0811113c6033c73440dd829a3c72067c5371f850316271875322aa127400085210a4e12c406283ed025d01fe260811a80fb17543d3402b882a00aa018c6551ee100ae06e8031010e3af401880dd010e00ac797807d010e177405285e71ed63d8c7b9807f0c2203a47b8402b806203740438f2f00620374052808701e6037480784a3006242dc26f84d90bce00fc04380cf028a00ac148842507561fac7b181d11c8d041e308860d1ed103a616086550bce21141f78cdd10de035c0e484c91e0603a472240f381ae3c12073c37901cd03762f380190bce00c40d380f309c603747758ebd04423acc2ee860d038a21343cf8cdd03260ad48c48753093a1aa43558a45001a2ec4136909b020d037607984e3006202a403d8359093a128c2ee80dd1eea01647b58e470c1a318a06ec4e3093a128c8aa851306e200041ac8031021a03740918657025a3d32091c4e3093a128c8aa851306e200041ac8fb91cde3fd40e983e901361074091412d9f6a39ac7fa8fdf03a60fa420e8f1f02470554148410d8c1a077c7dc89ff1cdd037601881c50bba069c2e0884d0f4603743a7902906ae103410083e9094903ce01881a701e61e6c7748eeb1d7a07142a49029041e3aca079c031038e069c0798f731e5e3dc47ba85dd05821abc3068cd919ba133406b81671e0a085472340f3834e0b440e385dd038a03cc091860d03be3d447e6827f05823a8c10782931e46441c26687a1040a20ec086909700a208541ec81ff03c20f3c52e8b42824707142ee884d09de40a4096805106ad03ce0e38fcb1f923d343068a6281d3133410a40dd82464012037cfa90cae3eb202ccf710cae3dd2018c06f006217bc009805901e603740a5808481bb17bc0528109201e128c231801301ba03a430880130bde10941d587f306ee3334085cf0501ae3cba06ed00f0946029404f80dc81e717bc05281090c2203cc03d808481e7118c04e85d9002606f4074c09f0351016680784a3014a17bc009846313ce027c4f18059024a03762df80dd0caa3eac74b842507561fcc1bb8ffb1ee503762df8e951f5210941d587f306ee3fec7b8405993c6)) (q (ReplayFast.packedGroup 6 0xfc0ba80c480ff005408d800d007e04cc0d3807f023a3e8c7d88e651f723ed432b81930b8613ec4268029908a20ec81487f70051064e09981a700fe04747da803f1f72195c7a38e65001a3ec442287f701523edc4cd9172823b173c0d3807f001a00fc08e8fbd1cce3f047a48657109a40a40548fbf0392083a08ec1a700fe00fc09781a700fe00fc0c9916b217608c414d81a70239064e0c981671cd2058470941d59cb63a1c0ea8fa6832700540278005034e01fc01f819321f2071a0c9c133002a013c00685c1032626ac39941e5907e07e4224841d076505d629781f2802b173c00a4119801a46647df4015834e005400681e4802b003409980150232178c7d84119802a00fc09981a71f463ee477084a50c1e05d410a8fb4815f183c7f64063801a090a00ac063013e069c006801480c7069c03f800d007e036c05785dd018a02ec031822b034e01fc01f81190442058473b4119834e01fc01f84511fda1c5c0d5406380de003403182130231090e00a809e84573ef47e08ee3042b195c7f641e39cd6195c73740bb807e03140aa81e280c736e40378ed91d1237047d78e5f084a02ec8058cdb109a170428a8517089a1d5c62c8d2700c6382c19683e7102904660378e1d02323842109c3e101da17042288c591c1639d2057c00d015d084601981cc83cb014410a41798c22109439b91d0829f054c02291c9110504768f081e4823311441d7403f8b9e089401f89e3001a047408c8242823b00fc4f185bf026611ac0a78125034a084408e8655000e084c735400787be05e4003868d16c104762df8133024a0694108811d0427029c0a2411d826604940de811c834b10941ef89db1fce400201fc225007d068e0068fa482f305e4674403f8b9e00fa0c5c45108b100fe11580a5007d05f6260821282370134047403f801a04cc0d2803f1f623eec30888450b82077c3a68fd9109631644058233004300840c5403f834e11ac08d817d007e068a00fd00f003e42da01fc1a502fa00fc308884d0e7e36947158389099a1074224849d094212d4292864d0c520dd410286e30db108ce212901b071d068e2358fc31f8a0a3c7a5417d834a069c235811b026605f47da8fb30c2221144378233034613220d2c00d1f4a069c235811b034a3ea4124cfab051e3cf208dc4c112ee0a9c33f811b16f632920d2c1331f45068e1608f468337068c0cd81a4848f08940438f6e848711ac7df41838baa110c118916b1c0a18a40c181e4846b173423541e383c63e9a10cc5d50bc645ea0d8d0290e7e06c40fd40af802a02ba10ac015000907f646a84e6815b02b405383fe83cf40a40fd41e39fda3b920efcfed1dc507767f68eb2830b2f3c0c241d19f7a3f241758e6a83033eec0c08fc4839b091c0288a130406086418982b08363359c6b5419b840a06fc0e641418282002a015c02b1d790386357866d01c219aa074c0e9202504c63088f6281271144802402b831e00ac0498107886a07e2015c1310126002c01580fd8bca01ea015c107025a00ac28c8f630c223dcc06a8f70805700ac07e41779062280a049c18f01263d8c098c0a502ee185c09885db0156016439e8f6e826305dc0984179a05200e20bbcf750c1a04b2098c00b020e04b407ecef30e790366306873c8127002c0068f6d01fa02a42f285db01b2030c38a8091099a136c2248093078e19043fc82370f6a04b43088b65065e04c206cc0fd0bb602ac02c80d9025903f600680fd1ed900c60188f7281fb05dc07e8611025903f67ad8107025a1cf4228823b1ee63dac32a83df1ee220cc00e868d01f905de096861108a23bcc083800d1932336c423884d0b8240142b085390eb61ed481487fd145628c423c84ed04761e8c6ba903319e2023416d826906420d240bb8d870fc9041e2f185df1ec103c622880ca81ab195439e40cf93fa1272023c4c5019e184474f403d807a18340ee403d9ce6183c73040378af205ca005c03700163af430b8f6f08a200f402380cb8bb60f7c065404788a218447b18ae50e2e39f2020c1671c8d00f600582011ed500e63f987ff033500ae083803d0c1e3df2005c039001608040208ee101e23b9406a8ed7005601040238eeb006e00e41008ee101e23b943068ee91de2177c51281e281ab00e4005813a808f01041008039001600dc77080d5044a3b940238ed7005700ac0d840d5840201047708039006e3ba42ef8047044a3b948c085e9007e3b4400c865503cd011e2f4800b097246b4128824301aa3b940df81fd008e081410a8e768083080401c800b006e289407881d1008217a4217813b018a05e40e381ab00de00ac0aa417982f211441c44041806e00e410080f103a23ee47d9860d0bb610bc02041d1944a029421790b7201e133425181d71f6a3a3c7d18fb30bb6184439e887f0caa1ff47db82e92105072e78e86111e2906d6791860f1e2906c65128e7683573a5432b8e9882f3176c42387b503a23e9a088cfc30c1a3f2a078c00b015d00e601b80391c3e03c41008ee102f210bc110811100a22b946db8e77040a109451b4179814a06f4088c0ef1dad03c601c86171dc900e601b820100721144078811102f206ac2ed80ec83570f842dd860d03be2abc57287f503623a620bcc42f08a239bc735860d0cae0e22088c3bb216e403c26684a31366430a078c42f08a2) (ReplayFast.packedGroup 6 0x4ba00ac011026602fa008c0150022177435b8fb1006a001c7b58087045a0fe40c38e8e806b001c7b58087045a3ecc0038f6b006a03bc0894035800e039c7b54011802a001c2ee80111f6e04947b5884d0f3e40a401a81130386083c7a34035800e3dac1058fd100063992008c003002a00d404381c70bba21343cf8845026600440e88bbf044d00d600381330215005630b8007002a021c11a8f6a804f112404840158bca009c055807b014e00547d98fb1006603bc7324029800e042a013c5e5000e02a4055807b05223dac01980e6802b001c7bb8f791ef639242ee86570051001e003817b000e057c01385d30151001e04180270ba601a400a8007034e010c01a8f1b1e320f7c00a800722d606fc01385d300c2052477d4043801a001c01380151cf23c6c02182230d6e3c6421290f508a203d47534043802a001c0e58f1b1cf201b40d28f18807b02a47e2402d81563eda003c00d0106016c01385d3005a017c094801500da035c0038109014e18442f180270ba600f2003c0270ba604a400a810901ae009c2e98129000e01cc30880430bc606f40b34073834e1294732818b1dc1001e30880071e8d017e02d802d004e174c094807300be031401680a700f203c476b4079804e178c2e980d7007b3acc0d8803c80e7017c01680c501ee009c2f185d301ae45ac0df8007008601cc0f3803c80e702a47788166808703c470f4007a2d6069c85d9073050608c401385d3008601e471d841d1d6a001c0548f4e80bf01b40b8403d88a21ffc40680d310fd00b602d808300fe01b4013803d044603d4016805f00e6109487a8eb508a2022e3068eea80e739dc74c84510c1a0e2202fc22301ea00fc11180f5004e174c054805f1de100fe2df80f11ced00f601385e3007a01cc2e9808b0e020074054911b054600fc1c2871d062d022e03f80a1004e174c2f1808b084a031475a40a1804e174c2f1808b007a01cc2df80a10e02007425180a903a6446c28982a3234a1c7401f40a1804e174c2f1808b007a109401385d30152000c4f78ef081173a1c30880a91d2e0f7c045810d1d31022e00e84a3159e133485b407f804e01b42f180ab1f6e01fc11180f51dc2022c016c223026a00b40f6858a80ff009c0558fb70bc6174c01e8fa300e61844057819b054600fc1c2807f01173ee40ac80d880ff14c42cc407383b60a72036c6b7004d013e21284511951012622984d4804f028400680491f4a01247d48027009e3e8c2e780a904910126013817b0bba00540368f1b002a009c024803d02463c6478f85cf00e602a479083df016e032475381b51fd901b60138225004e012401e80b701ae173c09180bb025e067c0ef802700fe01b401e407f8152071c29683df037100d603f916b0462110c01a8ae280ff08c4071818280a718444238809108a408c228907d0116107405c9090804f01fc0298015217645ac11881db055a0cf404f802720e902c628981b880ff014c00a81a7217645ac3d5907280a701fc0298083802a0592029c00d00a6175c7fd4053802a05b4308801500a63c7c2e780a9002a3c8411380eb1df501ce32a806181523c82029c053007a018430885cf00db035c00180b080c3173c030865500d9018623580150139014e2ee85cf010600f4029812f0c2200547f680611e36058478c406180c23ef40398fb080c3058405740538b9e04bc029800301f1014e2e7812f01e6041410c806100a6000c7754061802a0342029c611108a212c4248873109e213439f85c110161d5435780e100a61ca437b86f5040a3f840f88061060a1b3436a823907621a4467382b909a2133c21087e4820b18442e7800303bd03ce00a821b0139020e01e81ab0c22173c7f680031ced01fe00a810880532134014884280a717546aa820d034100fe2e782b1045e076201ec03f0b9e005401e8053010a01fc35b801508d6003404e86551f7a478c7a6407f80a6005401e80850d6e04ba029c5cf001a014c07980fb002a0424029846b00b600540b28611020a0272029c03d002a020c042804f80a6013c03f40f9802a3c6c10c8ea6810703e4062801501a200540b680a9013a072404140f98d6e03ce01e80bb802a021203fc4350b5900f62e7803c80b700540b6403d807a0054122403d807e00f402d81bd1d321964079405b87c200f42df801500b606e4289900102c9016e1f0852f037100f602d8e1300b600f403f82251cd218440b0407f9cb6016e1f0803d0776005403f822502ce18440e5846b03023f140e487eb219e016c1d4407f807a08940ea846b0fd60bac7d5403d80fe02ec709803d02c239a205dc07f018a059a03fc1e5007f045c00ac5dd007e01fc09980bb0066005203fc5d300fd00ce7dc86571f6900562e780a1026602ec7d18133017600cc7d9803f1f72183400a8fed015f000c7704033802a00cc0578d9b039902be09980bb002a02dc770803f1f7202bc7d140bb8b9e02ea074c06f047611440a7851301d209d405c8150817702ec00a809f22d608c401381b2817702ec6cd8211002902ee03f80bb007e04ba05dc03f0c2e031400a8003001a02ec7718fed1f4902ee00a80030c2e01fc05d803f018a170462c880b01f23b5c1198e7681f31704405917b20f241f2058c1dd1e7901fe26082a721d61d040be82ab01f2049c05840158bba005408d807f002a))) (q (q (ReplayFast.packedGroup 6 0xec2dd807f074a1ff462c806900760f8488f407f8c2e00d404380c4808701fc01a8087008501fe306807b8c2e00347dd40358c2e001c01e86111ec6001c01e860d0056095c01a403d800e3dba01ad10d1ee9009e01380db0051009e0068169004e173401d8087015200d401e860d1ea2478c7e6403d80763d2c8f18fc4806b00340b48107004f00ec0e18087006a009c7dc81eb1f95009e01d81c3010e16ec307817103d63d340888fa9004e025a01ac00d0076070c2e580190156266c03d860d0c1e00d47a381491f6d00d601d81c300fe02d47d58035007901fe043819f006a3d2a03dc03b0386021c7dc8f51016a3f3201fc03f1f0501e6128915e80db01b4033406b9efe183c7ca40699f7218347d940658b9e019202ccecf0c1a3b52024c067204a099439081bb000201ca01dc0690092183401d8043801a3f0201dc0490076010c306807b011e01ac015806900b201e47dc85bb1b1e0f7c1ca4079807601ec047806b00d2022c02440598092183403481330135010e03480790086012602480790c2e3e3a024c00700d600ac03d8617007601240ff8237001a37646ea8ee51f76168c3d487a10ffa403441d807f038a16ec1cd83df032206b402c8edf09d614fc3048453089e20f44308be28093185c003803b04520814035802b00f600346ec8dd51dca3eec749804900ff3ecc099816480930d5c42b8d8f0ffa441c0e285bb07be0e6c8a48edf0c160f0c275853f084e1a2c087804880730d5c01c407b80a200ea03cc03b00eb019c310813a80e7019c12885e9202e36d2036c05521e501ae01d804d00d201ac30680091cdd01ae01d825700d603d4102804d017a019c7b78f8f1f763d2c0e2910706ae0b043ff88571f8a179403683df01fa3eca036c5bb09e901ae0c2803a80d3029401d40678332002a01dc03b000e019c04381310076001c12380678c2e0312032c1cf045e0a8201dc03b00c307bc0a0403b80c2185c308808100763e6485b84cd201e128c00681d71f3900ee4f3803a80c3185c7c281f500b63e042dd800d1f060f7c0308ec914561fd47f8821d0751018672780a7001a3e0c02d8f811f0a07d41ef8e7f084a382c3f587f713b613340618f8722e63cca02dc1330229016636d8d8e80a7184400a40438c1a3e5201fc0071eca021c7d7403587be175c02a918c804f1d3c02a83a4804325dc260869d1519006e2dd81f9029a20fa00ac00d002300d42ee80150036009c00884ef1dc5004600a8011004e210c41d884d205217043a78020806b006c0738027802a006c0438fc10cae3ef401380351f75009e00a801b004e3b8c0438fc10cb23efc32b8fbd0476004400a816d098225dc3a084db09c2144c2908399007e3a44667887d0512321c1c380cd02a100fe1c78fff032d009e00a801b010e3f0432b8fbd004e00d601a816c804f005400d80871f82195c7de8fbb004e3a44018816c804f004400a801b010e3f0432b8fbd0416012c0b687410012144c733838f07963f4200dc015000e3db200ac0110bc6460c013801b002a021c0218205007e25dc3a08153072e06cc072843e8087009c00d8011002a010c260887d051206543cf80388087021c01fc0ab0136196404e40358a5e1d02013c0150022006c30b865d010e009c06d87410a2600fc01a8043002702ac009403f804e1d0428980db0cba00fc1058043000639a409b84c28087082c80081790efe074c1ee854306461474256403f810e3a6432c80ab1d2d00d601f8e92804f009c0438f230cb202ac790402783523ab43ce8c591016035c1198f4a8037185c0088015004e006c01a8007008a01840218ee702c63acc054828f1dd1010e0088015004e178c00d8843201a170401a805b014e39ac2f18843107640348c7917e8083450480a40358bc6210c80680351d26082c6ba8fd11dca000c734403581b600d40218e77052202a474b80031c26070c05a8e7a804f00442f1801b0b8231640138f1d15da3f0a013c0110036005401385e3008202fc11d8d75040a014a020c0110bc6029c0b380150bc6210c80687612029009e2f18843201a037401380358bc621147ec88470f6a170440580990ffa08ec6ba8451012628ac83e9033035e07ec0cb8209040e023429c856707ba0f6c1a482db1a6e34cc3f240278bc6210c80685c10eaa009c01a8042804f178c421900d000e051c80a401b802200540438155004e01640f18087038e07a402081ab008a054c00181770442144c293823b01d2006c1c0830302e60f4202cc087038e178c1f080ed026e11243d488550bca0f32020c20b084a4522013c015010e047a00ac0150bc6001c008802b0006010200ac011002a009c0148007005600c60a980030479009e003802b0bc6016401882251ede029c723802701d9005630b8011000e39f40328f6f084a00a4003802b12ee000c26680151c8d01960038e7d00b208940d28f6e80c3054c2f188470f6a170404c823b1aea40cc102830300ea0f4405c808880bf02540638299027d016e0e183e100d6103a021c5e3108640342e0880b0eaa082c3ca83af084a019403391d11fa206540e0844b018214f419485b5102900d6105842500ce037c0ca40159b9a430414540118022005477080070056021c2778033005b056401640158022005401a800709de00aa01ac011000e00ac04386b70b9a) (ReplayFast.packedGroup 6 0x1c043802c805300340148fbd0002001c043801d0066009c015c04d002d00a60008007010e00740198027009a003432b80171f81009e00e8001000e021c009800d004e197432b80330442017c7e04027804e00a40008007010e02ac77840298002001c043800d00523f0432c8ec3023100a6009801d0072114404180810109009e00e8001000e021c009800d0066088402f8fbc803b035c0008133000e021c00e86571e45007609986b71e3d001e00e8001000e3dac09980290001007600e8001000e00ac01d82572232004c73e83df00ed00760008007005600ec12b91190026007473e40138c2e01ec01c80270d6e3ecc011803d004e00040438012804f00e4000803d010e055402180550f3e009c425807b1f8607141ef804100c9010e000803d010e00e47e38fc31f6604cc78e81c5000900f601e800080770004003818e80731774000401780720002002c657009500060008043002e17a4444400180760014000809d0bbe0912002c001000a00ec30b8164800b003401d816d00a202940e380050076005c007806d017d00060228001002e010c8128dbd04a201240db82b0808b04ec00b403b8076000400b8045008605ac2e185d50ba6003400b8043204a36f403982510562080c0db8ffd0942015c0fe40458076000400b8db7008600ec00080170706087c039403b8086005c01d807906b606ea021c067002f00347c68047014a176c35b8f911f2a195c02187fd0c2e3e3c031804501ea44dc1818257002e0f8c02c84cd0942144c03482290e161b7c3228bd1027202ca031c6171f1e01f402280479f16176c03f804700fe0f840318ecb01ea185c7c781b90a2601ac038407f80c63b2c03ec04d0012394203bc0b100d501c61148e8080c7185c7c7805f88a2020202bc5a7093e128425a86d280a7014c0068f9f0c2e3e3c02b805b80063b2a029cf3b001a3e7c30b8f8f1cb2014c02d8f9a80b3176c044405380a63a1421283e100d6144c0dc805880af04042ed84bf093a015c24f405b8b9a035c3d38f1280a73cec06b800b1e25012e208804e803f00347a44011800e00447b1401b801a018400d804b1f1a007c7c5404b814a021c01fc007025a014c7b1401d884a016200dc05b028203ec01f801d046a006a00ec01d008a3e3a00dc5cd0f4e403c2588ff3216e0034025801b09ce052c18885a102ba02b4571403f801a02943628025007d016e100807d000e01c202bc4cd0a26016a022c5cd01521adc7c88ecb1f26177c03f401b801a403c85b801b0962139a01bc07d00e100c600a8fa6804b00547c6400b813e054c0228031097612d4005802500ee00dc0b78660806f01140a9809f006212ec25a800b004a01dc83a800307a21b4409f819d016607dc1ae8056804b011402f400b806212d425d809f02a601140a2800b006e018c03b8025019a2b9c1cc833b0a4e08a40a74063806200dc25a808b045205140318335239d018e0318882811712d40a98045027e018e2938660806f011401884b5097600340a980370732149c418814b0941002e03180450016418401d8231070a05fa01bc1b3091e0e5a018c08f0062022c0a98ccf047a00dc114808c811f085c01bc87d199e0bdc04f8153008a00dc0d983970122123c09f812b093900de01b8153048100de807887d0676053c2908527199e027c0068153008a029c012812100ee0e6459f848d006e055c04783d106c2191201bc31b006d02460a980450366023404a8d4b208e0e1475b408fa1361912018c87d199e0bdc04f8031047e3684199815a811b01140d980250009022e022823f02a621f41c08333006d006e293816f2155005600d80148023006c00840898036277a041c01b01fd020600d80ca80ff006c06a407580360b52036c01b0e7901ae00d900080bb006c02e406980361632032c01b22fd016e00d8b6480b3006c75a405580362132027c01b1085011e00d8166806f050c01b813c8087006c2e0403b8b9e414c1178065034100d60f7800a804f006c42240238036460a00ec007010e00aa00dc00d003a009c7c68075003a006c30881a2803b006c013803b0b7600d41f08043003a101c1d387eb0fee0f142668023216e07d2011c03b006a0f8400d801d080e0e9c3f5874d0b761fdc1e280470206008c0df85e91a123fec0054047806a00ec1f0801b003a101c1d387eb1096112402183bb0c22100c01385bb1e6615542f48d0904b606fc8448642803b010c01d803507c2006c30880270b76111455784a30fea403441d80471e8a3ccc00e85e91e863fec5d58f2c808f006c01a803b0b7632a421284450946010c30686110806035c027900f008e033c78b404f8036009c80781f48087029400d860d004e010c0338f948087010c1118217006a006c3068403004e00ec2dd807501ea3a1402780588087088c2fb4035806a05040f780358036183401380351f36006c30680271e76100c09980d721bd00d6052801b0c22009c02d8f80803700d40a0801a806b173c186801b803600d4013822500d5006e00d80750069006e0368055004e006c5078f8a8037009c01d801b001a3e3201acf8f004f009c30b804302663c740138043006a021c099860d1e45010e021805100fd010e034860f0c1a010c30b8fb30c2e00ec01a85bb07c23e9c4f983a480d3185c01a80871f8e010c30b8035010e)) (q (ReplayFast.packedGroup 4 0x162ed818d0282006c00080051dde02ac0044005800606340a080231f15000e100801b0006014c35b8f910cae00140918f8f001e1734009807500b5000e00a800f0bc6001409185cd0d6e006c000806f006201d40018ed6800b080400586b7003600040078009000a39447bf810701de3e3a009c2010b9a177c0548f92800b04cc2f180151f5a3c5472d8fa903860012007c201000d002e0058013001e00d2009c00b014600d2005c00b006e3d6a005c001007d002603780151f2a195c7c84007800200340128fa48003002c00086b70039000600580171f6a002400c8001000e021c0098039015608b403640178032002402f80128013002400580010032001c04380391dce1adc77080ab1de2008a004c04d0016006400480071e9a1adc00b8f46803b00247a6400b803e002c003801d00120004043801300723d4473d865700b9007e00e8007001200e400f804f03123bea00fc00700120004043801e803b001c0048001010e007400fc6571ea1007600e80070012000401c804f201a2efc77d401d826600247a34019803e00260008039001201540288357000d00260168027001a00240b6802b000d002600980290e82144c016801d001a009c0268009136601ac0008007010e006400b81e11d22008488c829f005d00b6014801d0002) (ReplayFast.packedGroup 2 0x100c2001a000c005001a0004008806100163e4c2ef80031f160024011400b800a0034000801100c2086c7ad4009800a0034000801100c23d6c2e7801b01523bba002c005002a002400180011f46178c0114009803600047ed80ab00dd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28658 : (runProg 6 (evenMask 217) (s28658,get4 s28658 0) p28658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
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
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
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
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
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
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  intro h9 h25 h50 h52 h66 h75 h77 h89 h105 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s28658 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1093 u117 117),Z4764,(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨(R Z1870 u116 116),Z5455,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2647 52),Z6600,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,⟨(R u96 Z1242 96),Z4955,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z5631,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2997 u121 121),(R (R Z6960 u25 25) u89 89),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u9 Z515 9),Z4186,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1463,Z5080,Z1463,Z1463⟩,⟨(R u112 Z2274 112),Z5954,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u118 Z3189 118),Z7202,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4482,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1643 96),Z5318,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),Z6350,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3452,Z7568,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3707,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1127,Z4819,Z1127,Z1127⟩,⟨Z1928,Z5493,Z1928,Z1928⟩,⟨(R u118 Z2779 118),Z6738,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z340,Z3974,Z340,Z340⟩,⟨Z1350,Z4974,Z1350,Z1350⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z5687,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z3044,Z7034,Z3044,Z3044⟩⟩,⟨⟨Z606,Z4254,Z606,Z606⟩,⟨(R u32 Z1521 32),Z5119,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 (R u77 Z2328 77) 105),Z6020,(R u105 (R u77 Z2328 77) 105),(R u105 (R u77 Z2328 77) 105)⟩,⟨(R u119 Z3255 119),(R (R Z7246 u25 25) u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z932 u66 66),Z4606,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1712,Z5351,Z1712,Z1712⟩,⟨(R u112 Z2474 112),Z6404,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3498,Z7611,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3764,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1173 u55 55),Z4907,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u118 Z1966 118),Z5551,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z6777 u75 75),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z378,Z4038,Z378,Z378⟩,⟨Z1380,Z5012,Z1380,Z1380⟩,⟨(R u105 Z2172 105),Z5764,(R u105 Z2172 105),(R u105 Z2172 105)⟩,⟨(R Z3103 u116 116),Z7087,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4322,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1559 96),Z5193,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),Z6068,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3331,(R Z7335 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z990,Z4694,Z990,Z990⟩,⟨(R (R Z1787 u3 3) u33 33),Z5381,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z6459,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3531,(R (R Z7704 u25 25) u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3831,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1201,Z4934,Z1201,Z1201⟩,⟨(R u119 Z2013 119),Z5601,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2956,Z6821,Z2956,Z2956⟩⟩,⟨⟨(R u9 Z469 9),Z4114,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1424 32),Z5046,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2227 105),Z5817,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3131,(R (R Z7118 u25 25) u89 89),Z3131,Z3131⟩⟩,⟨⟨Z741,Z4418,Z741,Z741⟩,⟨(R u96 Z1602 96),Z5241,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),Z6164,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3390,Z7499,Z3390,Z3390⟩⟩,⟨⟨(R Z1038 u116 116),Z4743,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1822,Z5413,Z1822,Z1822⟩,⟨(R u49 Z2590 49),(R (R Z6526 u25 25) u89 89),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3665,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1100,Z4770,Z1100,Z1100⟩,⟨(R (R Z1893 u5 5) u33 33),Z5465,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u52 (R Z2651 u50 50) 52),Z6705,(R u52 (R Z2651 u50 50) 52),(R u52 (R Z2651 u50 50) 52)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3875,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1307,Z4959,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z5637,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3006,Z6973,Z3006,Z3006⟩⟩,⟨⟨Z522,Z4202,Z522,Z522⟩,⟨(R (R Z1489 u13 13) u25 25),Z5093,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u112 Z2281 112),Z5964,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3207,Z7212,Z3207,Z3207⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4502,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1647 96),Z5328,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),Z6361,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3458,Z7577,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z174,Z3715,Z174,Z174⟩,⟨(R u118 Z1131 118),Z4843,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1945 u54 54),Z5508,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6746,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z345,Z3990,Z345,Z345⟩,⟨(R Z1354 u89 89),Z4982,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2154,Z5702,Z2154,Z2154⟩,⟨(R Z3049 u121 121),Z7044,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z617,Z4270,Z617,Z617⟩,⟨(R u32 Z1531 32),Z5132,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u77 Z2336 77),(R Z6039 u75 75),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7290,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z941,Z4638,Z941,Z941⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5357,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),Z6410,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3505,(R (R Z7640 u25 25) u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3771,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,Z4915,Z1180,Z1180⟩,⟨Z1977,Z5564,Z1977,Z1977⟩,⟨Z2840,Z6796,Z2840,Z2840⟩⟩,⟨⟨Z386,Z4054,Z386,Z386⟩,⟨Z1404,Z5018,Z1404,Z1404⟩,⟨Z2182,Z5773,Z2182,Z2182⟩,⟨Z3107,Z7095,Z3107,Z3107⟩⟩,⟨⟨Z690,Z4346,Z690,Z690⟩,⟨(R u32 Z1573 32),Z5202,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),Z6104,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3339,(R (R (R Z7344 u25 25) u75 75) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u52 Z999 52),Z4718,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1796,Z5385,Z1796,Z1796⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),Z6484,(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u97 97) 113) u117 117) u121 121)⟩,⟨Z3564,(R (R Z7730 u25 25) u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z275,Z3847,Z275,Z275⟩,⟨(R u32 Z1212 32),Z4938,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,Z5610,Z2021,Z2021⟩,⟨Z2965,(R (R Z6831 u25 25) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z478,Z4130,Z478,Z478⟩,⟨(R u32 Z1431 32),Z5058,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2242,Z5837,Z2242,Z2242⟩,⟨Z3147,(R (R Z7126 u25 25) u89 89),Z3147,Z3147⟩⟩,⟨⟨(R Z748 u13 13),Z4434,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1606 96),Z5258,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2406 48),Z6224,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3395,Z7511,Z3395,Z3395⟩⟩,⟨⟨Z1042,Z4750,Z1042,Z1042⟩,⟨(R u52 Z1834 52),Z5417,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z6532 u25 25) u89 89),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3674,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1116,Z4775,Z1116,Z1116⟩,⟨Z1899,Z5474,Z1899,Z1899⟩,⟨(R u49 Z2700 49),Z6719,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z329,Z3879,Z329,Z329⟩,⟨Z1325,Z4966,Z1325,Z1325⟩,⟨(R u112 Z2073 112),Z5652,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3020,(R (R Z6983 u25 25) u89 89),Z3020,Z3020⟩⟩,⟨⟨Z531,Z4218,Z531,Z531⟩,⟨(R u77 Z1502 77),Z5102,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2292,Z5977,Z2292,Z2292⟩,⟨(R Z3235 u55 55),Z7219,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4546,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5333,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2464 48),Z6365,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3465,(R (R Z7585 u25 25) u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z184,Z3735,Z184,Z184⟩,⟨(R u118 Z1140 118),Z4861,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1954,Z5514,Z1954,Z1954⟩,⟨(R u119 Z2819 119),(R (R Z6753 u25 25) u89 89),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z349,Z4006,Z349,Z349⟩,⟨(R Z1358 u89 89),Z4990,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u105 Z2164 105),Z5713,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3075,(R Z7056 u75 75),Z3075,Z3075⟩⟩,⟨⟨(R u77 Z652 77),Z4286,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1535 32),Z5151,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u105 (R u77 Z2340 77) 105),Z6054,(R u105 (R u77 Z2340 77) 105),(R u105 (R u77 Z2340 77) 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7318 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z967,Z4662,Z967,Z967⟩,⟨(R Z1759 u97 97),Z5363,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2482 112),Z6418,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3517,(R (R Z7688 u25 25) u89 89),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3794,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u119 Z1187 119),Z4923,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1990,Z5583,Z1990,Z1990⟩,⟨(R u119 Z2876 119),(R (R Z6807 u25 25) u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z403,Z4070,Z403,Z403⟩,⟨(R (R Z1410 u75 75) u89 89),Z5023,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2206,Z5784,Z2206,Z2206⟩,⟨Z3112,Z7104,Z3112,Z3112⟩⟩,⟨⟨Z697,Z4374,Z697,Z697⟩,⟨(R u32 Z1578 32),Z5218,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),Z6122,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3359,(R (R (R Z7352 u25 25) u75 75) u89 89),Z3359,Z3359⟩⟩,⟨⟨Z1017,Z4733,Z1017,Z1017⟩,⟨(R Z1813 u97 97),Z5394,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2556 113),(R (R Z6498 u25 25) u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3572⟩⟩,⟨⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R u32 Z1219 32),Z4942,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2030,Z5617,Z2030,Z2030⟩,⟨Z2984,Z6853,Z2984,Z2984⟩⟩,⟨⟨Z504,Z4146,Z504,Z504⟩,⟨(R u96 Z1445 96),Z5065,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),Z5852,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7143,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u77 Z766 77),Z4450,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u32 Z1630 32),Z5279,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2411 48),(R Z6246 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3427,(R (R Z7519 u25 25) u89 89),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4754,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1848,Z5423,Z1848,Z1848⟩,⟨(R u52 Z2633 52),Z6540,(R u52 Z2633 52),(R u52 Z2633 52)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨Z158,Z3682,Z158,Z158⟩,⟨Z1122,Z4782,Z1122,Z1122⟩,⟨(R (R Z1922 u97 97) u117 117),Z5483,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u118 Z2774 118),Z6734,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z333,Z3883,Z333,Z333⟩,⟨Z1333,Z4970,Z1333,Z1333⟩,⟨(R u105 Z2110 105),Z5669,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3031,(R (R Z6991 u25 25) u89 89),Z3031,Z3031⟩⟩,⟨⟨Z588,Z4234,Z588,Z588⟩,⟨(R u77 Z1512 77),Z5109,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R (R Z2318 u13 13) u41 41),Z5992,(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3250,(R (R Z7238 u25 25) u89 89),Z3250,Z3250⟩⟩,⟨⟨Z924,Z4578,Z924,Z924⟩,⟨(R u96 Z1655 96),Z5343,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2469 48),Z6392,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3491,Z7589,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3760,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1149,Z4903,Z1149,Z1149⟩,⟨Z1959,Z5542,Z1959,Z1959⟩,⟨(R u119 Z2823 119),(R Z6767 u75 75),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z353,Z4022,Z353,Z353⟩,⟨Z1369,Z5001,Z1369,Z1369⟩,⟨(R u105 Z2168 105),Z5737,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3094,Z7082,Z3094,Z3094⟩⟩,⟨⟨(R u77 Z660 77),Z4302,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1549 96),Z5181,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),Z6061,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3320,(R Z7330 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z985,Z4678,Z985,Z985⟩,⟨(R (R Z1763 u66 66) u97 97),Z5374,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2487 112),(R (R Z6449 u25 25) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3525,(R (R Z7696 u25 25) u89 89),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z261,Z3823,Z261,Z261⟩,⟨(R u119 Z1192 119),Z4928,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2004,Z5597,Z2004,Z2004⟩,⟨(R u49 Z2904 49),Z6817,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u13 13) u25 25) u41 41),Z4090,(R (R (R (R u9 Z429 9) u13 13) u25 25) u41 41),(R (R (R (R u9 Z429 9) u13 13) u25 25) u41 41)⟩,⟨(R u32 Z1414 32),Z5035,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2217 105),Z5788,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3118,Z7109,Z3118,Z3118⟩⟩,⟨⟨(R u77 Z705 77),Z4390,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1582 32),Z5236,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),Z6133,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3384,(R Z7375 u75 75),Z3384,Z3384⟩⟩,⟨⟨Z1027,Z4738,Z1027,Z1027⟩,⟨Z1818,Z5402,Z1818,Z1818⟩,⟨(R u52 (R u49 Z2577 49) 52),(R (R Z6503 u25 25) u89 89),(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩,Z3613⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3858,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1235 96),Z4946,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),Z5624,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2993 u121 121),(R (R Z6906 u25 25) u89 89),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4162,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1452 96),Z5072,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),Z5869,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3179 u54 54),Z7170,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4466,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1637 32),Z5301,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2431 112),(R Z6262 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3436,Z7528,Z3436,Z3436⟩⟩,⟨⟨Z1071,Z4760,Z1071,Z1071⟩,⟨(R Z1865 u116 116),Z5434,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 Z2637 52),Z6568,(R u52 Z2637 52),(R u52 Z2637 52)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1094 u117 117),Z4767,(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨Z1871,Z5456,Z1871,Z1871⟩,⟨(R u52 Z2648 52),Z6620,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z309,Z3869,Z309,Z309⟩,⟨(R u96 Z1244 96),Z4956,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z5632,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2999,Z6961,Z2999,Z2999⟩⟩,⟨⟨(R u9 Z516 9),Z4190,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1466,Z5082,Z1466,Z1466⟩,⟨(R u112 Z2275 112),Z5956,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3191,Z7203,Z3191,Z3191⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4486,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1644 96),Z5319,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z6354,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3454,Z7569,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3708,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u118 Z1128 118),Z4828,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1929,Z5497,Z1929,Z1929⟩,⟨(R u118 Z2780 118),Z6739,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z342,Z3978,Z342,Z342⟩,⟨Z1351,Z4978,Z1351,Z1351⟩,⟨Z2136,Z5692,Z2136,Z2136⟩,⟨(R Z3046 u121 121),Z7040,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z613 u75 75),Z4258,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u32 Z1522 32),Z5120,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u105 Z2332 105),Z6032,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3260,(R (R Z7247 u25 25) u89 89),Z3260,Z3260⟩⟩,⟨⟨(R Z933 u66 66),Z4614,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1723,Z5353,Z1723,Z1723⟩,⟨(R u112 Z2475 112),(R (R Z6406 u25 25) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3500,(R (R Z7633 u25 25) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3765,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1175,Z4911,Z1175,Z1175⟩,⟨(R u118 Z1969 118),Z5552,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6793,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z379,Z4042,Z379,Z379⟩,⟨(R Z1383 u25 25),Z5013,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2177,Z5765,Z2177,Z2177⟩,⟨(R Z3104 u116 116),Z7092,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4330,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1560 96),Z5196,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),Z6092,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3333,(R Z7340 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z992,Z4702,Z992,Z992⟩,⟨(R (R Z1788 u3 3) u33 33),Z5382,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u113 Z2506 113),Z6460,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3533,(R (R Z7709 u25 25) u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3835,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1203 32),Z4935,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2015 119),Z5602,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2958,Z6828,Z2958,Z2958⟩⟩,⟨⟨Z471,Z4118,Z471,Z471⟩,⟨(R u32 Z1425 32),Z5053,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2229 105),Z5822,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3134,(R (R Z7119 u25 25) u89 89),Z3134,Z3134⟩⟩,⟨⟨Z742,Z4422,Z742,Z742⟩,⟨(R u96 Z1603 96),Z5249,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),Z6182,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3392,(R (R Z7501 u25 25) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R Z1039 u116 116),Z4744,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u52 Z1828 52),Z5414,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u49 Z2591 49),(R (R Z6528 u25 25) u89 89),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3668,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,Z4771,Z1101,Z1101⟩,⟨(R (R Z1894 u5 5) u33 33),Z5466,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u52 (R Z2652 u50 50) 52),Z6708,(R u52 (R Z2652 u50 50) 52),(R u52 (R Z2652 u50 50) 52)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3876,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1321,Z4960,Z1321,Z1321⟩,⟨(R u112 Z2067 112),Z5641,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3009,Z6974,Z3009,Z3009⟩⟩,⟨⟨(R u9 Z524 9),Z4206,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R Z1490 u13 13),Z5095,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2285 112),Z5973,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,Z7215,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4506,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1648 96),Z5330,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2460 48),Z6362,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3460,(R (R Z7578 u25 25) u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z175,Z3716,Z175,Z175⟩,⟨(R u118 Z1134 118),Z4846,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1948 u54 54),Z5511,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6747,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z346,Z3994,Z346,Z346⟩,⟨(R Z1355 u89 89),Z4983,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2156,Z5704,Z2156,Z2156⟩,⟨(R Z3051 u121 121),Z7045,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u77 Z646 77),Z4274,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1532 32),Z5138,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u77 Z2337 77),Z6046,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7291,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4642,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5359,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),Z6412,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3506,(R (R Z7641 u25 25) u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3773,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u119 Z1181 119),Z4918,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1978,Z5566,Z1978,Z1978⟩,⟨(R (R Z2864 u54 54) u55 55),Z6797,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z391,Z4058,Z391,Z391⟩,⟨(R (R Z1407 u75 75) u89 89),Z5020,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2188,Z5777,Z2188,Z2188⟩,⟨Z3108,(R (R Z7096 u25 25) u89 89),Z3108,Z3108⟩⟩,⟨⟨(R Z693 u13 13),Z4358,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u32 Z1575 32),Z5212,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),(R Z6108 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3351,(R (R (R Z7345 u25 25) u75 75) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R u52 Z1005 52),Z4722,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1798,Z5389,Z1798,Z1798⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6488,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3566,(R (R Z7731 u25 25) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z283,Z3849,Z283,Z283⟩,⟨(R u32 Z1215 32),Z4939,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2022 119),Z5612,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2967 u50 50),(R (R Z6836 u25 25) u89 89),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,⟨(R u32 Z1432 32),Z5059,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),Z5841,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7127 u25 25) u89 89),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z749,Z4438,Z749,Z749⟩,⟨(R u96 Z1607 96),Z5259,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),Z6228,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3397,(R (R Z7512 u25 25) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z1044,Z4751,Z1044,Z1044⟩,⟨Z1840,Z5418,Z1840,Z1840⟩,⟨(R u113 Z2615 113),Z6533,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3675,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1117 u54 54),Z4776,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5476,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u118 Z2771 118),(R (R Z6720 u25 25) u89 89),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z330,Z3880,Z330,Z330⟩,⟨Z1327,Z4967,Z1327,Z1327⟩,⟨(R u112 Z2074 112),Z5664,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3021,(R (R Z6984 u25 25) u89 89),Z3021,Z3021⟩⟩,⟨⟨(R Z537 u3 3),Z4222,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u77 Z1506 77),Z5105,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2295,Z5980,Z2295,Z2295⟩,⟨(R Z3236 u55 55),Z7226,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4550,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5334,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2465 48),Z6366,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3467,(R (R Z7586 u25 25) u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z185,Z3756,Z185,Z185⟩,⟨(R u118 Z1141 118),Z4867,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1955,Z5520,Z1955,Z1955⟩,⟨(R u119 Z2820 119),Z6754,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z350,Z4010,Z350,Z350⟩,⟨Z1359,Z4992,Z1359,Z1359⟩,⟨(R u105 Z2165 105),Z5714,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3081,(R (R (R Z7057 u25 25) u75 75) u89 89),Z3081,Z3081⟩⟩,⟨⟨(R u77 Z653 77),Z4290,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1546 96),Z5158,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2341 77),(R (R Z6057 u25 25) u89 89),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7320 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z968,Z4666,Z968,Z968⟩,⟨(R (R Z1760 u66 66) u97 97),Z5369,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),Z6440,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3519,(R (R Z7689 u25 25) u89 89),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3797,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1188,Z4924,Z1188,Z1188⟩,⟨Z1995,Z5586,Z1995,Z1995⟩,⟨(R u118 Z2882 118),Z6808,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z404,Z4074,Z404,Z404⟩,⟨(R Z1411 u75 75),Z5028,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2209,Z5785,Z2209,Z2209⟩,⟨Z3114,Z7105,Z3114,Z3114⟩⟩,⟨⟨(R u77 Z702 77),Z4378,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u32 Z1579 32),Z5225,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),(R (R Z6126 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,(R Z7353 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z1018,Z4734,Z1018,Z1018⟩,⟨(R Z1814 u97 97),Z5396,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2557 113),(R (R Z6500 u25 25) u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩⟩,⟨⟨⟨Z293,Z3855,Z293,Z293⟩,⟨(R u32 Z1221 32),Z4943,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),Z5618,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2985,Z6862,Z2985,Z2985⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4150,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1446 96),Z5067,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),Z5859,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,Z7144,Z3158,Z3158⟩⟩,⟨⟨(R Z775 u75 75),Z4454,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1631 32),Z5288,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z6250 u25 25) u75 75) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3432,(R (R Z7520 u25 25) u89 89),Z3432,Z3432⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4757,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1851,Z5424,Z1851,Z1851⟩,⟨(R u52 Z2634 52),Z6560,(R u52 Z2634 52),(R u52 Z2634 52)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨Z159,Z3684,Z159,Z159⟩,⟨Z1124,Z4803,Z1124,Z1124⟩,⟨(R (R Z1923 u97 97) u117 117),Z5487,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u118 Z2775 118),Z6735,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z334,Z3884,Z334,Z334⟩,⟨Z1347,Z4971,Z1347,Z1347⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5671,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3032,Z6999,Z3032,Z3032⟩⟩,⟨⟨Z590,Z4242,Z590,Z590⟩,⟨(R Z1514 u89 89),Z5111,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R Z2319 u13 13),Z5994,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u119 Z3251 119),(R (R Z7239 u25 25) u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z927,Z4582,Z927,Z927⟩,⟨(R u96 Z1656 96),Z5344,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2471 48),Z6396,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3493,Z7596,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3761,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1160,Z4904,Z1160,Z1160⟩,⟨(R u118 Z1960 118),Z5543,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u119 Z2832 119),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z354,Z4026,Z354,Z354⟩,⟨Z1370,Z5002,Z1370,Z1370⟩,⟨(R u105 Z2169 105),Z5747,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R Z3099 u116 116),Z7083,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u77 Z664 77),Z4306,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1556 96),Z5182,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z6062,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3322,(R Z7331 u75 75),Z3322,Z3322⟩⟩,⟨⟨Z986,Z4682,Z986,Z986⟩,⟨Z1765,Z5375,Z1765,Z1765⟩,⟨(R u49 Z2495 49),(R (R Z6450 u25 25) u89 89),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3527,(R (R Z7697 u25 25) u89 89),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z262,Z3827,Z262,Z262⟩,⟨(R u119 Z1193 119),Z4929,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2006 119),Z5598,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2916 u25 25) u41 41),(R (R Z6818 u25 25) u89 89),(R (R Z2916 u25 25) u41 41),(R (R Z2916 u25 25) u41 41)⟩⟩,⟨⟨Z459,Z4094,Z459,Z459⟩,⟨(R u32 Z1418 32),Z5036,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2218 105),Z5813,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3120,Z7110,Z3120,Z3120⟩⟩,⟨⟨Z715,Z4402,Z715,Z715⟩,⟨(R u96 Z1599 96),Z5238,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),Z6134,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3385,(R (R Z7490 u25 25) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z1029,Z4740,Z1029,Z1029⟩,⟨Z1819,Z5406,Z1819,Z1819⟩,⟨(R u52 (R u49 Z2578 49) 52),(R (R Z6504 u25 25) u89 89),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩,Z3614⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3859,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1236 96),Z4951,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),Z5625,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2994 u121 121),(R (R (R Z6921 u25 25) u75 75) u89 89),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4166,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1456 96),Z5074,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),Z5870,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3181,(R (R (R Z7177 u25 25) u75 75) u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4470,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1638 32),Z5309,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2432 112),(R Z6284 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3437,Z7530,Z3437,Z3437⟩⟩,⟨⟨Z1082,Z4761,Z1082,Z1082⟩,⟨(R Z1867 u116 116),Z5435,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2638 52),Z6569,(R u52 Z2638 52),(R u52 Z2638 52)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3661,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z4768,Z1095,Z1095⟩,⟨Z1873,Z5457,Z1873,Z1873⟩,⟨(R u52 (R Z2649 u50 50) 52),Z6624,(R u52 (R Z2649 u50 50) 52),(R u52 (R Z2649 u50 50) 52)⟩⟩,⟨⟨Z310,Z3873,Z310,Z310⟩,⟨(R u96 Z1245 96),Z4957,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z5633,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3003,Z6970,Z3003,Z3003⟩⟩,⟨⟨Z518,Z4194,Z518,Z518⟩,⟨Z1481,Z5089,Z1481,Z1481⟩,⟨(R u112 Z2279 112),Z5960,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u118 Z3201 118),(R (R Z7204 u25 25) u89 89),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4490,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1645 96),Z5320,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),(R (R Z6357 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3455,Z7570,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z172,Z3710,Z172,Z172⟩,⟨Z1129,Z4831,Z1129,Z1129⟩,⟨Z1931,Z5498,Z1931,Z1931⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6740,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z343,Z3982,Z343,Z343⟩,⟨Z1352,Z4980,Z1352,Z1352⟩,⟨Z2150,Z5694,Z2150,Z2150⟩,⟨(R Z3047 u121 121),Z7041,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z614 u75 75),Z4262,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1523 32),Z5126,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u105 Z2333 105),Z6035,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3264,Z7248,Z3264,Z3264⟩⟩,⟨⟨(R Z934 u66 66),Z4618,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5354,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z6408 u25 25) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3501,(R (R Z7634 u25 25) u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3767,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1177,Z4912,Z1177,Z1177⟩,⟨(R u118 Z1970 118),Z5559,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6794,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z380,Z4046,Z380,Z380⟩,⟨Z1385,Z5014,Z1385,Z1385⟩,⟨Z2178,Z5767,Z2178,Z2178⟩,⟨Z3105,Z7093,Z3105,Z3105⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4334,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1561 96),Z5198,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),Z6096,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3335,(R Z7342 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R u52 Z993 52),Z4706,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R (R Z1789 u3 3) u33 33),Z5383,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u113 Z2510 113),Z6462,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3536,(R (R Z7710 u25 25) u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3839,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z4936,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u119 Z2019 119),Z5608,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2959,(R (R Z6829 u25 25) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z472,Z4122,Z472,Z472⟩,⟨(R u32 Z1426 32),Z5056,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,Z5832,Z2232,Z2232⟩,⟨Z3135,(R (R Z7120 u25 25) u89 89),Z3135,Z3135⟩⟩,⟨⟨(R Z745 u13 13),Z4426,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1604 96),Z5252,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),(R (R Z6190 u25 25) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3393,Z7503,Z3393,Z3393⟩⟩,⟨⟨(R Z1040 u116 116),Z4745,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1832 52),Z5415,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z6529 u25 25) u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3670,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1103,Z4773,Z1103,Z1103⟩,⟨(R (R Z1896 u5 5) u33 33),Z5472,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2698 49),Z6712,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3877,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1322,Z4961,Z1322,Z1322⟩,⟨(R u112 Z2070 112),Z5642,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3015,Z6981,Z3015,Z3015⟩⟩,⟨⟨(R u9 Z525 9),Z4210,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u77 Z1500 77),Z5096,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2286 112),Z5974,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3223,(R (R Z7216 u25 25) u89 89),Z3223,Z3223⟩⟩,⟨⟨Z883,Z4510,Z883,Z883⟩,⟨(R u96 Z1649 96),Z5331,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2462 48),Z6363,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3463,(R (R Z7579 u25 25) u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z176,Z3719,Z176,Z176⟩,⟨(R u118 Z1137 118),Z4859,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1950 u54 54),Z5512,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6750,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z347,Z3998,Z347,Z347⟩,⟨(R Z1356 u89 89),Z4984,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2159 u41 41),Z5706,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3052,Z7051,Z3052,Z3052⟩⟩,⟨⟨(R u77 Z647 77),Z4278,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1533 32),Z5141,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u105 Z2338 105),Z6048,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7308 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4646,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1749,Z5360,Z1749,Z1749⟩,⟨(R u112 Z2480 112),Z6413,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3510,(R (R Z7642 u25 25) u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u119 Z1184 119),Z4921,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1981,Z5567,Z1981,Z1981⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6804,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z392,Z4062,Z392,Z392⟩,⟨(R Z1408 u89 89),Z5021,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2189,Z5780,Z2189,Z2189⟩,⟨Z3109,Z7098,Z3109,Z3109⟩⟩,⟨⟨(R Z694 u13 13),Z4366,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1576 32),Z5213,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),Z6113,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3352,(R (R (R Z7350 u25 25) u75 75) u89 89),Z3352,Z3352⟩⟩,⟨⟨Z1010,Z4726,Z1010,Z1010⟩,⟨Z1800,Z5391,Z1800,Z1800⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6492,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3568,(R (R Z7732 u25 25) u89 89),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z287,Z3850,Z287,Z287⟩,⟨(R u32 Z1216 32),Z4940,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2023 119),Z5614,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2968 u50 50),(R (R Z6837 u25 25) u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z498,Z4138,Z498,Z498⟩,⟨(R u96 Z1440 96),Z5063,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2247 48),Z5842,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7137,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u77 Z764 77),Z4442,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1608 96),Z5261,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2408 48),(R Z6237 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3399,(R (R Z7513 u25 25) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z1046,Z4752,Z1046,Z1046⟩,⟨Z1845,Z5421,Z1845,Z1845⟩,⟨(R u113 Z2616 113),Z6535,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z3677,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R Z1119 u54 54),Z4777,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1919 u97 97),Z5480,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u118 Z2772 118),Z6731,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,⟨(R Z1328 u25 25),Z4968,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u112 Z2076 112),Z5666,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3023,(R (R Z6989 u25 25) u89 89),Z3023,Z3023⟩⟩,⟨⟨Z565,Z4226,Z565,Z565⟩,⟨Z1507,Z5107,Z1507,Z1507⟩,⟨Z2303,Z5982,Z2303,Z2303⟩,⟨(R u119 Z3248 119),(R (R Z7227 u25 25) u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4566,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5339,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2466 48),Z6368,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3488,(R (R Z7587 u25 25) u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z186,Z3758,Z186,Z186⟩,⟨Z1142,Z4892,Z1142,Z1142⟩,⟨(R u118 Z1956 118),Z5525,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u119 Z2821 119),(R Z6765 u75 75),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z351,Z4014,Z351,Z351⟩,⟨Z1360,Z4993,Z1360,Z1360⟩,⟨(R u105 Z2166 105),Z5715,(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3082,(R Z7059 u75 75),Z3082,Z3082⟩⟩,⟨⟨(R u77 Z654 77),Z4294,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1547 96),Z5166,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2348,(R (R Z6058 u25 25) u89 89),Z2348,Z2348⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7321 u25 25) u75 75) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z972,Z4670,Z972,Z972⟩,⟨(R (R Z1761 u66 66) u97 97),Z5370,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),Z6444,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3521,(R (R Z7694 u25 25) u89 89),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3799,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u119 Z1189 119),Z4926,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R Z2001 u55 55),Z5589,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u49 Z2895 49),Z6809,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z405,Z4078,Z405,Z405⟩,⟨(R (R Z1412 u75 75) u89 89),Z5029,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R Z2212 u41 41),Z5786,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3115,Z7106,Z3115,Z3115⟩⟩,⟨⟨(R u77 Z703 77),Z4382,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u32 Z1580 32),Z5226,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),(R (R Z6128 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,(R Z7360 u75 75),Z3378,Z3378⟩⟩,⟨⟨Z1021,Z4736,Z1021,Z1021⟩,⟨(R Z1815 u97 97),Z5397,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2558 113),(R (R Z6501 u25 25) u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3856,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1229 96),Z4944,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z5619,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2988,Z6889,Z2988,Z2988⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4154,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1450 96),Z5069,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),Z5862,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3164,Z7149,Z3164,Z3164⟩⟩,⟨⟨Z777,Z4458,Z777,Z777⟩,⟨(R u32 Z1634 32),Z5290,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z6252 u25 25) u75 75) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3433,(R (R Z7521 u25 25) u89 89),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4758,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1853,Z5430,Z1853,Z1853⟩,⟨(R u52 Z2635 52),Z6561,(R u52 Z2635 52),(R u52 Z2635 52)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨Z160,Z3686,Z160,Z160⟩,⟨(R u118 Z1125 118),Z4816,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1924,Z5488,Z1924,Z1924⟩,⟨(R u118 Z2776 118),Z6736,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z335,Z3885,Z335,Z335⟩,⟨Z1348,Z4972,Z1348,Z1348⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z5683,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3033,Z7000,Z3033,Z3033⟩⟩,⟨⟨Z591,Z4246,Z591,Z591⟩,⟨Z1519,Z5117,Z1519,Z1519⟩,⟨(R u105 Z2326 105),Z5996,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R u119 Z3252 119),(R (R Z7240 u25 25) u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z930 u66 66),Z4586,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u96 Z1657 96),Z5345,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2472 112),Z6400,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3495,Z7597,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3762,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1162,Z4905,Z1162,Z1162⟩,⟨(R u118 Z1962 118),Z5544,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 Z2833 119),(R Z6769 u75 75),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z375,Z4030,Z375,Z375⟩,⟨Z1378,Z5004,Z1378,Z1378⟩,⟨(R u105 Z2170 105),Z5754,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨(R Z3100 u116 116),(R (R Z7084 u25 25) u89 89),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4310,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1557 96),Z5189,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),Z6064,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,(R (R (R Z7332 u25 25) u75 75) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z988,Z4686,Z988,Z988⟩,⟨Z1770,Z5376,Z1770,Z1770⟩,⟨(R u49 Z2496 49),Z6456,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3528,(R (R Z7702 u25 25) u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z263,Z3829,Z263,Z263⟩,⟨(R u119 Z1194 119),Z4932,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2009 119),Z5599,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2946,Z6819,Z2946,Z2946⟩⟩,⟨⟨(R u9 Z460 9),Z4098,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1419 32),Z5041,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2223,Z5815,Z2223,Z2223⟩,⟨Z3121,Z7115,Z3121,Z3121⟩⟩,⟨⟨Z723,Z4406,Z723,Z723⟩,⟨(R u96 Z1600 96),Z5239,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),Z6138,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3386,Z7491,Z3386,Z3386⟩⟩,⟨⟨Z1036,Z4741,Z1036,Z1036⟩,⟨Z1820,Z5407,Z1820,Z1820⟩,⟨(R u52 (R u49 Z2579 49) 52),(R (R Z6522 u25 25) u89 89),(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩,Z3615⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3861,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1238 96),Z4952,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),Z5626,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2995 u121 121),(R (R Z6948 u25 25) u89 89),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z511 u66 66),Z4170,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1457 96),Z5075,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),Z5871,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3182 u54 54),(R Z7185 u75 75),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4474,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1640 32),Z5312,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2433 112),(R Z6288 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3439,Z7545,Z3439,Z3439⟩⟩,⟨⟨(R Z1090 u117 117),Z4762,(R Z1090 u117 117),(R Z1090 u117 117)⟩,⟨(R Z1868 u116 116),Z5436,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2645 52),Z6570,(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z3663,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨Z1096,Z4769,Z1096,Z1096⟩,⟨Z1874,Z5464,Z1874,Z1874⟩,⟨(R u52 (R Z2650 u50 50) 52),Z6704,(R u52 (R Z2650 u50 50) 52),(R u52 (R Z2650 u50 50) 52)⟩⟩,⟨⟨Z320,Z3874,Z320,Z320⟩,⟨(R u96 Z1247 96),Z4958,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z5634,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3005,(R (R Z6971 u25 25) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z519,Z4198,Z519,Z519⟩,⟨(R (R Z1487 u13 13) u25 25),Z5092,(R (R Z1487 u13 13) u25 25),(R (R Z1487 u13 13) u25 25)⟩,⟨(R u112 Z2280 112),Z5962,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u118 Z3202 118),Z7205,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4498,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1646 96),Z5321,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2453,(R (R Z6359 u25 25) u89 89),Z2453,Z2453⟩,⟨Z3456,Z7576,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z173,Z3713,Z173,Z173⟩,⟨(R u118 Z1130 118),Z4839,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1937,Z5505,Z1937,Z1937⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6745,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z344,Z3986,Z344,Z344⟩,⟨Z1353,Z4981,Z1353,Z1353⟩,⟨Z2153,Z5695,Z2153,Z2153⟩,⟨(R Z3048 u121 121),(R (R Z7042 u25 25) u89 89),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z616 u75 75),Z4266,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1530 32),Z5131,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u105 (R u77 Z2334 77) 105),Z6036,(R u105 (R u77 Z2334 77) 105),(R u105 (R u77 Z2334 77) 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7254,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z936,Z4634,Z936,Z936⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5356,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),Z6409,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3503,(R (R Z7635 u25 25) u89 89),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3769,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u119 Z1178 119),Z4913,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1972,Z5562,Z1972,Z1972⟩,⟨(R u119 (R Z2839 u117 117) 119),(R (R Z6795 u25 25) u89 89),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z383,Z4050,Z383,Z383⟩,⟨Z1395,Z5015,Z1395,Z1395⟩,⟨Z2180,Z5768,Z2180,Z2180⟩,⟨Z3106,Z7094,Z3106,Z3106⟩⟩,⟨⟨Z671,Z4342,Z671,Z671⟩,⟨Z1572,Z5199,Z1572,Z1572⟩,⟨(R u48 Z2363 48),Z6102,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3337,(R (R (R Z7343 u25 25) u75 75) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u52 Z996 52),Z4710,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R (R Z1791 u3 3) u33 33),Z5384,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u113 Z2514 113),Z6464,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3543,(R (R Z7711 u25 25) u89 89),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3842,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z4937,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2020 119),Z5609,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2962,(R (R Z6830 u25 25) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z475,Z4126,Z475,Z475⟩,⟨(R u32 Z1430 32),Z5057,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2240 u75 75),Z5834,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3141,(R (R Z7125 u25 25) u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z747 u13 13),Z4430,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1605 96),Z5255,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),(R (R Z6192 u25 25) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3394,Z7504,Z3394,Z3394⟩⟩,⟨⟨(R Z1041 u116 116),Z4746,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1833,Z5416,Z1833,Z1833⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z6530 u25 25) u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,Z4774,Z1107,Z1107⟩,⟨(R (R Z1897 u5 5) u33 33),Z5473,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2699 49),Z6718,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z328,Z3878,Z328,Z328⟩,⟨Z1324,Z4965,Z1324,Z1324⟩,⟨(R u112 Z2071 112),Z5649,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3018,(R (R Z6982 u25 25) u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u9 Z528 9),Z4214,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1501,Z5098,Z1501,Z1501⟩,⟨(R u112 Z2287 112),Z5976,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3233 u55 55),Z7217,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z894,Z4530,Z894,Z894⟩,⟨(R u96 Z1650 96),Z5332,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2463 48),Z6364,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3464,(R (R Z7580 u25 25) u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z177,Z3733,Z177,Z177⟩,⟨(R u118 Z1139 118),Z4860,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1951,Z5513,Z1951,Z1951⟩,⟨(R u119 Z2818 119),Z6751,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z348,Z4002,Z348,Z348⟩,⟨(R Z1357 u89 89),Z4985,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2162,Z5707,Z2162,Z2162⟩,⟨(R u52 Z3054 52),(R Z7054 u75 75),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R u77 Z648 77),Z4282,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1534 32),Z5144,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u105 (R u77 Z2339 77) 105),Z6050,(R u105 (R u77 Z2339 77) 105),(R u105 (R u77 Z2339 77) 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7309 u25 25) u75 75) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4650,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1750,Z5362,Z1750,Z1750⟩,⟨(R u112 Z2481 112),Z6414,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3512,Z7659,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3793,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,Z4922,Z1186,Z1186⟩,⟨Z1984,Z5571,Z1984,Z1984⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6806,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z401,Z4066,Z401,Z401⟩,⟨(R (R Z1409 u75 75) u89 89),Z5022,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2197,Z5783,Z2197,Z2197⟩,⟨Z3111,Z7099,Z3111,Z3111⟩⟩,⟨⟨(R Z695 u13 13),Z4370,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1577 32),Z5215,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),Z6114,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3357,(R (R (R Z7351 u25 25) u75 75) u89 89),Z3357,Z3357⟩⟩,⟨⟨Z1016,Z4730,Z1016,Z1016⟩,⟨(R Z1812 u97 97),Z5393,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z6494 u25 25) u89 89),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3569,Z7739,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z288,Z3852,Z288,Z288⟩,⟨(R u32 Z1218 32),Z4941,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2025,Z5616,Z2025,Z2025⟩,⟨(R Z2970 u50 50),(R (R Z6838 u25 25) u89 89),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z501,Z4142,Z501,Z501⟩,⟨(R u96 Z1444 96),Z5064,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),Z5849,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7142,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u77 Z765 77),Z4446,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1624,Z5277,Z1624,Z1624⟩,⟨(R u48 Z2409 48),(R Z6238 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3403,(R (R Z7514 u25 25) u89 89),Z3403,Z3403⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4753,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1846,Z5422,Z1846,Z1846⟩,⟨(R u113 Z2617 113),Z6536,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨(R Z1121 u54 54),Z4780,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5481,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u118 Z2773 118),(R Z6732 u75 75),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z332,Z3882,Z332,Z332⟩,⟨(R Z1330 u25 25),Z4969,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2079,Z5668,Z2079,Z2079⟩,⟨Z3030,(R (R Z6990 u25 25) u89 89),Z3030,Z3030⟩⟩,⟨⟨Z567,Z4230,Z567,Z567⟩,⟨(R u77 Z1508 77),Z5108,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2309,(R (R Z5986 u25 25) u89 89),Z2309,Z2309⟩,⟨Z3249,Z7237,Z3249,Z3249⟩⟩,⟨⟨Z920,Z4574,Z920,Z920⟩,⟨(R u96 Z1654 96),Z5342,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2467 48),Z6370,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3489,Z7588,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z187,Z3759,Z187,Z187⟩,⟨Z1148,Z4900,Z1148,Z1148⟩,⟨Z1957,Z5535,Z1957,Z1957⟩,⟨(R u119 Z2822 119),(R Z6766 u75 75),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z352,Z4018,Z352,Z352⟩,⟨Z1368,Z4995,Z1368,Z1368⟩,⟨(R u105 Z2167 105),Z5716,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3088,(R Z7060 u75 75),Z3088,Z3088⟩⟩,⟨⟨(R u77 Z658 77),Z4298,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1548 96),Z5172,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),(R (R Z6059 u25 25) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3318,(R Z7324 u75 75),Z3318,Z3318⟩⟩,⟨⟨Z984,Z4674,Z984,Z984⟩,⟨(R (R Z1762 u66 66) u97 97),Z5373,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2485 112),Z6448,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3524,(R (R Z7695 u25 25) u89 89),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z247,Z3800,Z247,Z247⟩,⟨(R u119 Z1190 119),Z4927,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R Z2002 u55 55),Z5592,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u49 Z2898 49),Z6816,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4082,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1413,Z5030,Z1413,Z1413⟩,⟨Z2214,Z5787,Z2214,Z2214⟩,⟨Z3117,(R (R Z7107 u25 25) u89 89),Z3117,Z3117⟩⟩,⟨⟨(R u77 Z704 77),Z4386,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u32 Z1581 32),Z5228,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),Z6129,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3380,(R Z7368 u75 75),Z3380,Z3380⟩⟩,⟨⟨Z1023,Z4737,Z1023,Z1023⟩,⟨(R Z1817 u97 97),Z5398,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2575,(R (R Z6502 u25 25) u89 89),Z2575,Z2575⟩,Z3596⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3857,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1232 96),Z4945,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z5620,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,(R (R Z6890 u25 25) u89 89),Z2991,Z2991⟩⟩,⟨⟨(R Z508 u73 73),Z4158,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1451 96),Z5070,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),Z5865,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3165,Z7150,Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4462,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z5292,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2430 112),(R Z6258 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3434,Z7522,Z3434,Z3434⟩⟩,⟨⟨Z1070,Z4759,Z1070,Z1070⟩,⟨Z1857,Z5433,Z1857,Z1857⟩,⟨(R u52 Z2636 52),Z6564,(R u52 Z2636 52),(R u52 Z2636 52)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨Z161,Z3688,Z161,Z161⟩,⟨Z1126,Z4818,Z1126,Z1126⟩,⟨Z1925,Z5489,Z1925,Z1925⟩,⟨(R u118 Z2778 118),(R (R Z6737 u25 25) u89 89),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z336,Z3886,Z336,Z336⟩,⟨Z1349,Z4973,Z1349,Z1349⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z5684,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3035,Z7015,Z3035,Z3035⟩⟩,⟨⟨Z605,Z4250,Z605,Z605⟩,⟨(R u32 Z1520 32),Z5118,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2327 105),Z5998,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨(R u119 Z3254 119),(R (R Z7245 u25 25) u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z931,Z4598,Z931,Z931⟩,⟨(R u96 Z1658 96),Z5346,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2473 112),Z6402,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3496,Z7604,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3763,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1172 u55 55),Z4906,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1963,Z5550,Z1963,Z1963⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6770 u75 75),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z377,Z4034,Z377,Z377⟩,⟨Z1379,Z5006,Z1379,Z1379⟩,⟨(R u105 Z2171 105),Z5760,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨Z3101,Z7086,Z3101,Z3101⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4318,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1558 96),Z5192,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),Z6066,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3328,(R Z7334 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z989,Z4690,Z989,Z989⟩,⟨(R Z1786 u33 33),Z5379,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u49 Z2499 49),Z6458,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3530,(R (R Z7703 u25 25) u89 89),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z267,Z3830,Z267,Z267⟩,⟨Z1195,Z4933,Z1195,Z1195⟩,⟨Z2010,Z5600,Z2010,Z2010⟩,⟨Z2950,Z6820,Z2950,Z2950⟩⟩,⟨⟨(R u9 Z465 9),Z4110,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1420 32),Z5045,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2226 105),Z5816,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3130,Z7117,Z3130,Z3130⟩⟩,⟨⟨Z724,Z4410,Z724,Z724⟩,⟨(R u96 Z1601 96),Z5240,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,Z6160,Z2401,Z2401⟩,⟨Z3388,Z7492,Z3388,Z3388⟩⟩,⟨⟨(R Z1037 u116 116),Z4742,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u52 Z1821 52),Z5412,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u49 Z2589 49),(R (R Z6524 u25 25) u89 89),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3616⟩⟩,⟨⟨⟨Z300,Z3866,Z300,Z300⟩,⟨(R u96 Z1241 96),Z4953,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z5627,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2996 u121 121),Z6959,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u9 Z513 9),Z4182,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1458 96),Z5079,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z5872,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3184 u54 54),(R Z7187 u75 75),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4478,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1642 32),Z5317,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z6349,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3451,(R (R Z7567 u25 25) u89 89),Z3451,Z3451⟩⟩,⟨⟨(R Z1091 u117 117),Z4763,(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨(R Z1869 u116 116),Z5442,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 Z2646 52),Z6596,(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28658 ok28658)
