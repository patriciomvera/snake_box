import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s20503 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9372026973210245202010) (lf 1138821) (lf 1138821)) (node (lf 65424767508531) (lf 1125974681820905480) (lf 65424767508531) (lf 65424767508531)) (node (lf 14967070935) (lf 115454224400406) (lf 14967070935) (lf 14967070935)) (lf 3211631)) (node (node (lf 3154370575) (lf 1071945231530573838) (lf 3154370575) (lf 3154370575)) (node (lf 499769) (lf 76973598916620) (lf 499769) (lf 499769)) (node (lf 132507191861423) (lf 115454224252964) (lf 132507191861423) (lf 132507191861423)) (lf 7527046284777389129752)) (node (node (lf 50029859676187) (lf 141297579884570) (lf 50029859676187) (lf 50029859676187)) (node (lf 61028197556239) (lf 78069889318926) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827243729007) (lf 1126010965704917034) (lf 69827243729007) (lf 69827243729007)) (lf 6862963501421172195358)) (node (node (lf 1324087980348211239) (lf 141303216980072) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 16577716439) (lf 81371645394964) (lf 16577716439) (lf 16577716439)) (lf 3309867) (lf 9150485876150976970798))) (node (node (node (lf 2751668233) (lf 88519813152776) (lf 2751668233) (lf 2751668233)) (node (lf 12416639145) (lf 945830695518486536) (lf 12416639145) (lf 12416639145)) (node (lf 106390194915959185433296928) (lf 7785480214) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3449251)) (node (node (lf 7674638256168252850316) (lf 909808493555621908) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2105505) (lf 666610817155891214) (lf 2105505) (lf 2105505)) (node (lf 1675407239156768852) (lf 137447141097510) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 6715326497336932417564)) (node (node (lf 8043618172539944263818) (lf 10804936742) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5436448841) (lf 78072305451022) (lf 5436448841) (lf 5436448841)) (node (lf 2105597) (lf 945866977925742660) (lf 2105597) (lf 2105597)) (lf 9371783745845017919518)) (node (node (lf 58827831877675) (lf 9224002615577585745928) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232909905995) (lf 84664945688598) (lf 52232909905995) (lf 52232909905995)) (lf 3473729) (lf 7822257255745224917044))) (node (node (node (lf 900812294652559497) (lf 88520081571852) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 94905178124558541550600218) (lf 666609713483513868) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500509225) (lf 909811792090546202) (lf 66527500509225) (lf 66527500509225)) (lf 7379382255796850196496)) (node (node (lf 99516071190675) (lf 8657387542) (lf 99516071190675) (lf 99516071190675)) (node (lf 12101532535098593320968) (lf 1107963581577740302) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 139654621749430) (lf 945866977925742630) (lf 139654621749430) (lf 139654621749430)) (lf 9297933718055750565916)) (node (node (lf 8117414157133615890572) (lf 10805379114) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120410953392339) (lf 78073111052302) (lf 120410953392339) (lf 120410953392339)) (lf 3490065) (lf 7895990182247599030312)) (node (node (lf 104465417232526) (lf 666607514997129224) (lf 104465417232526) (lf 104465417232526)) (node (lf 120410684874907) (lf 130849265975318) (lf 120410684874907) (lf 120410684874907)) (lf 3260747) (lf 8043681238323460374586))) (node (node (node (lf 112711552835723) (lf 141296773808142) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228341807) (lf 76968364376076) (lf 4228341807) (lf 4228341807)) (node (lf 2072781) (lf 3355754532) (lf 2072781) (lf 2072781)) (lf 7822257235954015617040)) (node (node (lf 30238650343447) (lf 84664945745946) (lf 30238650343447) (lf 30238650343447)) (node (lf 1679437) (lf 945833992576598030) (lf 1679437) (lf 1679437)) (node (lf 13946297033705294348346) (lf 1126030756914511910) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 7822320292945868685340)) (node (node (lf 1318945) (lf 141304022384690) (lf 1318945) (lf 1318945)) (node (lf 64327135043605) (lf 1107966880112623636) (lf 64327135043605) (lf 64327135043605)) (lf 3490077) (lf 7600842279266732589100)) (node (node (lf 168229171789875) (lf 74774575497224) (lf 168229171789875) (lf 168229171789875)) (node (lf 14832853205) (lf 111055640805398) (lf 14832853205) (lf 14832853205)) (lf 3375457) (lf 9372026963314640552008)))) (node (node (node (node (lf 9463472261) (lf 9372081032898448162936) (lf 9463472261) (lf 9463472261)) (node (lf 65424633258007) (lf 74773770354696) (lf 65424633258007) (lf 65424633258007)) (node (lf 14967038111) (lf 135247849619478) (lf 14967038111) (lf 14967038111)) (lf 3482023)) (node (node (lf 783713206245908618) (lf 1157560353694859278) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564857) (lf 1125976880844259340) (lf 1564857) (lf 1564857)) (node (lf 131957436039342) (lf 6979878948) (lf 131957436039342) (lf 131957436039342)) (lf 9371765728147973521432)) (node (node (lf 1270064576834273307) (lf 17247322148) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16040730831) (lf 1071934784022069262) (lf 16040730831) (lf 16040730831)) (node (lf 140204578889967) (lf 137447141605418) (lf 140204578889967) (lf 140204578889967)) (lf 6862999530218191224862)) (node (node (lf 57727112241189) (lf 141304022384744) (lf 57727112241189) (lf 57727112241189)) (node (lf 8120901717) (lf 81368424202260) (lf 8120901717) (lf 8120901717)) (lf 3506477) (lf 8855392014166615818286))) (node (node (node (lf 40133852274697) (lf 141296371531784) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524441) (lf 5460875833932270125068) (lf 12416524441) (lf 12416524441)) (node (lf 1810649) (lf 135247850012694) (lf 1810649) (lf 1810649)) (lf 3375485)) (node (node (lf 14161191059) (lf 1157555956050935828) (lf 14161191059) (lf 14161191059)) (node (lf 178125984563269) (lf 9224038647673139658766) (lf 178125984563269) (lf 178125984563269)) (node (lf 2023543) (lf 6979731494) (lf 2023543) (lf 2023543)) (lf 7600770212876601507868)) (node (node (lf 33537051025429) (lf 111061479538726) (lf 33537051025429) (lf 33537051025429)) (node (lf 5436416017) (lf 1125977980356034574) (lf 5436416017) (lf 5436416017)) (node (lf 3252619) (lf 1126015363751493700) (lf 3252619) (lf 3252619)) (lf 8043708244528061857822)) (node (node (lf 1342130966965354539) (lf 639585916427550728) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 67626072694811) (lf 909811792090447894) (lf 67626072694811) (lf 67626072694811)) (lf 3178821) (lf 9371864822732938641460))) (node (node (node (lf 10403045515) (lf 88520081686540) (lf 10403045515) (lf 10403045515)) (node (lf 1126004373065261210) (lf 76968230043660) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8255299691) (lf 84670180278298) (lf 8255299691) (lf 8255299691)) (lf 6862891436130552741904)) (node (node (lf 86321931657349) (lf 10805084182) (lf 86321931657349) (lf 86321931657349)) (node (lf 1663051) (lf 693632410759413774) (lf 1663051) (lf 1663051)) (node (lf 66528440393833) (lf 1107996566926999590) (lf 66528440393833) (lf 66528440393833)) (lf 7822230220953321111580)) (node (node (lf 34636696870927) (lf 17247928362) (lf 34636696870927) (lf 34636696870927)) (node (lf 981902380739747986) (lf 9224480000436622770190) (lf 981902380739747986) (lf 981902380739747986)) (lf 3408153) (lf 7379508369780556333096)) (node (node (lf 3288719377) (lf 666607519426314248) (lf 3288719377) (lf 3288719377)) (node (lf 8191345281055680184474) (lf 2818883606) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490125) (lf 8043735281518988918842))) (node (node (node (lf 112711552868493) (lf 88520215805966) (lf 112711552868493) (lf 112711552868493)) (node (lf 8523341879) (lf 76970377658380) (lf 8523341879) (lf 8523341879)) (node (lf 138554572898476) (lf 6979633188) (lf 138554572898476) (lf 138554572898476)) (lf 9372080975723843518480)) (node (node (lf 5838725143) (lf 141297579278362) (lf 5838725143) (lf 5838725143)) (node (lf 12249052440094493458444) (lf 1107963581577854990) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139654890217658) (lf 4563812394) (lf 139654890217658) (lf 139654890217658)) (lf 8043708243428550230044)) (node (node (lf 270353) (lf 141303216980036) (lf 270353) (lf 270353)) (node (lf 121510330785941) (lf 81366679322644) (lf 121510330785941) (lf 121510330785941)) (lf 3195173) (lf 7527109346167288709164)) (node (node (lf 64324987412517) (lf 74771354386440) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832804045) (lf 7784972310) (lf 14832804045) (lf 14832804045)) (lf 3490145) (lf 9372026965513663807564)))) (node (node (node (node (lf 188425) (lf 17247928353) (lf 188425) (lf 188425)) (node (lf 135252682408119) (lf 74771354501128) (lf 135252682408119) (lf 135252682408119)) (node (lf 778333) (lf 1071967769371164694) (lf 778333) (lf 778333)) (lf 3277173)) (node (node (lf 927837191354310794) (lf 725164212334313492) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1548473) (lf 9224317869750525509644) (lf 1548473) (lf 1548473)) (node (lf 13577380161132323012656) (lf 3355787302) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 7896107267041817853976)) (node (node (lf 120407060603027) (lf 141303216980004) (lf 120407060603027) (lf 120407060603027)) (node (lf 13893197967) (lf 78069889384462) (lf 13893197967) (lf 13893197967)) (node (lf 9445881521099197104318) (lf 6979878962) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 8043600158137004769310)) (node (node (lf 101166882300040) (lf 141303753916532) (lf 101166882300040) (lf 101166882300040)) (node (lf 8120901657) (lf 1125981278890704916) (lf 8120901657) (lf 8120901657)) (lf 3227955) (lf 9150548926545760272430))) (node (node (node (lf 92919001391241) (lf 88519813791752) (lf 92919001391241) (lf 92919001391241)) (node (lf 67624059232283) (lf 639588116256112652) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777825) (lf 84665214205978) (lf 1777825) (lf 1777825)) (lf 3473789)) (node (node (lf 29139004497941) (lf 88521021014038) (lf 29139004497941) (lf 29139004497941)) (node (lf 14362984648) (lf 78068144324622) (lf 14362984648) (lf 14362984648)) (node (lf 1684415537923153974) (lf 137447141163046) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 9150296715071022415900)) (node (node (lf 85837127663781805736280084) (lf 17247928358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14027448465) (lf 909805197839646734) (lf 14027448465) (lf 14027448465)) (node (lf 3482023) (lf 1126010965705162826) (lf 3482023) (lf 3482023)) (lf 9150566932148176764958)) (node (node (lf 11068316686594672508940) (lf 7748272096877392019464) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 138003542139091) (lf 84670180179990) (lf 138003542139091) (lf 138003542139091)) (lf 3293509) (lf 9372080995515052818484))) (node (node (node (lf 24740957921293) (lf 1157555955514064908) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094074909) (lf 76970377527308) (lf 4094074909) (lf 4094074909)) (node (lf 8255266859) (lf 84666959151130) (lf 8255266859) (lf 8255266859)) (lf 6346391609265000529936)) (node (node (lf 117108525670533) (lf 17247830038) (lf 117108525670533) (lf 117108525670533)) (node (lf 1486246157188956235) (lf 8781343811501069385742) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1153058410315055288) (lf 115456506216486) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 7527109337371195686940)) (node (node (lf 52228882882575) (lf 10805084210) (lf 52228882882575) (lf 52228882882575)) (node (lf 1744981) (lf 81366679207956) (lf 1744981) (lf 1744981)) (lf 3522841) (lf 7600959370658021179432)) (node (node (lf 7583703081) (lf 74769341005832) (lf 7583703081) (lf 7583703081)) (node (lf 6241869901) (lf 115454224154646) (lf 6241869901) (lf 6241869901)) (lf 3227987) (lf 9371927876426256826426))) (node (node (node (lf 7527046286980976582794) (lf 141296773971982) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 17114325179) (lf 1071933684510408716) (lf 17114325179) (lf 17114325179)) (node (lf 69826572574767) (lf 137447141064740) (lf 69826572574767) (lf 69826572574767)) (lf 7379400274593406222360)) (node (node (lf 84628054252200188107210772) (lf 909815645750247450) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 14832738507) (lf 909805195020779534) (lf 14832738507) (lf 14832738507)) (node (lf 2072701) (lf 115454224400426) (lf 2072701) (lf 2072701)) (lf 8855419025868775440412)) (node (node (lf 1319057) (lf 137449758998596) (lf 1319057) (lf 1319057)) (node (lf 120960574963860) (lf 1107966880112738324) (lf 120960574963860) (lf 120960574963860)) (lf 3326245) (lf 9372026947921477763116)) (node (node (lf 103366442524820) (lf 74770146443272) (lf 103366442524820) (lf 103366442524820)) (node (lf 6376087631) (lf 111055640870934) (lf 6376087631) (lf 6376087631)) (lf 3195235) (lf 9372026966613175435342)))) (node (node (node (node (lf 319511) (lf 725160912994074632) (lf 319511) (lf 319511)) (node (lf 8120639541) (lf 74773770567688) (lf 8120639541) (lf 8120639541)) (node (lf 761937) (lf 115455700910102) (lf 761937) (lf 761937)) (lf 3252619)) (node (node (lf 82209907429036952849072140) (lf 141297176625172) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515681) (lf 666610812995141646) (lf 1515681) (lf 1515681)) (node (lf 68727597867093) (lf 6979665958) (lf 68727597867093) (lf 68727597867093)) (lf 9372026936926361485336)) (node (node (lf 120409073868947) (lf 141304022384676) (lf 120409073868947) (lf 120409073868947)) (node (lf 8781650092566125297806) (lf 1071934784022134798) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1056893) (lf 111058459639858) (lf 1056893) (lf 1056893)) (lf 8043618172535514284062)) (node (node (lf 101166882300040) (lf 630578717441228808) (lf 101166882300040) (lf 101166882300040)) (node (lf 14564368585) (lf 909808496374530068) (lf 14564368585) (lf 14564368585)) (lf 3359035) (lf 9372062977818008420398))) (node (node (node (lf 756688309946753156) (lf 725160913262510092) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 32439015923739) (lf 639588120685297676) (lf 32439015923739) (lf 32439015923739)) (node (lf 2900074) (lf 84670180261914) (lf 2900074) (lf 2900074)) (lf 3383707)) (node (node (lf 1243022086335823893) (lf 8657354774) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1646665) (lf 945833992576483342) (lf 1646665) (lf 1646665)) (node (lf 140204444672183) (lf 130849266237478) (lf 140204444672183) (lf 140204444672183)) (lf 6862945485923151052828)) (node (node (lf 121506572230797) (lf 17247387690) (lf 121506572230797) (lf 121506572230797)) (node (lf 1522266157846528083) (lf 8781596013080202592270) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3375377) (lf 9372080983420424912926)) (node (node (lf 25841409253391) (lf 9224011622776840503304) (lf 25841409253391) (lf 25841409253391)) (node (lf 122610245066955) (lf 3355738134) (lf 122610245066955) (lf 122610245066955)) (lf 3490121) (lf 9372026953419035902006))) (node (node (node (lf 1206988891270283277) (lf 1125988426924900364) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8389107741) (lf 76973598752780) (lf 8389107741) (lf 8389107741)) (node (lf 1974445) (lf 84669375217690) (lf 1974445) (lf 1974445)) (lf 8043492064049366286352)) (node (node (lf 7822230220957885309074) (lf 17247928342) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 981897982156300426) (lf 78068144439310) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69827377979451) (lf 135247849914406) (lf 69827377979451) (lf 69827377979451)) (lf 8855274910680699322396)) (node (node (lf 999887088878043278) (lf 10805477426) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 64327135158341) (lf 945837291111366676) (lf 64327135158341) (lf 64327135158341)) (lf 3326235) (lf 9150666016837537234984)) (node (node (lf 11879702673) (lf 909801896485765128) (lf 11879702673) (lf 11879702673)) (node (lf 6241820701) (lf 135247849373718) (lf 6241820701) (lf 6241820701)) (lf 3424597) (lf 8855365006862502707272))) (node (node (node (lf 2080514063) (lf 909815644944941070) (lf 2080514063) (lf 2080514063)) (node (lf 17114325151) (lf 76969169731596) (lf 17114325151) (lf 17114325151)) (node (lf 13503521126143666798638) (lf 130849266024484) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 7379409281792660979736)) (node (node (lf 972878685320454280) (lf 141297579786266) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 990906280989769868) (lf 78073110511630) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 14020102025498824769596) (lf 945866977925742634) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 9372026939125384740892)) (node (node (lf 160532187676709) (lf 141300801110090) (lf 160532187676709) (lf 160532187676709)) (node (lf 14564384979) (lf 909808493555662868) (lf 14564384979) (lf 14564384979)) (lf 3326247) (lf 8043618181331607306286)) (node (node (lf 12617949332) (lf 74773770321928) (lf 12617949332) (lf 12617949332)) (node (lf 8523604047) (lf 7785037846) (lf 8523604047) (lf 8523604047)) (lf 3342691) (lf 9372026969911710318676))))) (node (node (node (node (node (lf 1204357) (lf 9372081016405773746266) (lf 1204357) (lf 1204357)) (node (lf 65425170161715) (lf 74771354435592) (lf 65425170161715) (lf 65425170161715)) (node (lf 14967070927) (lf 6979878934) (lf 14967070927) (lf 14967070927)) (lf 3244399)) (node (node (lf 5301854223) (lf 1157555955648282638) (lf 5301854223) (lf 5301854223)) (node (lf 499761) (lf 76970377756684) (lf 499761) (lf 499761)) (node (lf 140203773255855) (lf 137447141163044) (lf 140203773255855) (lf 140203773255855)) (lf 6862999526919656341528)) (node (node (lf 50031738724379) (lf 1107974029354909722) (lf 50031738724379) (lf 50031738724379)) (node (lf 61029271330831) (lf 909805195020812302) (lf 61029271330831) (lf 61029271330831)) (node (lf 115457138711704186634747966) (lf 1071972167417741354) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 7527046288075924013086)) (node (node (lf 1384489) (lf 10805477480) (lf 1384489) (lf 1384489)) (node (lf 1108007568621101266) (lf 1107966880112754708) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3326251) (lf 7822347324439237607470))) (node (node (node (lf 4899151881) (lf 88519813185544) (lf 4899151881) (lf 4899151881)) (node (lf 16711622839) (lf 945830696323792904) (lf 16711622839) (lf 16711622839)) (node (lf 1827037) (lf 135247849914390) (lf 1827037) (lf 1827037)) (lf 3187075)) (node (node (lf 7674638256168252850312) (lf 909808497246945300) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9445588753034933305504) (lf 8781316789903305113614) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1675407239156768820) (lf 4563812390) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 6862900449926877265948)) (node (node (lf 8043618171440365453450) (lf 17247387686) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7583965261) (lf 1071934784022282254) (lf 7583965261) (lf 7583965261)) (node (lf 2105593) (lf 1126010965704917060) (lf 2105593) (lf 2105593)) (lf 7822320294045380313118)) (node (node (lf 58827831894059) (lf 5460875831733246869512) (lf 58827831894059) (lf 58827831894059)) (node (lf 52232909840411) (lf 84665214124054) (lf 52232909840411) (lf 52232909840411)) (lf 3506497) (lf 7896044232040197341236))) (node (node (node (lf 9597722763) (lf 141296639705100) (lf 9597722763) (lf 9597722763)) (node (lf 104466222637210) (lf 666609714020384780) (lf 104466222637210) (lf 104466222637210)) (node (lf 1621361844068098120) (lf 945840589646381082) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 7526956208386795044880)) (node (node (lf 117108257235091) (lf 17247322134) (lf 117108257235091) (lf 117108257235091)) (node (lf 14027399305) (lf 1125977980355657742) (lf 14027399305) (lf 14027399305)) (node (lf 136356019486902) (lf 111057654333478) (lf 136356019486902) (lf 136356019486902)) (lf 6862972507520915324956)) (node (node (lf 17044242358287) (lf 17247830058) (lf 17044242358287) (lf 17044242358287)) (node (lf 118211795902611) (lf 1071934784425279502) (lf 118211795902611) (lf 118211795902611)) (lf 3522833) (lf 8855220874082240544808)) (node (node (lf 130854635831471) (lf 666607516205088776) (lf 130854635831471) (lf 130854635831471)) (node (lf 138003407855771) (lf 7784923158) (lf 138003407855771) (lf 138003407855771)) (lf 3293515) (lf 8043699252721969889338))) (node (node (node (lf 95117487743109) (lf 725164211931660302) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228341791) (lf 76969169682444) (lf 4228341791) (lf 4228341791)) (node (lf 2072749) (lf 4563714084) (lf 2072749) (lf 2072749)) (lf 8043618164838932889616)) (node (node (lf 47830836387863) (lf 88521021112346) (lf 47830836387863) (lf 47830836387863)) (node (lf 44535388921925) (lf 78072305188878) (lf 44535388921925) (lf 44535388921925)) (node (lf 13946306040904549089338) (lf 135247850012710) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 8043681221830785957916)) (node (node (lf 270367) (lf 115459526115396) (lf 270367) (lf 270367)) (node (lf 102762974726248130400632852) (lf 1125981278890541076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3359007) (lf 8855220876281263800364)) (node (node (lf 168229171806259) (lf 1107960283042856968) (lf 168229171806259) (lf 168229171806259)) (node (lf 14832853197) (lf 115454224187414) (lf 14832853197) (lf 14832853197)) (lf 3408225) (lf 9372081006510169096264)))) (node (node (node (node (lf 10000343173) (lf 88520082333708) (lf 10000343173) (lf 10000343173)) (node (lf 65424633159703) (lf 1071931485487185928) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114587343) (lf 137447141310486) (lf 17114587343) (lf 17114587343)) (lf 3506545)) (node (node (lf 927828394321764490) (lf 1125988427059118094) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1564849) (lf 7748542315054057996300) (lf 1564849) (lf 1564849)) (node (lf 1144046262788145326) (lf 130849266237476) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 7527109335172172431384)) (node (node (lf 1270064576834289691) (lf 10805084196) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 14027448463) (lf 78073110544398) (lf 14027448463) (lf 14027448463)) (node (lf 140204578824415) (lf 1126030756914511914) (lf 140204578824415) (lf 140204578824415)) (lf 7379508364282998194206)) (node (node (lf 57727112241161) (lf 141303217029230) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973385241) (lf 909808493555695636) (lf 5973385241) (lf 5973385241)) (lf 3522861) (lf 9150539919346505515054))) (node (node (node (lf 40134926082057) (lf 1157540562082611208) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622825) (lf 639588114377064460) (lf 16711622825) (lf 16711622825)) (node (lf 2105565) (lf 137447141703702) (lf 2105565) (lf 2105565)) (lf 3391869)) (node (node (lf 14161240211) (lf 88520619098132) (lf 14161240211) (lf 14161240211)) (node (lf 178126521434181) (lf 693632409685639182) (lf 178126521434181) (lf 178126521434181)) (node (lf 69827109511255) (lf 130849266090022) (lf 69827109511255) (lf 69827109511255)) (lf 7895918118056491204636)) (node (node (lf 51129237069845) (lf 10805379110) (lf 51129237069845) (lf 51129237069845)) (node (lf 7583965201) (lf 7748542316153569624078) (lf 7583965201) (lf 7583965201)) (node (lf 3350935) (lf 1126030756914511940) (lf 3350935) (lf 3350935)) (lf 7896161313535881281566)) (node (node (lf 1342130966965370923) (lf 639585917232857096) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 67626072629275) (lf 945840589646282774) (lf 67626072629275) (lf 67626072629275)) (lf 3195205) (lf 8855392017465150701620))) (node (node (node (lf 13624270987) (lf 88520081833996) (lf 13624270987) (lf 13624270987)) (node (lf 4094124077) (lf 76968364261388) (lf 4094124077) (lf 4094124077)) (node (lf 7449960523) (lf 1107970178647638042) (lf 7449960523) (lf 7449960523)) (lf 7379400270195359711248)) (node (node (lf 99516339658901) (lf 111061479538710) (lf 99516339658901) (lf 99516339658901)) (node (lf 58829174317131) (lf 693632412504244238) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528440393817) (lf 1126010965704917030) (lf 66528440393817) (lf 66528440393817)) (lf 6863008536317934354460)) (node (node (lf 52228882915343) (lf 141303753916458) (lf 52228882915343) (lf 52228882915343)) (node (lf 117661972979858) (lf 693635708220522516) (lf 117661972979858) (lf 117661972979858)) (lf 3424537) (lf 7822230227550390878248)) (node (node (lf 3288703017) (lf 9076464691784659927048) (lf 3288703017) (lf 3288703017)) (node (lf 9224371956933029675162) (lf 3355754518) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3539277) (lf 8855419042361449857082))) (node (node (node (lf 6346382602072256233604) (lf 78073982926862) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243487) (lf 909804095509151756) (lf 4228243487) (lf 4228243487)) (node (lf 1957999) (lf 130849265991716) (lf 1957999) (lf 1957999)) (lf 5829873772398985314328)) (node (node (lf 5838921751) (lf 88521021210650) (lf 5838921751) (lf 5838921751)) (node (lf 12249052440094493409292) (lf 78068144455694) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1144052860663316666) (lf 111055640870954) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 7896161312436369653788)) (node (node (lf 1319071) (lf 10805477444) (lf 1319071) (lf 1319071)) (node (lf 120960776315090) (lf 81368424153108) (lf 120960776315090) (lf 120960776315090)) (lf 3227941) (lf 8043618180232095678508)) (node (node (lf 64324987412501) (lf 909801896485879816) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980353237) (lf 135247849406486) (lf 16980353237) (lf 16980353237)) (lf 3514795) (lf 9372062994310682837068)))) (node (node (node (node (lf 319497) (lf 725156514947497992) (lf 319497) (lf 319497)) (node (lf 16510288055) (lf 909801896485994504) (lf 16510288055) (lf 16510288055)) (node (lf 778329) (lf 111058459639830) (lf 778329) (lf 778329)) (lf 3309941)) (node (node (lf 9346855575561) (lf 88520618442772) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548449) (lf 666610811652964366) (lf 1548449) (lf 1548449)) (node (lf 13577380161131920359472) (lf 4563746854) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 8043681219631762702360)) (node (node (lf 102814874558603) (lf 17247928356) (lf 102814874558603) (lf 102814874558603)) (node (lf 16040845519) (lf 909805195020877838) (lf 16040845519) (lf 16040845519)) (node (lf 9445881518900173848766) (lf 945866977925742642) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 7527109338470707314718)) (node (node (lf 12349472937) (lf 141304022384756) (lf 12349472937) (lf 12349472937)) (node (lf 14564384981) (lf 81370840186900) (lf 14564384981) (lf 14564384981)) (lf 3277107) (lf 9150666020136072118318))) (node (node (node (lf 110511187435657) (lf 141296371925000) (lf 110511187435657) (lf 110511187435657)) (node (lf 34638576115755) (lf 639588117464072204) (lf 34638576115755) (lf 34638576115755)) (node (lf 2105553) (lf 84666959036442) (lf 2105553) (lf 2105553)) (lf 3506557)) (node (node (lf 46731190542357) (lf 10804822038) (lf 46731190542357) (lf 46731190542357)) (node (lf 1687752) (lf 78068681195534) (lf 1687752) (lf 1687752)) (node (lf 1684412239320891446) (lf 111055641018406) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 9297870667660967264284)) (node (node (lf 85837127663781805736280076) (lf 141303753916454) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14027432137) (lf 9076707889463073259534) (lf 14027432137) (lf 14027432137)) (node (lf 3514795) (lf 9224444004624952574026) (lf 3514795) (lf 3514795)) (lf 9298140884738121613342)) (node (node (lf 11068316686594672459788) (lf 639585920856735752) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 138003542139083) (lf 1107970178647539734) (lf 138003542139083) (lf 138003542139083)) (lf 3342661) (lf 8043618185729653817398))) (node (node (node (lf 42333143965709) (lf 88520082227212) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107765) (lf 909804095509020684) (lf 8389107765) (lf 8389107765)) (node (lf 7181262891) (lf 84669375070234) (lf 7181262891) (lf 7181262891)) (lf 6862900443329807499280)) (node (node (lf 117110136348821) (lf 130852689133590) (lf 117110136348821) (lf 117110136348821)) (node (lf 1486246157188972619) (lf 693632415725469710) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 140754200232120) (lf 1126015363751493670) (lf 140754200232120) (lf 140754200232120)) (lf 7600896313666168111132)) (node (node (lf 86441664369572614550798350) (lf 111061479538738) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 48933972369477) (lf 81367216078868) (lf 48933972369477) (lf 48933972369477)) (lf 3244315) (lf 9150485872852442087464)) (node (node (lf 7583703057) (lf 74769609441288) (lf 7583703057) (lf 7583703057)) (node (lf 8389369947) (lf 6979633174) (lf 8389369947) (lf 8389369947)) (lf 3277139) (lf 9372026955618059157562))) (node (node (node (lf 7527046286980775231620) (lf 88520215904270) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819292319) (lf 76973598883852) (lf 12819292319) (lf 12819292319)) (node (lf 62129856700463) (lf 3355787300) (lf 62129856700463) (lf 62129856700463)) (lf 7526974227183351070744)) (node (node (lf 84628054252200188107210760) (lf 945844442769276954) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 121509793849485) (lf 945833992576614414) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727732084829) (lf 130849266237482) (lf 68727732084829) (lf 68727732084829)) (lf 9150566931048665137180)) (node (node (lf 29140078370853) (lf 141304022384708) (lf 29140078370853) (lf 29140078370853)) (node (lf 120960776315028) (lf 81366679339028) (lf 120960776315028) (lf 120960776315028)) (lf 3162407) (lf 9372080991117006307372)) (node (node (lf 12617973941) (lf 74771354402824) (lf 12617973941) (lf 12617973941)) (node (lf 8523604059) (lf 115454224252950) (lf 8523604059) (lf 8523604059)) (lf 3228003) (lf 9372062995410194464846)))) (node (node (node (node (lf 1122313) (lf 88519813021704) (lf 1122313) (lf 1122313)) (node (lf 3825541145) (lf 1071931485487398920) (lf 3825541145) (lf 3825541145)) (node (lf 729169) (lf 1071972167417741334) (lf 729169) (lf 729169)) (lf 3277175)) (node (node (lf 82209907429036952849072136) (lf 88520618557460) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105529) (lf 666610813532012558) (lf 2105529) (lf 2105529)) (node (lf 68727597867061) (lf 130849266024486) (lf 68727597867061) (lf 68727597867061)) (lf 9372080980121890029592)) (node (node (lf 6862900449933387776138) (lf 2818883617) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5436465229) (lf 78073110609934) (lf 5436465229) (lf 5436465229)) (node (lf 1056889) (lf 1071972167417741362) (lf 1056889) (lf 1056889)) (lf 8855274911780210950174)) (node (node (lf 101166882300040) (lf 630578717978099720) (lf 101166882300040) (lf 101166882300040)) (node (lf 16711885013) (lf 9224281845351552991252) (lf 16711885013) (lf 16711885013)) (lf 3350935) (lf 7822239241346715402292))) (node (node (node (lf 900803498022609028) (lf 1157506477490077708) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 67623924949035) (lf 9224011624975863758860) (lf 67623924949035) (lf 67623924949035)) (node (lf 66528037642313) (lf 84665214222362) (lf 66528037642313) (lf 66528037642313)) (lf 3539327)) (node (node (lf 1243039680132481045) (lf 17247289366) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 57729796874309) (lf 78072305074190) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905775308983) (lf 7785185318) (lf 136905775308983) (lf 136905775308983)) (lf 7379454319987958022172)) (node (node (lf 121506572181645) (lf 10805084202) (lf 121506572181645) (lf 121506572181645)) (node (lf 185823237144659) (lf 945833994858676238) (lf 185823237144659) (lf 185823237144659)) (lf 3408145) (lf 7379481348182792060968)) (node (node (lf 61026049810471) (lf 666607514057605128) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003676356819) (lf 4563697686) (lf 138003676356819) (lf 138003676356819)) (lf 3162443) (lf 9372062982216054931510))) (node (node (node (lf 95117487743115) (lf 1157562552583929868) (lf 95117487743115) (lf 95117487743115)) (node (lf 12685058205) (lf 1107962482066112524) (lf 12685058205) (lf 12685058205)) (node (lf 16980517069) (lf 84670180524058) (lf 16980517069) (lf 16980517069)) (lf 7822230214356251344912)) (node (node (lf 7822230220957683957892) (lf 141303753916438) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 113263389532298) (lf 78068681310222) (lf 113263389532298) (lf 113263389532298)) (node (lf 68727732002875) (lf 137447141605414) (lf 68727732002875) (lf 68727732002875)) (lf 9150422815860589019164)) (node (node (lf 999903581619609754) (lf 17247928370) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 46734814781461) (lf 81370839957524) (lf 46734814781461) (lf 46734814781461)) (lf 3391773) (lf 9372026945722454507560)) (node (node (lf 11879686289) (lf 945830694041600008) (lf 11879686289) (lf 11879686289)) (node (lf 8389369933) (lf 137447141064726) (lf 8389369933) (lf 8389369933)) (lf 3391835) (lf 9150512912042392404040))) (node (node (node (lf 25840603766799) (lf 945844441963970574) (lf 25840603766799) (lf 25840603766799)) (node (lf 516157) (lf 76970377691148) (lf 516157) (lf 516157)) (node (lf 13503584176538449985582) (lf 137447141097508) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 8043492068447412797464)) (node (node (lf 7969822190145161560200) (lf 1071945232335880218) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1695823) (lf 1107963581577871374) (lf 1695823) (lf 1695823)) (node (lf 16980599005) (lf 111057654333482) (lf 16980599005) (lf 16980599005)) (lf 9372080982320913285148)) (node (node (lf 3154452519) (lf 1157560357721391178) (lf 3154452519) (lf 3154452519)) (node (lf 16577667287) (lf 945837291111497748) (lf 16577667287) (lf 16577667287)) (lf 3162411) (lf 8855274920576303972398)) (node (node (lf 103366442524820) (lf 1071931485487153160) (lf 103366442524820) (lf 103366442524820)) (node (lf 6375989279) (lf 135247849472022) (lf 6375989279) (lf 6375989279)) (lf 3178857) (lf 9372062998708729348180))))) (node (node (node (node (node (lf 1204363) (lf 9372063014101892137072) (lf 1204363) (lf 1204363)) (node (lf 30239992635415) (lf 909801896485928968) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038159) (lf 130849266237462) (lf 14967038159) (lf 14967038159)) (lf 3285391)) (node (node (lf 43433863667727) (lf 88520216444942) (lf 43433863667727) (lf 43433863667727)) (node (lf 466993) (lf 945832893065084940) (lf 466993) (lf 466993)) (node (lf 139654084813006) (lf 111055641018404) (lf 139654084813006) (lf 139654084813006)) (lf 7379508360984463310872)) (node (node (lf 50031738740763) (lf 1125988427864424474) (lf 50031738740763) (lf 50031738740763)) (node (lf 12322848423588720623630) (lf 945833992576647182) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 115457138711704186634616894) (lf 115456506216490) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 8043555122140730982430)) (node (node (lf 31338833174565) (lf 17247928424) (lf 31338833174565) (lf 31338833174565)) (node (lf 5973401673) (lf 1125981278890672148) (lf 5973401673) (lf 5973401673)) (lf 3391789) (lf 8855364992568851546158))) (node (node (node (lf 4899282953) (lf 88519813251080) (lf 4899282953) (lf 4899282953)) (node (lf 12416622745) (lf 9224443968341068857352) (lf 12416622745) (lf 12416622745)) (node (lf 2105567) (lf 1108016358136594454) (lf 2105567) (lf 2105567)) (lf 3219847)) (node (node (lf 7674638256168252833928) (lf 88520618999828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 46734412161093) (lf 666610817961197582) (lf 46734412161093) (lf 46734412161093)) (node (lf 1675405039931916340) (lf 111055640870950) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 7379409283991684235292)) (node (node (lf 1286173) (lf 4563714081) (lf 1286173) (lf 1286173)) (node (lf 5436448785) (lf 78073110757390) (lf 5436448785) (lf 5436448785)) (node (lf 2105585) (lf 1071972167417741380) (lf 2105585) (lf 2105585)) (lf 8043681222930297585694)) (node (node (lf 1342104577880981547) (lf 639585915353808904) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 67626072694859) (lf 84665750994966) (lf 67626072694859) (lf 67626072694859)) (lf 3522881) (lf 8043618184630142189620))) (node (node (node (lf 10403029131) (lf 88520081588236) (lf 10403029131) (lf 10403029131)) (node (lf 137451705696443) (lf 666609715228344332) (lf 137451705696443) (lf 137451705696443)) (node (lf 1621357445551554600) (lf 84669374971930) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 7822104113566684741648)) (node (node (lf 99516339626131) (lf 10804936726) (lf 99516339626131) (lf 99516339626131)) (node (lf 14564270217) (lf 693632410356760590) (lf 14564270217) (lf 14564270217)) (node (lf 139654554370230) (lf 1071967769371164710) (lf 139654554370230) (lf 139654554370230)) (lf 8043564128240474112028)) (node (node (lf 34636696870935) (lf 141303216980010) (lf 34636696870935) (lf 34636696870935)) (node (lf 120410953375891) (lf 9224443971639603740686) (lf 120410953375891) (lf 120410953375891)) (lf 3293461) (lf 9150368779262130241576)) (node (node (lf 130853696299150) (lf 7748299118475156291592) (lf 130853696299150) (lf 130853696299150)) (node (lf 138003407790235) (lf 135247849357334) (lf 138003407790235) (lf 138003407790235)) (lf 3342667) (lf 8043708259921224646714))) (node (node (node (lf 112709673787525) (lf 88520215789582) (lf 112709673787525) (lf 112709673787525)) (node (lf 8523341883) (lf 76968632827916) (lf 8523341883) (lf 8523341883)) (node (lf 1679533) (lf 111055640772644) (lf 1679533) (lf 1679533)) (lf 7822320286348798918672)) (node (node (lf 3691192343) (lf 84671052693530) (lf 3691192343) (lf 3691192343)) (node (lf 42336231399437) (lf 1071934784022020110) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204713140443) (lf 137447141703718) (lf 140204713140443) (lf 140204713140443)) (lf 7822338307344378200092)) (node (node (lf 270365) (lf 10805379140) (lf 270365) (lf 270365)) (node (lf 102762974726248130400518164) (lf 693635709025861652) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3490079) (lf 9371729710346070769708)) (node (node (lf 1482805) (lf 1125974681820774408) (lf 1482805) (lf 1482805)) (node (lf 16980353243) (lf 6979665942) (lf 16980353243) (lf 16980353243)) (lf 3440993) (lf 7896161338824648720460)))) (node (node (node (node (lf 10000375941) (lf 88521021857818) (lf 10000375941) (lf 10000375941)) (node (lf 12752191671) (lf 74774575661064) (lf 12752191671) (lf 12752191671)) (node (lf 14966972575) (lf 945866977925742614) (lf 14966972575) (lf 14966972575)) (lf 3539313)) (node (node (lf 927837190414786698) (lf 1157562552718147598) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1564833) (lf 8781596011980690964492) (lf 1564833) (lf 1564833)) (node (lf 139654017433774) (lf 7785185316) (lf 139654017433774) (lf 139654017433774)) (lf 8043618169236979400728)) (node (node (lf 87421711769747) (lf 10805379108) (lf 87421711769747) (lf 87421711769747)) (node (lf 14966972619) (lf 1107963581577904142) (lf 14966972619) (lf 14966972619)) (node (lf 140204578824383) (lf 1126035154961088554) (lf 140204578824383) (lf 140204578824383)) (lf 7822230222052832739358)) (node (node (lf 57727649128485) (lf 1157560360137310318) (lf 57727649128485) (lf 57727649128485)) (node (lf 8120901705) (lf 945837291111530516) (lf 8120901705) (lf 8120901705)) (lf 3162419) (lf 9371900848231422787630))) (node (node (node (lf 110510650499205) (lf 88519813693448) (lf 110510650499205) (lf 110510650499205)) (node (lf 1531963) (lf 639588115450806284) (lf 1531963) (lf 1531963)) (node (lf 1810593) (lf 1126035154961088534) (lf 1810593) (lf 1810593)) (lf 3416479)) (node (node (lf 115459056894099) (lf 141297177231380) (lf 115459056894099) (lf 115459056894099)) (node (lf 178126521466949) (lf 78067741671438) (lf 178126521466949) (lf 178126521466949)) (node (lf 69827109511223) (lf 7785037862) (lf 69827109511223) (lf 69827109511223)) (lf 8043492070646436053020)) (node (node (lf 33537051025421) (lf 17247830054) (lf 33537051025421) (lf 33537051025421)) (node (lf 14027448525) (lf 909805197034340366) (lf 14027448525) (lf 14027448525)) (node (lf 3416479) (lf 945866979402203210) (lf 3416479) (lf 3416479)) (lf 8043744273325080887326)) (node (node (lf 1417261) (lf 639585918440816648) (lf 1417261) (lf 1417261)) (node (lf 104576584825608357357895706) (lf 84669374873622) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227973) (lf 9150539922645040398388))) (node (node (node (lf 13624369291) (lf 909815644810723340) (lf 13624369291) (lf 13624369291)) (node (lf 4094124061) (lf 76968632696844) (lf 4094124061) (lf 4094124061)) (node (lf 7449960491) (lf 1125984577425555482) (lf 7449960491) (lf 7449960491)) (lf 7822122127965194256400)) (node (node (lf 117108257235077) (lf 111059332055062) (lf 117108257235077) (lf 117108257235077)) (node (lf 58829979623499) (lf 7453178238191565750286) (lf 58829979623499) (lf 58829979623499)) (node (lf 113643749955258445950812216) (lf 115455700910118) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8043600157037493141532)) (node (node (lf 52231030431771) (lf 137449758998570) (lf 52231030431771) (lf 52231030431771)) (node (lf 119860996235410) (lf 81366276554772) (lf 119860996235410) (lf 119860996235410)) (lf 3473689) (lf 9371765736944066543656)) (node (node (lf 3288702993) (lf 9224038644374604775432) (lf 3288702993) (lf 3288702993)) (node (lf 9224371956933029609626) (lf 4563714070) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457359) (lf 9150566947541339553850))) (node (node (node (lf 7526974222789667537028) (lf 141296773939214) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8523341855) (lf 945832893064986636) (lf 8523341855) (lf 8523341855)) (node (lf 69826572574827) (lf 7784939556) (lf 69826572574827) (lf 69826572574827)) (lf 6346382606463792283672)) (node (node (lf 1253401) (lf 141297579343898) (lf 1253401) (lf 1253401)) (node (lf 14027432139) (lf 78068681326606) (lf 14027432139) (lf 14027432139)) (node (lf 138555311210682) (lf 137447141163050) (lf 138555311210682) (lf 138555311210682)) (lf 8043735265026314502172)) (node (node (lf 1319069) (lf 17247928388) (lf 1319069) (lf 1319069)) (node (lf 990910679573217428) (lf 81370840072212) (lf 990910679573217428) (lf 990910679573217428)) (lf 3260709) (lf 8855364991469339918380)) (node (node (lf 64325524299813) (lf 945830694041714696) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832803997) (lf 137447141097494) (lf 14832803997) (lf 14832803997)) (lf 3539297) (lf 9372081008709192351820)))) (node (node (node (node (lf 188431) (lf 1157502079175065608) (lf 188431) (lf 188431)) (node (lf 16510337207) (lf 945830694041829384) (lf 16510337207) (lf 16510337207)) (node (lf 778321) (lf 1107996566926999574) (lf 778321) (lf 778321)) (lf 3342709)) (node (node (lf 44531361882121) (lf 141297176576020) (lf 44531361882121) (lf 44531361882121)) (node (lf 2105533) (lf 666610812592488462) (lf 2105533) (lf 2105533)) (node (lf 16175194321) (lf 111055640805414) (lf 16175194321) (lf 16175194321)) (lf 7822338305145354944536)) (node (node (lf 120407060603019) (lf 141303753916452) (lf 120407060603019) (lf 120407060603019)) (node (lf 14966972559) (lf 945833992576712718) (lf 14966972559) (lf 14966972559)) (node (lf 2105473) (lf 111057654333490) (lf 2105473) (lf 2105473)) (lf 7600896314765679738910)) (node (node (lf 11812544648) (lf 1157562559697469558) (lf 11812544648) (lf 11812544648)) (node (lf 14564384969) (lf 909808493555908628) (lf 14564384969) (lf 14564384969)) (lf 3309875) (lf 9372026949020989390894))) (node (node (node (lf 110512261177481) (lf 1125988426656464904) (lf 110512261177481) (lf 110512261177481)) (node (lf 34638576050203) (lf 639588119879991308) (lf 34638576050203) (lf 34638576050203)) (node (lf 1712289) (lf 909811792090529818) (lf 1712289) (lf 1712289)) (lf 3539325)) (node (node (lf 46732801155093) (lf 2550407190) (lf 46732801155093) (lf 46732801155093)) (node (lf 1753288) (lf 78069889155086) (lf 1753288) (lf 1753288)) (node (lf 1684415537855774774) (lf 115454224400422) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 9371657643955939688476)) (node (node (lf 85837127663781805736230924) (lf 141304022384678) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16174948553) (lf 9224281842053018107918) (lf 16174948553) (lf 16174948553)) (node (lf 3547567) (lf 1126010965705261130) (lf 3547567) (lf 3547567)) (lf 9371927861033094037534)) (node (node (lf 103365905588364) (lf 8781289765007005958152) (lf 103365905588364) (lf 103365905588364)) (node (lf 121510733373595) (lf 2550431766) (lf 121510733373595) (lf 121510733373595)) (lf 3424585) (lf 9371846809433940754486))) (node (node (node (lf 42334217707533) (lf 141296640360460) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094009373) (lf 945832893064855564) (lf 4094009373) (lf 4094009373)) (node (lf 2072817) (lf 84670180376602) (lf 2072817) (lf 2072817)) (lf 7379409277394614468624)) (node (node (lf 6641530511650192507012) (lf 141303216979990) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 120410416455883) (lf 9224065669270903930894) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056315) (lf 130849266532390) (lf 2056315) (lf 2056315)) (lf 7822257242551085383708)) (node (node (lf 86441664369572614550765582) (lf 115459526115378) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 48933972369429) (lf 81368424038420) (lf 48933972369429) (lf 48933972369429)) (lf 3277083) (lf 8855364989270316662824)) (node (node (lf 11879702701) (lf 74770146312200) (lf 11879702701) (lf 11879702701)) (node (lf 6241869853) (lf 130849265991702) (lf 6241869853) (lf 6241869853)) (lf 3293523) (lf 9372080998813587701818))) (node (node (node (lf 7527046286980976582788) (lf 88520216051726) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12819226783) (lf 1107962482066243596) (lf 12819226783) (lf 12819226783)) (node (lf 69826438324271) (lf 4563746852) (lf 69826438324271) (lf 69826438324271)) (lf 8043483061248158040088)) (node (node (lf 84628054252200188107194376) (lf 1157540563290570778) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 13758980237) (lf 78072305205262) (lf 13758980237) (lf 13758980237)) (node (lf 114852675792889672658288700) (lf 7785185322) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9298140883638609985564)) (node (node (lf 160531650773029) (lf 111061479784522) (lf 160531650773029) (lf 160531650773029)) (node (lf 1761367) (lf 81367216209940) (lf 1761367) (lf 1761367)) (lf 3211559) (lf 7822230230848925761582)) (node (node (lf 103366442524820) (lf 909801896485896200) (lf 103366442524820) (lf 103366442524820)) (node (lf 6376087583) (lf 6979731478) (lf 6376087583) (lf 6376087583)) (lf 3260771) (lf 8043744303011894837332)))) (node (node (node (node (lf 1677860873) (lf 725164211529007112) (lf 1677860873) (lf 1677860873)) (node (lf 8120639529) (lf 1107960283043233800) (lf 8120639529) (lf 8120639529)) (node (lf 1056857) (lf 115456506216470) (lf 1056857) (lf 1056857)) (lf 3309943)) (node (node (lf 82209907429036952849055752) (lf 141297176690708) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1450145) (lf 7453151216593801478158) (lf 1450145) (lf 1450145)) (node (lf 66528305913909) (lf 7784972326) (lf 66528305913909) (lf 66528305913909)) (lf 6346391615862070296604)) (node (node (lf 8043492070650799079562) (lf 10804871206) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5436465225) (lf 1125977980355887118) (lf 5436465225) (lf 5436465225)) (node (lf 1056881) (lf 1126015363751493682) (lf 1056881) (lf 1056881)) (lf 9150422816960100646942)) (node (node (lf 32438747504683) (lf 7748263089678137262088) (lf 32438747504683) (lf 32438747504683)) (node (lf 16711885001) (lf 9224443974938138624020) (lf 16711885001) (lf 16711885001)) (lf 3408193) (lf 9150404814656219037748))) (node (node (node (lf 900812294115631236) (lf 88520081457164) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 67623924949019) (lf 666609713080860684) (lf 67623924949019) (lf 67623924949019)) (node (lf 66528037642281) (lf 84665751093274) (lf 66528037642281) (lf 66528037642281)) (lf 5756068777307456864272)) (node (node (lf 1243039680132513813) (lf 2818842646) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 57730333745221) (lf 1071934784021905422) (lf 57730333745221) (lf 57730333745221)) (node (lf 140204310192311) (lf 135247849619494) (lf 140204310192311) (lf 140204310192311)) (lf 6862963500321660567580)) (node (node (lf 8117414157133615939732) (lf 17247535146) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 185823505580115) (lf 9224317870850037137422) (lf 185823505580115) (lf 185823505580115)) (lf 3440913) (lf 7600842277067709333544)) (node (node (lf 61026049810447) (lf 666607514191822856) (lf 61026049810447) (lf 61026049810447)) (node (lf 138003676356811) (lf 111055640756246) (lf 138003676356811) (lf 138003676356811)) (lf 3195211) (lf 9372080996614564446262))) (node (node (node (lf 95118293049483) (lf 725160913396727822) (lf 95118293049483) (lf 95118293049483)) (node (lf 12684992669) (lf 1125976880844029964) (lf 12684992669) (lf 12684992669)) (node (lf 16980517037) (lf 84670180818970) (lf 16980517037) (lf 16980517037)) (lf 9371765723749927010320)) (node (node (lf 7822230220957885309060) (lf 137449758998550) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 119860459298954) (lf 78069889269774) (lf 119860459298954) (lf 119860459298954)) (node (lf 68727731871803) (lf 130849669234726) (lf 68727731871803) (lf 68727731871803)) (lf 9297996768450533867548)) (node (node (lf 8191210140627843104910) (lf 141303753916466) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 64327135158293) (lf 1071938082556788756) (lf 64327135158293) (lf 64327135158293)) (lf 3440925) (lf 9372062974519473537064)) (node (node (lf 32439284441139) (lf 74773770190856) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241755165) (lf 3355787286) (lf 6241755165) (lf 6241755165)) (lf 3162463) (lf 8043735289215570313288))) (node (node (node (lf 43432789811215) (lf 88520216346638) (lf 43432789811215) (lf 43432789811215)) (node (lf 516153) (lf 945832893065019404) (lf 516153) (lf 516153)) (node (lf 140203907735759) (lf 4563812388) (lf 140203907735759) (lf 140203907735759)) (lf 6641584554839210524696)) (node (node (lf 1269787) (lf 1157555956453589018) (lf 1269787) (lf 1269787)) (node (lf 61028331806795) (lf 1125977980355788814) (lf 61028331806795) (lf 61028331806795)) (node (lf 1153060609606779068) (lf 1071967769371164714) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 6862945487022662680606)) (node (node (lf 3691323431) (lf 141301337882706) (lf 3691323431) (lf 3691323431)) (node (lf 14967038163) (lf 81370840088596) (lf 14967038163) (lf 14967038163)) (lf 3244331) (lf 9371783754641110941742)) (node (node (lf 1499191) (lf 74774575628296) (lf 1499191) (lf 1499191)) (node (lf 8523603999) (lf 137447141163030) (lf 8523603999) (lf 8523603999)) (lf 3211625) (lf 9372081013107238862932))))) (node (node (node (node (node (lf 9799024772) (lf 9372081028500401651824) (lf 9799024772) (lf 9799024772)) (node (lf 65424633258023) (lf 945830694041763848) (lf 65424633258023) (lf 65424633258023)) (node (lf 17114587351) (lf 7785185302) (lf 17114587351) (lf 17114587351)) (lf 3457393)) (node (node (lf 113811198713999) (lf 141296774578190) (lf 113811198713999) (lf 113811198713999)) (node (lf 96718788214909369626001440) (lf 1107962482066341900) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 139654084812974) (lf 115454224400420) (lf 139654084812974) (lf 139654084812974)) (lf 7822230218754297856024)) (node (node (lf 1270064574955225115) (lf 1157562553523453978) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 14027448523) (lf 78072305238030) (lf 14027448523) (lf 14027448523)) (node (lf 115457138711704186097745982) (lf 1126015363751493674) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 8043564129339985739806)) (node (node (lf 22542605918217) (lf 141303753916520) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973401625) (lf 81367216242708) (lf 5973401625) (lf 5973401625)) (lf 3457325) (lf 9150512897748741242926))) (node (node (node (lf 22541666230281) (lf 88519813398536) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622837) (lf 9224479997138087886856) (lf 16711622837) (lf 16711622837)) (node (lf 1826977) (lf 1126030756914511894) (lf 1826977) (lf 1826977)) (lf 3244411)) (node (node (lf 10403094675) (lf 141297177133076) (lf 10403094675) (lf 10403094675)) (node (lf 1459212463857270853) (lf 9076464695083194810382) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1675407238955171892) (lf 115454224252966) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 7526983236581629083676)) (node (node (lf 15944730714125) (lf 8657600550) (lf 15944730714125) (lf 15944730714125)) (node (lf 7583965257) (lf 1107963581578117134) (lf 7583965257) (lf 7583965257)) (node (lf 3187075) (lf 115456506216516) (lf 3187075) (lf 3187075)) (lf 8043699237328807100446)) (node (node (lf 1342130966160048171) (lf 639585916293333000) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 50033349713947) (lf 84666958954518) (lf 50033349713947) (lf 50033349713947)) (lf 3547567) (lf 7822338320538517733428))) (node (node (node (lf 13624254603) (lf 88520081621004) (lf 13624254603) (lf 13624254603)) (node (lf 1126004373065261210) (lf 9224038646573628030988) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1621361843598065704) (lf 1071941381091803162) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 5829873768000938803216)) (node (node (lf 117110136283283) (lf 17247387670) (lf 117110136283283) (lf 117110136283283)) (node (lf 118761216090248) (lf 693632410490978318) (lf 118761216090248) (lf 118761216090248)) (node (lf 2039929) (lf 111058459639846) (lf 2039929) (lf 2039929)) (lf 6862999529118679597084)) (node (node (lf 52228882915351) (lf 10805477418) (lf 52228882915351) (lf 52228882915351)) (node (lf 119861130461395) (lf 1125977980356427790) (lf 119861130461395) (lf 119861130461395)) (lf 3326229) (lf 9371729708147047514152)) (node (node (lf 130854635823246) (lf 666607518621007880) (lf 130854635823246) (lf 130854635823246)) (node (lf 9224371956933029675210) (lf 137447141048342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457357) (lf 7896161328929044070458))) (node (node (node (lf 112710479126669) (lf 141296773922830) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228309023) (lf 76969169698828) (lf 4228309023) (lf 4228309023)) (node (lf 16980222125) (lf 115454224154660) (lf 16980222125) (lf 16980222125)) (lf 9372026932528314974224)) (node (node (lf 3691241495) (lf 88521021145114) (lf 3691241495) (lf 3691241495)) (node (lf 44535388872717) (lf 78073110495246) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654890217690) (lf 1126035154961088550) (lf 139654890217690) (lf 139654890217690)) (lf 8043699236229295472668)) (node (node (lf 270361) (lf 17247830084) (lf 270361) (lf 270361)) (node (lf 119311307530389) (lf 81366410887188) (lf 119311307530389) (lf 119311307530389)) (lf 3178789) (lf 7822230229749414133804)) (node (node (lf 29140480991253) (lf 74769609555976) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853149) (lf 130849266024470) (lf 14832853149) (lf 14832853149)) (lf 3473761) (lf 9371900864724097204300)))) (node (node (node (node (lf 122889) (lf 17247830049) (lf 122889) (lf 122889)) (node (lf 135252682408119) (lf 1125974681820938248) (lf 135252682408119) (lf 135252682408119)) (node (lf 17114587295) (lf 111057654333462) (lf 17114587295) (lf 17114587295)) (lf 3178869)) (node (node (lf 927837191354318991) (lf 88520618328084) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 2105535) (lf 9076743917160580661260) (lf 2105535) (lf 2105535)) (node (lf 1974385) (lf 945866977925742628) (lf 1974385) (lf 1974385)) (lf 7822320290746845429784)) (node (node (lf 102814874558611) (lf 17247830052) (lf 102814874558611) (lf 102814874558611)) (node (lf 16040714443) (lf 1125977980355821582) (lf 16040714443) (lf 16040714443)) (node (lf 9445881521099733975230) (lf 115454224400434) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 6863008537417445982238)) (node (node (lf 57727112224777) (lf 1157562559160598638) (lf 57727112224777) (lf 57727112224777)) (node (lf 5973286937) (lf 81371645427732) (lf 5973286937) (lf 5973286937)) (lf 3195187) (lf 8855401021365870575662))) (node (node (node (lf 110512261111941) (lf 141296371826696) (lf 110512261111941) (lf 110512261111941)) (node (lf 33539064487979) (lf 639588115719241740) (lf 33539064487979) (lf 33539064487979)) (node (lf 2105561) (lf 84664945770522) (lf 2105561) (lf 2105561)) (lf 3441021)) (node (node (lf 1220629) (lf 1125988427461771284) (lf 1220629) (lf 1220629)) (node (lf 14430101705) (lf 78067875889166) (lf 14430101705) (lf 14430101705)) (node (lf 1684415537923154006) (lf 135247849472038) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 8855148809891132719132)) (node (node (lf 51129237069837) (lf 141303216980006) (lf 51129237069837) (lf 51129237069837)) (node (lf 14027448521) (lf 8781559984283183562766) (lf 14027448521) (lf 14027448521)) (node (lf 3449251) (lf 9224317903835385970762) (lf 3449251) (lf 3449251)) (lf 8855419026968287068190)) (node (node (lf 24741897609229) (lf 7453124191697502322696) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510733439179) (lf 1071941381091704854) (lf 121510733439179) (lf 121510733439179)) (lf 3260741) (lf 9372026952319524274228))) (node (node (node (lf 1155085) (lf 141296640262156) (lf 1155085) (lf 1155085)) (node (lf 8389107771) (lf 76969169567756) (lf 8389107771) (lf 8389107771)) (node (lf 8255266891) (lf 1107970178647670810) (lf 8255266891) (lf 8255266891)) (lf 8043483056850111528976)) (node (node (lf 117110136316053) (lf 115459526115350) (lf 117110136316053) (lf 117110136316053)) (node (lf 1486246156383649867) (lf 693632414920163342) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 140754200477912) (lf 1071972167417741350) (lf 140754200477912) (lf 140754200477912)) (lf 7379535384781250838556)) (node (node (lf 34636696838159) (lf 141304022384682) (lf 34636696838159) (lf 34636696838159)) (node (lf 119861130453138) (lf 81366410772500) (lf 119861130453138) (lf 119861130453138)) (lf 3490073) (lf 8043618178033072422952)) (node (node (lf 3288670225) (lf 74769206788104) (lf 3288670225) (lf 3288670225)) (node (lf 6241869909) (lf 111055640772630) (lf 6241869909) (lf 6241869909)) (lf 3162451) (lf 9298140900131284402234))) (node (node (node (lf 7527046280383705464964) (lf 88520215838734) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819325111) (lf 76972793577484) (lf 12819325111) (lf 12819325111)) (node (lf 69826572574799) (lf 135247849373732) (lf 69826572574799) (lf 69826572574799)) (lf 6862891440528599253016)) (node (node (lf 13745439023113) (lf 88521021358106) (lf 13745439023113) (lf 13745439023113)) (node (lf 114912724082829) (lf 78069889286158) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654822838458) (lf 111055641018410) (lf 139654822838458) (lf 139654822838458)) (lf 8043744272225569259548)) (node (node (lf 1319065) (lf 141303753916484) (lf 1319065) (lf 1319065)) (node (lf 118761551708308) (lf 81371645378580) (lf 118761551708308) (lf 118761551708308)) (lf 3309861) (lf 9371873825534146887724)) (node (node (lf 64324987297813) (lf 74769609572360) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376087639) (lf 4563812374) (lf 6376087639) (lf 6376087639)) (lf 3162467) (lf 9150666037728258162766)))) (node (node (node (node (lf 319503) (lf 725157614459142152) (lf 319503) (lf 319503)) (node (lf 3825655833) (lf 1125974681821003784) (lf 3825655833) (lf 3825655833)) (node (lf 761945) (lf 1126010965704917014) (lf 761945) (lf 761945)) (lf 3211639)) (node (node (lf 82208726765350394861289480) (lf 88520618491924) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1515697) (lf 666610812726706190) (lf 1515697) (lf 1515697)) (node (lf 1153054011731607728) (lf 115454224187430) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7896161310237346398232)) (node (node (lf 120409073901723) (lf 137449758998564) (lf 120409073901723) (lf 120409073901723)) (node (lf 16040714383) (lf 78072305303566) (lf 16040714383) (lf 16040714383)) (node (lf 1056895) (lf 1071967769371164722) (lf 1056895) (lf 1056895)) (lf 7822257243650597011486)) (node (node (lf 12349415560) (lf 630578717172793352) (lf 12349415560) (lf 12349415560)) (node (lf 14564384921) (lf 81370840334356) (lf 14564384921) (lf 14564384921)) (lf 3326259) (lf 9298276001523035996206))) (node (node (node (lf 110512261243017) (lf 725157614727577612) (lf 110512261243017) (lf 110512261243017)) (node (lf 67624193450011) (lf 8781289767206029213708) (lf 67624193450011) (lf 67624193450011)) (node (lf 9445732885817342951584) (lf 84669374955546) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359103)) (node (node (lf 46732801187861) (lf 10804838422) (lf 46732801187861) (lf 46732801187861)) (node (lf 1753294) (lf 909805195020648462) (lf 1753294) (lf 1753294)) (node (lf 140204444672215) (lf 6979878950) (lf 140204444672215) (lf 140204444672215)) (lf 6641584557038233780252)) (node (node (lf 86322065875085) (lf 10804936746) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728595) (lf 945833994053369870) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 9224444009022999085138) (lf 3293453) (lf 3293453)) (lf 9372026940224896368670)) (node (node (lf 1433647) (lf 9076437670186895654920) (lf 1433647) (lf 1433647)) (node (lf 138003542139035) (lf 2818867222) (lf 138003542139035) (lf 138003542139035)) (lf 3457353) (lf 9371900852629469298742))) (node (node (node (lf 42334217805837) (lf 1157560353560641548) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107757) (lf 76972793446412) (lf 8389107757) (lf 8389107757)) (node (lf 1974477) (lf 945840589646626842) (lf 1974477) (lf 1974477)) (lf 7526983229984559317008)) (node (node (lf 7822122132367603810436) (lf 10805477398) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 119860593524939) (lf 78067876003854) (lf 119860593524939) (lf 119860593524939)) (node (lf 69827377979483) (lf 7785480230) (lf 69827377979483) (lf 69827377979483)) (lf 8043618171436002656284)) (node (node (lf 122606218076303) (lf 141303216980018) (lf 122606218076303) (lf 122606218076303)) (node (lf 51132995625029) (lf 909808493555531796) (lf 51132995625029) (lf 51132995625029)) (lf 3293467) (lf 9150512894450206359592)) (node (node (lf 11879702697) (lf 74771354271752) (lf 11879702697) (lf 11879702697)) (node (lf 8389369941) (lf 7784939542) (lf 8389369941) (lf 8389369941)) (lf 3342675) (lf 7822338331533634011208))) (node (node (node (lf 1171471) (lf 141296774184974) (lf 1171471) (lf 1171471)) (node (lf 17114325167) (lf 1125976880844161036) (lf 17114325167) (lf 17114325167)) (node (lf 69826438094895) (lf 115454224187428) (lf 69826438094895) (lf 69826438094895)) (lf 6862900447727854010392)) (node (node (lf 972878685320454292) (lf 88521021653018) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 14027432077) (lf 1071934784022036494) (lf 14027432077) (lf 14027432077)) (node (lf 14020102025499227422780) (lf 137447141310506) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 9371927859933582409756)) (node (node (lf 160532187643941) (lf 1157555959674814538) (lf 160532187643941) (lf 160532187643941)) (node (lf 65426781003799) (lf 81368424169492) (lf 65426781003799) (lf 65426781003799)) (lf 3309863) (lf 9371765740242601426990)) (node (node (lf 12349513876) (lf 945830694041731080) (lf 12349513876) (lf 12349513876)) (node (lf 8523604055) (lf 130849266090006) (lf 8523604055) (lf 8523604055)) (lf 3309923) (lf 9150548947436481200212)))) (node (node (node (node (lf 2751602697) (lf 88519813136392) (lf 2751602697) (lf 2751602697)) (node (lf 8120639513) (lf 1125974681821151240) (lf 8120639513) (lf 8120639513)) (node (lf 1056849) (lf 130849266532374) (lf 1056849) (lf 1056849)) (lf 3408249)) (node (node (lf 79724190736521) (lf 88520618704916) (lf 79724190736521) (lf 79724190736521)) (node (lf 2105521) (lf 7748299121773691174926) (lf 2105521) (lf 2105521)) (node (lf 68727329169461) (lf 135247849406502) (lf 68727329169461) (lf 68727329169461)) (lf 6420178592157042720796)) (node (node (lf 8043618172539944263826) (lf 17247322150) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 5436465169) (lf 945833992576860174) (lf 5436465169) (lf 5436465169)) (node (lf 2105599) (lf 137447141605426) (lf 2105599) (lf 2105599)) (lf 9297996769550045495326)) (node (node (lf 58827026571307) (lf 9076428662987640897544) (lf 58827026571307) (lf 58827026571307)) (node (lf 1794139) (lf 84664811470870) (lf 1794139) (lf 1794139)) (lf 3440961) (lf 9371765743541136310324))) (node (node (node (lf 900812294652502148) (lf 725164211797442572) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 67623924883483) (lf 666609713215078412) (lf 67623924883483) (lf 67623924883483)) (node (lf 62129453998121) (lf 84666959052826) (lf 62129453998121) (lf 62129453998121)) (lf 6346364587667236257808)) (node (node (lf 86321931657363) (lf 10804871190) (lf 86321931657363) (lf 86321931657363)) (node (lf 57729259970569) (lf 78073110380558) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654621749462) (lf 137447141310502) (lf 139654621749462) (lf 139654621749462)) (lf 8043555121041219354652)) (node (node (lf 8117414157133615939724) (lf 141301337702442) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 185823505596499) (lf 1071934784022577166) (lf 185823505596499) (lf 185823505596499)) (lf 3457297) (lf 7822203205952626606120)) (node (node (lf 61026049777679) (lf 666607514460258312) (lf 61026049777679) (lf 61026049777679)) (node (lf 138003407855819) (lf 115454224138262) (lf 138003407855819) (lf 138003407855819)) (lf 3244363) (lf 7822320309438543102010))) (node (node (node (lf 112710479093899) (lf 88520215674894) (lf 112710479093899) (lf 112710479093899)) (node (lf 4228341815) (lf 693631310979350540) (lf 4228341815) (lf 4228341815)) (node (lf 16174915757) (lf 2818883620) (lf 16174915757) (lf 16174915757)) (lf 7527109330774125920272)) (node (node (lf 2080579607) (lf 88521021095962) (lf 2080579607) (lf 2080579607)) (node (lf 119860593516682) (lf 909805195020763150) (lf 119860593516682) (lf 119860593516682)) (node (lf 69827243499579) (lf 1108016358136594470) (lf 69827243499579) (lf 69827243499579)) (lf 9371783744745506291740)) (node (node (lf 999903581619609742) (lf 137449758998578) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 64327672045637) (lf 81371645263892) (lf 64327672045637) (lf 64327672045637)) (lf 3473693) (lf 9372080988917983051816)) (node (node (lf 168228903354419) (lf 1071931485487022088) (lf 168228903354419) (lf 168228903354419)) (node (lf 8389369885) (lf 4563746838) (lf 8389369885) (lf 8389369885)) (lf 3318163) (lf 9150539933640156676168))) (node (node (node (lf 43433863553039) (lf 141296774479886) (lf 43433863553039) (lf 43433863553039)) (node (lf 516145) (lf 76972793610252) (lf 516145) (lf 516145)) (node (lf 140203907735727) (lf 111055640870948) (lf 140203907735727) (lf 140203907735727)) (lf 7379454317788934766616)) (node (node (lf 32437673631771) (lf 88521021751322) (lf 32437673631771) (lf 32437673631771)) (node (lf 52232104534031) (lf 78068681359374) (lf 52232104534031) (lf 52232104534031)) (node (lf 2089087) (lf 111058459639850) (lf 2089087) (lf 2089087)) (lf 8043537107742221467678)) (node (node (lf 3691372583) (lf 1157555960211685458) (lf 3691372583) (lf 3691372583)) (node (lf 16577650899) (lf 1071938082556919828) (lf 16577650899) (lf 16577650899)) (lf 3260715) (lf 8855337970971087274030)) (node (node (lf 31339772796951) (lf 1107960283042988040) (lf 31339772796951) (lf 31339772796951)) (node (lf 105785658223678075989245982) (lf 111055641018390) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309929) (lf 9372026971011221946454))))))
set_option maxRecDepth 524288 in
private def p20503 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94c3ca88d5062e122a129c8bb11860304430851f0a4a0a7c14781c301a70c5c24240c18a4a147c14f828f00ee06e46fa40bf82ce03d404e80618a96188429e405f8ff2034c3d7405d8a42147c29288070a46201424c849b0ff2033c3d7405b837a24ba018c29f05360a541478dbd0012013c018800705420a6c21780f7015e148428f8525100e148c40285150856109414780a70152030c06080bf02b61fe43d786f90e6e0f5c24c82531022256c4808561020214cc40086330796135427a403185420a6c21780f7015e148428f8525084a0a3c021815f0e6e00c437c805f00ba11a2018c163008a013c290851f0a4a201c29188050a2a0a541ef825912b6156c296859d00b61dc4018875b043a072c143826704c600bc13787d28063147c292803700621f8433381cd1be5016e290851f0a4a201c1ef8163009e256c2ad852d0a76010c00d829f051e016c03086670d120c9404e81c91beb07043ca4df38a4a147c19481650a7610bc14d809d003600a46db86989b7f059408083f51b7e04ca69dc5eb0a9d24b669d892c9be3012c0034def814e371a4adc259026924c6054834a8f6b126c3da454392b624c414d828f11b208342a14ded853e0a6c0cd47eb887a1faa6f4cde90bc137ae210853f8a9618842f245318a6214fa6f4c6390ac5379e07a8de10269362e2c786178c4a185a6b8c33b1b16077a089c0450225355605286669a9b1494291851f100a1a643ad87e1088200ac41748db92ba236c499496f855a197632e81768a87081401745358a6a150a3f5c027105d1fa60a1887e8a5314a46a647e788660a8414f80350149083e1078207005d1ea66ed82ac8bdf17bc21c474d887235c416746898f520794290852508d206b428f85230fd61fb43f4842f0856379c24c87e706d61a24264843b1aaa25bc3a689148d13243c34489669bcf149428f85230fd6379c3f447a98a42149428f85230fd61fb43f487a90936379e290852508d206b4489898512da10ec21e82a91bcb19740ba4de385360a540f94de18ab618b42a446078a62181a260c5230a3e13026ebc009000d367e05783728f7b02a400680068f77011c00347b9809a001a017c51f0a461eec29087bd05360a540178dd713091ede0e9832b09251ed612984f88f3f18b431546898d120ab23bbc4391b3e17ba3a6c2a70d1316cc2b881788cbb15bc2d8c5df0b6100be3db851f0a4a1ee429187bb08761ed421e874d0a421ef4219842f08560a8414d8295058e07cc00d8035005e00dc3cf865d0d12126c10c816903a60cac1c8895b1226079c45680f50152152c06a852f0eee14f409f804f01391ede28f85250f72148c3dd843b0f6a10f43a685210f7a1454219842f08560a6c14a836b058e07cc3db801b006e1e7c24c838907ae1a241298219102213e405a863501ea154629a85509bbf0a5414d81f49bbb0aa46edc4390b52376631185ee9baf126c0f9879e9bab10ac15082950282029c09f4dd3826237462b085330c6613e23bbc0071262147c14f828f0092252444381c103721dda6e7c23b1b1935861728d609b9b10cc2178009058d372e290851f09ce0f0c6b14dc98156371e02480068d8307bc0bc440b8a3e102c21b411587ce045409f425784ae093c12586c084af1af412b86dc82bb36fc09a4113851e10940ae410f8226043c003425b84b605b40628111027904860228006823f0484002811e9b8b0fa417c4dc38b3a0a1a6a1c4391a86069a6e0c5350bd936fe210855b0c5a178a2c2c62d0b0917a629985e9084117262f585c88c6f18e431b45538c32154a421c84310820a8a48bc91712320a8a6dec16f1b6e10bc1514dbb927224dc1514db9923a247c151426f84de090a44cc6050afd225e44b88990545357e1678d5f035136de0b780f89b6b16fc2e84db38a1213122ccc6390b3136c6316855a9b5f0a1c30386090b4136b62e88dab8c32189a2f8c5f1087121c60dd81bf10e136a60dc81aa9b4f35e42b9458385f63572295c52b0b05369622982d31abe06aa2bcc52b0af1361e292851f090916fe30c85be918f361c4ae820b118d15f62be81750a5215aa6d1c3591b2515c629585709b4311346a54d9f8a4e159c0bc457b9af215ea6cec33d1b370ab46cccd570b9d365e1ba833e9b2b07846c5833c8bab177c2ea45f58bea10e26c9c439067a17d62fa85d38c0a174a6c8c2b90565363e11c8d6a9b1b0cfc0f18d8b8baa177c2ca4d8983d206240bb4d638a42147c6b184e89b0f081c46d4d85840e35ae21c8d6b03c5360e291851f05360a3c10684c09acb35942344d81824e02f246dc20511b535fe10381e29afb17d421c4d7b82f216346bcc6230acd35de6b98d759ad610e26b9c1e903c135c66a085be9adf07ac6b6c43903c235ae2fa8d698c0a164a6b3cd45035135961708d3c9abb35741694d63852a0a3c1214d6185a235641544d5f8b02170e2ef85c29a7b3574168475d889a34f23acc5250a46147c3ae875908e21d126aecd470b7d356e16882ad1ab316ec6abc6230b513556291851f06fe12fa6a9c043013e02326a8c0091a9f010c0034d4d8afa06a26a5c4391a8606aa6a4c6190af9351e29485f38be610e269ecd3d1a8b10e46a1c57d1a8318642f945758c4a15d246ac8d50376230a69fc1bb089a06aa69ec1bb035534ee4a181bb130134e614f829b0325) (ReplayFast.packedGroup 6 0x1a6c3b986fb043a09542a180b302810d8e45381fb03de1ec20e8c0310a42147c0e881d30ebe00d433442e78a42147c2918809085e10ac14d829503f60dcc3d8849d0ff9050605783730ff904fe2f585408263074c1958098824b19a43f5875e8227148428f8113008a010c39c87e911f10456150842f053603dc34d40cd82ca09641ef8dd112b503262f5856080bf017c37b86df020a1ad202fc05f0e4204043e840c786220b7a04ac095018e08f411f8938818f253c11c89608183148428f842b084a13a41e6409591d2241c11d88ec812736bc249405f820603fc39a405d847e06a2018c295006210ac150851f0a4a017437c81410126002c02f813f1baa14844038007021e04543e9880109ba13ac4c940938062147c292805f10aa049404987e080bf0a54018842b0542147c292805d0df2050429088070a46201424c849b00bd024e28f852508660a7c1508031014a199c215829500ba1be409f8dd5028220cc01480930d32221c0648dc680bb00c428f852508660a8414f829b052a0a3c02e80a51b7a199c34c80950d12014c40a80271bda1d6a04ac4330062025421582f880bb148428f8525100e0f7c12c801b01821fe402e80c70d32148c4028391043e033405887710f5d03360b28130818f0174290851f0a4a201c12c83df02ca145421782a10199017604a80310a4a147c219842f08561094150829b051e03f40ad8737020220041b2869901ee017442a896d12f20be4172868881830254290851f0a4a201c12c83df0a46201428a842f08561094150829b051e12641c480c101fa056c39b810110020f341e484d5066e13d4317852f0bb20d8c05780b3018d030628f85230a4a20142908807093209641ef81650a2a10bc150829b0a4e1a6407b80af1ba50256290851f0a4a201c12c83df0a46201421782a10536030407e82e7003602543fc85270d3203dc05384cc8a4f0e240b2821f016604c607a8de10261133617380c1009a0c760058006812b0304292851f012a20041e0842f08560daa173c5250a3e0b9c28f85230a4a201414f828f052a0a6c6de8699043e0e4421982a1006202943338165085e02cc2cf852d0a9203d401482c70fc10b9e14f828f052a0a6c6de869908660a8401880a50cce030404a8801078204943f08029102a20ac029833d0b9e149c41485a905590496219842f058d0256292851f012a10941f887f1051e0a841fa831d0e6d02561cf80c1009a03f4092842505420a3c16f82e7012a029c08e831d8622057a04ac0310a4a147c21782a1053603dc41d80950d310b9e292851f085e0a8414d8295015e03dc34c80b103e21eba063c0f70d31030629285210a3e1094150828f02b61cdc06388010202030427389068183148428f8525100e0a5414784d509ba030204ac51f0a461494402821f07221484403825907be0594018851508660a8414f81310ab614b42a485e301ea108400d80951aa9033614d82e6818f148428f8525100e09641ef81650a2a10bc150829b018e033434c82e781ee02bc02e8dd2819b031c28f8525051e10942ce82a102b61cdc29088070a46201421580e301c21ffc01780cd05ce1fe41a084e907950b9e10f839104b20f7c0b2851505360a3c24c80b30262156c18e8210819b167428f8525051e1094150815b0e6e03840718523100a0e44063839f0a42201c12c83df02ca08b41b287f9093202cc098855d11da14bc6c685d906c5031e28f8525051e10942ce82a102b61cdc14a814701fe1f4c06387f905ce1a6405980cc85cf149428f80c70ff20a3c212859d0542056c39b80ff0fa6051c217829b052a03dc05780cd85ce135412440c78a3e1494150842f05360d9434c80f70a3e149414784250b3a0a840ad873706ca1a640a1805d019a031c0258886818f031c00343658a3e149414784250b3a0a840ad8737085e10ac07187ff06820daa063c51f0a4a0a3c212859d0542056c39b80ff0fa6051c290880704b20f7c29188050a2a10bc14a824709aa0efc05680af05ce1fe406380c30f5e1a6424d82190722038c27a87ff0c560e0c18ec52d0952187c26642e78a42147c292880704b20f7c0b280310a46201428a843305420a7c24c838909ea18ac31786330a5a14bc29985490bc617642b0842106ca256c173868905aa1fc418f831d0cce1f8405287e70066006c3ad8699043a03d2408c34106d91e56292852108d11676290851f0a4a201c1ef859d0a5a145429188050c561ed46f187ae8b3f147c292862b0a42201c12c83df0a46201428a849909f1167628f852502ca148c40285490b3a1ebc2cf86990722087c0788771815e377a2cfc42f05420a6c07b805d11b11676290851f0a4a201c2918805093623622a5c16707be02c44ad454382ce379a29dc28701e6167c245c6210a95121e00680a7000d08362cf828682270a840218112821b10ac1508295021a04f2060c2470fa500c628f852500621a640608487091614ec003820d0a42201c29188051bbe1ebc24d8542841b149428f842505420a6c14780a702b6083229dc031053e0a6c00481911b9a3532245c5210a3e1494403842b084a0a541478043008a011c6b18249079a22343e984dd1001121e060851f0a4a00c434c842505420a6c147807702be083639b80e1041a00ba129c5250a3e121a060c8bb0a4a147c46180c110c2)) (q (ReplayFast.packedGroup 6 0x17ee2ea856e8bf30c5c15945f786ba07ac6b845f5857217b617d82b28bd715f40d345e7899217962f886170965178e1ac833a810b09ac04245e1845a06aa2efc4af088613fc24784848bbb0bec15b45db85f60b3a2ecc5d5067517366cd833a8b8f0b3c6ac82a6829f0e7c0a745b9874e0b4a2dbc3a7067d169e24886070b2505760b2815c81f70ca407d406782ce019a1c5c3d51b7d00d61c5803488ef013423b40dd8a3203722cdc51b0f69121e022848682670594099413582ca04d2282c5170a09141e28b85068a07145c281409782d2025a04ec169013902660b4809881eb059c07a40f182ce03c2079c16701e513e628c84f889ef146427b44918a3a12422c5c5a70b1515962f585648b2f166c2cb45598b3615622a3c59b0a8d155e2ef85568a8b177c2a245378bbe14da2dac6090b9916a630485c68b0f18242c345a58c5a176a2d1c6050c21155630285548b4318942fe459f8c46183a2cec6230bf510e62fb8438884317b421045938bce10822b3c5e50841158e2f184208ac3178421043ff8bba0ffa143c5a3050d156e2d08286813705a404d415582c6055201bc16f006d04c60b481308a9f14743db454986663712052c1710149028e0b880a2827b05b409e40a182e202820adc16b02b5125e29284968a83114c16840f782de03da269c52309a5144e28f851289a3148c26844cf8a46133a0acc16b02b1144628f85108a1f147c28744fd8a4213f212dc3e704b514fe14384211b821692299c2870b4e1692297c1e3035614b644c85928a4f00645df406f8086027c0374515862e0ada27ac1a702f605d2271cdb5067d071e21c8d410c0507160e2828b038d133622582ce82bf11240af4499883605d2249c449089e25da23dc5210a3e0f14273443f899212ca0f6c52503da10fc220843d0fb110fe29285230fde10fc3ed447787820b7a239c6050c350b9e29285230e7a1e1c21e87848583148c16041ed8a4a148c0f642c185820b9c3a2843b0e75016e02d81b9037e251202dc05b123d106e21c8dd90acd0f6630c8602871b112428083648713113c1d582d286cb138c6a386268583149429182c086c71fcc3c384710fdd0c9e0d781a88647231c45d88db0412248a18dc4e31b5a0cfa150c5250a460a82173c43d087e1e02160c7930e8611043bf42a18f221d0421e878e843b17d419f421988a2352a107c94b053e0a3c14d82951b72083c6dd41ed8eaa1d5c21d875083a308146b5415f8a0211ea0a9c5bd08f605463128600829f0bec16941418bf210e2019c4df09ba00ca092c4530e9904562298d5e82271d8c2378760806311dc2398030822323f41d5898e821f23f411f898e80ff01f403f8706821b0eac2278d3c81f700a40e68051017d03e619983e3086d037612c84f681b3037400180d8810b058c18d8085019f10846f48154812b05a402983dd026901a60b2825500a204d2033c21f0722108429f80f0806f0e5c07b403380d200dc01980430a42147c14a828f090e025201bc0cf0066010c03b85210a3e00c4150842b052a00dc00d809f000e19a4033816903a60cac04d86fb0a7204f4087810d022218e407e87d50e72200c2b1826307ea054a067c009001a00da034c5210a3e0a7c14a8069019e002c0da82e70ee6244c42a81af1291033e2158433019e0be4019804b00d2006c290851f052a0a3c0038dd50df603e404ac2430faa13a404a40678a42147c217842b06e61ff403380b3022903e6290851f0a462024150842f08560a6c14a80fd014e03dc1b981f50d361ff43d883d904a2149a067c5210a4a0a7c14a81b508d101a614f829500d206d43ca406988660a7c15080a5006610ac14782f900960c440468d87038500ce01985210a3e148c4048d8300d1030e6f282aa806f148428f82a1085e10ac14d829503f603ec17383730f621a6c06788ac8067030c290851f0a462024018842f08560a7c14d8295006607ec10e87b1087a1d7c0cd803700ce0dcc34d80cf816a1ff2019c5210a3e148c4048031006610f469c875e806702bc06185210a3e0a84217829b00661a6c06780f88067148428f852310120e4401940cf8a42147c29282a1086610ac212829f052a0a3c005815f11a21ce40a188f9014e001c089804d019706d417c84688067033c00d80330195033e290851f0a46202401882a108660a7c14d80a303360492065c5210a3e148c404821f101e00c428a882f01ea07442a785eb0c16124a061c5210a3e148c40480310fc60c9c21d838d02820b042db86090a9a203c10e80af01861a6c10f80f48187147c29080c30f6200c429188090fc610ec0a0821d101e0c9c1c682c10b6a18842f285150542109414780cf0196057c46887fd0df61ce40a883d90841030e0a080310a42147c29188090fc610ec417821d001602bc4078985121e0c9c1c682c10b6e18242a685b90bd6168c28a82a10866109414f828f043212740f680f50ffa1a6c061800702be23440898739029e028414381d30cd108764c2890f0a42147c14d829506c50506290851f0fc60a84219842f053e0a6c00d80a30cd200a407c869a80d3221c43f84c91111019e290851f05360a5445681fb112a1ec40f4889c806b02cc1ec85428067006c290851f0a46202401882a1086610bc215829f0836106419583230cd21fb40508035006601a4033804f0ebe) (q (ReplayFast.packedGroup 6 0xa7e11d8d4a85370eac11f8da480df002403742958936106c0bb428f874e0cf2137c3590555045e3d7811684a735a40ef4249801a04dc05380da841f06f46a541ed809a0f0416e41c789ae1c820cfc2090bc9057e29581aa823312a428241178a0212ba08ac59f0bdd044e0f78176822306bc36040d388a614ba017c02f0a4a147c14f828f0386034c0e0410f838e057a065c3110f0900be290851f04a600bc065898b129211346c189910be635241ec81110622043c3ca8115132504460658949005e244c129898b053e0a543c281b502262152087c2fb06221e540af40cb84a6043c0658d831319032e087802f0a42147c14a811101961134224894b129e1304274847b04dd04460878d83130d032e08780cb1b06252a065c0cb021e17bc6bc811102ea06246c189328223032c017810f0a4a14840d681af08d20bd46c18856821f00bc12985230a42147c219842f085610940878969127a259c22684c906c60c443c081bd0f3214040a089730a560452087c0cb005e094c2928521021e25144c081110992045c0a0857102ea06b40d7846905ea214208bc5230a42147c217842b08a2263c27383bf073e25fc1b583590f16018c0cf856f02e9043e01785230a42147c217842b021e1134224894f1286139c1df84c906d624fc1ac87fb08ea1e2a087c02f021e045c264836306221e3a08bc2531259043e06585f307b20504295802f053e0a540878943022e1e140da884f022706bc08941178a42147c17d815f131204562f084e8821f032c2f983d9028214ac254802f0a4a148c290851f09921d941b1879902be043c3c981a7035a06bc23482f510b5043e29085230f2e032c01785250a3e10bc21584e7077e0b541b584690f1606b424f8776819700bc12985210a3e0a7c14d8295051e2444484844d1b0624540a085f30a560f6448784c90eca0d8c1888867037a06ac0af822d09d2245a031c5d50b62018a060c3590671018e1ac805b855617b419c403385ca1d32017c253086610bc2158425053e0a6c01980c1021e0644163836b005e0c643c781ed0efa1e0c4b3402f8a3e148401784e909ce10ac21280c10792045c06580450112018c02d410f8a3e148401784e909ce10ac21280c10792032c004805a8183372c017405b82320482017c02f1232253c01985250a46147c14f829b131224d40c981bb03120b043a187590e8e11bc17382af097e0a842558994806700bc12985210a3e25dc4a2898f09d2139c116839f1222114c0888033035a15f40d440338a4a14846b2402f84a6124c0178977128a25a401982fb00b624440608111022a06b40878487115104560ba856f0f1a15aa088c25308e22602087c5250a4211a417082cf0b76355c156836113150306129802f00660bec4bb894509261354290851f052a0a3c0878111049203043e8876d0f9d016e219825300660bec0178969128a25dc29285210856214417c82e508d206b408a823b12ad00ce0198253005e10cc217805b11060acc0658d53058d00ce129802f128a094c4bb84930066149429084390282170c2958541041e069a019c0331a95083e0d6876e80c7032c292852100c501963cf856280c7018c03284688063376c155402f89aa00bc6c18793041d00be26a8295051e09140178d8304a6124c4ae897b047600c437b402f89520a6c147821109521404191802e8def1dec37b47b5847635aa018c0310ded0d8e3b285250a46147c1b1421d874a087237bc4390b86050429585250a421d3416982e100661bdc23447b189921404258c4b10f5f11cc6be478d8b863524169803303511e266ba81de8f0725f41ac89848efb149428f878d0f1211bc3c1477b8a4a147c3bd877c8f1f0a7c14d8295051e21c43c78db88f2b25240de88868f27253c280894a8ef711bc3bd446d88da10e23c8c5f10b42111a3c7c1bd037621b2089c5250a3e044a3c3c1bb1a851dbe17084688edb135c6ae476580621494291851f0f2611bc3cc40cb8a4a1484219842b053e0a540654471831224ba089c47102261d92238c0310a4a147c3b684710edd1e1602382f505b507b6160803103d912660d784988f0321d443b84368eff0f0c055834c8ee70764052477180222f3230fc2390c3d1d8e15c82b48ec31e7c6e1475f86a20e7c1a6475b803232aa3abcc49047232b23aac3c301560d3a3a8c01517991d1610481e28e83056c048473d85660e541c142a391ea23cc151473b8992111a39cc20703011cde10381de8df7132425146f986b22e0237bc1ad03511b7e1ba82b08d6b0e9c2f984390b7e175430045dd8bba16da34dc01313691a665c080a718911a2619d85ed85720dd415a45298bda0b4a03ac01515b901c603a800100e10eee1a6834b06f20eea144c5290ad5085629681e08427085414482128cd308246b546678412363a31cc4c9041612ca316c019177518ae00c8a4886d302a41b4834c8bbf13242ef45db8572176a1ddc3b1077610da2fac0a906990a9e19d85d10b9e16fc6ab82cf0bea0a9a313c4ff0969189610486188c47087c29f4621837a069a30fc2070a5d186e2b282868bb3176430e461983d2077a0dcc1b9034d184626484a48c1f176421c4609874e34f2302c2fb0e99180e0f581de8a17142c24245db8bb60aca300c5b705a617761ba85dc8bfb0e9c15982b505f60dd41698db50b6d) (ReplayFast.packedGroup 6 0x47c1dd883f0e0a23c447f880d086210b40b785f506d61f9434b87f70e561f1c3fa86eb05c60e44126838a8b0b0a34149816b02da047c14c829d054622c4481837711fe0b8447785f50b990cc60b5816d023e0eec41f87050661132e02382dc866310c41ba828d052605ac0b6811f05320a7415188ff085a23c4477836b0bea0cc417085cc866305ac0b6811f11fe0eec41f88ef0bea161426588f706620afc40e44cb82d605b408f88ff0bea0a6421884d112060eec40687d70dc21efc39187df0fba0b8c12684ca8e6b06bc3bb471f81b222421ddc16b02da047c1dd88e68dbb120c36e43bb8e3e05ac0b6811f11c623fc47785f507760b8415685b1065a23ec39a830f05bd1cd6025873487770eec39a45f585320a4c14e828d06a20d641b082a30bea224239ac01710c51cc622687868e3f05ac0b6811f11e2239c229871f0e9a05ac0b6811f11e2239c4718731035e237a398c16b02da047c17d84531a8a05c40b581b9034e218c0db808e8e3f05ac0b6811f11e20b94477447982d605b408f871f11cd043e224810e88db11b423c471f82d605b408f890502d605b408f84511afa35a4475823b0e3d1c861bf834e8e3f23fc4758d7311bd1c2e0e984908b4f074c19585a68c470e4431144b58a0212d2382c04705ea0b72380c0510da1138e27182d08d83081c3c444cb89960e2a26ec3a51a79071e0e384dd09b21cd20e3c1c70e311a3e2a885350d8105360a6832b03a614fc143812b025e04fc69d8131028603c20a6c1d30299019e0e98391043e0964033814d829a052c0a38287027e34ec347406784b20f7c19581d30722087c29f84210292051429a8131024e019a37bc16b0e3205b4136826700be12e43d943299a7604fc1c78328843710c40b5821b04561bfa37ac431053218ec379c5050952134225bc431053212dc26846bb82d605b412f82650e2212e402f40ef8436073c013828701de04fc35d46e788620a6426844b988620a6425c84d08dbb109c14686db89da1442194c02906521b0607a86bb824e0272077c027039e03bc07a46b782d605b4082810309ba1aca349c16b02da1c7408086da892705ac0b684928d2305c40b5865306560c7c38d847d0e2919de0b5816d02de19bc08086768d1f04c409380f0846305c40b0816d02de1b5c37a86f30c9e19d43788231046e146410f81d3065614cc30684908d0b1bcc07f87308cff03fc1ef87328cf705ac0b6816f0cf603fc33a461b81c2085c30d81548cfb05ac0b684df09b20b0233cc16b02da135c249c4930e3d19c60dd861e8ccb0e640fc465d85660adc2c2c2b906ea161232ac65516de0d6c646465586b20d745b54169835e05d202cc16502d20162325c40902b5089e11384d28c830ad419782b68bff154c085440f881e143a251c3590c210cb6226843883b70cb40ed834f09460d322f0c35b067916ee001806c8b0714242424577801a035a2b9c42d086a109c2188781009e00241638817057e007a198c17102de002401d40c186b2160c060420d840a36320f8c17102d60c4404541919af6078205bc1e71ad90106006806c803f10c40b8816d085a05bc020800d003e192c32080b701660dcc33240b78082003405b888e81df122c10640b7803e05c40b5865502de037c320401f8082003400f800910320044447401f808203bc0008003001a00240b7816b0cf205b4338801f023a1a4c080881d002222c200fc16f02d619e40b6867103e202dc34783310d22064433f80e9003e206a0c8c299053a06420f8c299052605bc0f8868481df010400480ef003a209a077c041001203bc2b980270082002440d4573808200342b980b1053205ac14980df03e21c2a2b9c041001203bc013816b02da1a9406f881a81df03bc14c816d053a08840c886ba81df207c07788b2808305ac2b9816d00821a922b9c57301be20f22b9c16d02de01043384221816602c4238404182e205bc42282210082004c4094331886210b44084221908a088441c8331107a08144244331830600040b8816b02de0cc432086790ae606dc03d8089106d15ce425829905260a741468843030215dc2b985b11af20aac05b81768663060c425829905260a7414680b3016211c4421422185320a740058190810f0cc404340238a8a16c405d80230555075e1d4833e80c3087c1c880f300c2026a0ccc22103ae06621ccc39907260ad22c2c33b0b073664155457d8b6217fa0ecc04b06220b6a050c5470b65021e0ec80870141147e15982b70803100428f452f85ca0aa223dc33d08f61842292c2bf0551148e1df834e8a430ebc0fc451f872a03e2260c30105a512be122811a89470e4c20281f8886f11443da43e38a1212fa12ec3bf05b904f6021809f001201bc036825d02790eee02582dc8447088c269422b8456134a099c3df0f3e36c42c284f7026608fc0d842918cfa1d2c05986b683b70f8c1f4834c814701cc03681db014500be01783ba81f300bc07c41f9805e10da0fbc1f9052207da24fc11509450b0616087328927040436e42198476086223dc5d50c2511d62cb81e088e319741554433873e365a217c1eb0f1110ae373872701fe1f0a212c0ab078604721ecc69d0e0a040c3804363813e00ea191c5d505a60bec6cb82b685cf0dd42c182b685ab08fc0d542cf840a077a160c7cf01fe1bd2150c23b0a5d)))) (q (q (ReplayFast.packedGroup 6 0x146404a816b0d5a098c0b7867502e2193c08f8161012e136402f80770dd201f41fd861b0c461b3425c833080ef1354213828d02d605b408f82c100ca1b5c26c805f0a2211ac218829900ee134c118409782da019436b824f0a3205ac356826302de19d408f84310532058427b86290c6a18dc2998217043e1b3419884b900be0ff4379409582da019436b816b0d5a098c0b7867502e2193c08f843102c2107c20c832506560c7c215838b0dd2117c22d82c104ae01dc27b86350a66085c10f80b30d9901de08f842702d605b414684d509b2019e02f847d0a21019608f817102d6019433d80ff0cb20254064806704fa08dc35d8331072201dc160867f01ba18bc318848b0a6203bc07a80f3024e005404b40ef823e019407f816b02e2196433d80950192019c130870704be03c43884077823e019433d80ff012a032403386bb06620e440b5816d04ca017c130870704be1c4411a81710cb209342138161086a03bc1c5832b01f60f64233872700a60f74096860b027e17242f4809905d20bfc03b82c90e52120c18c412d82e205ac32c832b053a0a34385812988d6070a07dc32b00a206c42c4813f013a03c600d802703321bfa077c16b02e219640b6845b08ba1c9c0388053108d03260b8816b023e019407f865902da147428c838b0e66116c22e872700e2014c405409582e205ac08f806501fe1964213816d051a07340e481d307b21c1c1c5845d012a02fe23f86da812b05c40b5811f00ca03fc32c81d3071605b40e683d908ba0b0427581c7129a08e44af406782d6047c03280ff049a19ec0b0816d052610b40338413070e0e443968331096e086c02f85330dea135427e867c80cf05ac08f806501fe19ec0b68067042e087c38883310972017c03f82c10cfe19f406e86290c6e02541fb872d09761b9a04ac50509521b9a03fc293085a01a627784fc80cf05c40b5811f00ca03fc32c824d0cf610c40b084350ab614cc6e182870b0e16a430386351b6234ec1948725012a03bc03380690a7e04ac09a80f480d3047c03280ff02d61c940b88659049a10d414e8411017e12441c5849700d20b0427b81c708fa11fc03f872880d305c40b5811f00ca03fc32c824d0cf605b422e845b07b21c9c02881b300d2088417540bf882201dc0b5811f00ca03fc0b88659084e05b421a828d08d60c0c394831905920abc39683f700be144427684610e4e014c174406782c201941268dc3012a14cc31a855b0c0e14c40b8816b023e03fc32c842702da0a3403380990822014402983d90856119c22f82c1071613dc38584d5038e11ac288409582e205ac08f806501fe1964126816d064a0cac215838b08b6117c16083d900a204ca033c55b0a7e14c4097809880cb05bc346813106620e4428d80bf025205c4331816b0e32047c0b080650f96074c195814d02920514135826700c21de4151801b004e06643a7406582d61c6408f816d086a0a74032826d04d6017c3bc847f092d019609883310a3602fc04a812902e2198c0b0816d086a0a7424b80650a66019c31a876b00a2214c038845b05820f7c27c406582de1a3409883310722146c04a812902e2198c0b58719023e05840b681cd03921dac3bc812d08be11fc16087c300be0f7c27c832507fa019205fc16f0d1a087c1988217054610c4111409582de1a342188095042e087c15180b384460cc204ac42d02de1a342188095015e02cc1b987c8812b05c433180950ed60734094816f0d1a047c0b080bf083a105c1c880690662032437b8286817f05c433180950ed601440e6816f0d1a10c421a80fb0f8203c420c80bf026b006c16340f182e2198c0b7868d012a1dac02881cd025205ac38c811f0862058403485430aba0324013848b0e9e03c411581450662146c143413188620a642694095825205c4331816f0d1a05ac38c811f08620a64149812d058214641ef8067050a074c3e584d308be0cc43e1849b07220c9402987a503f602bc09a815d0aba051c24580f080cf04b416083df02e2198c0b58719084e10d403387cb08be1f0c1928053012a14c42d4809905d201dc03d807d05921de43e28481063102560b88663025a0b0403387cb08be1f0c029812902de1a3414c82930abe02542a580af03ea1e92033c51902e2198c0b7868d02d61c6408f84310532058403384d3066104b609481710cc605bc346845d08ce1f2c3e1805307ba04b42af8135015e04c405887a482630a6414981f4825b05c4331832b03a6109c21a85310b52181c09882e9092201dc18082c908d60c643e24129823e0a041418255025a094409482590ed61e943e7845d0f960eec0b88663065605bc3468431017e0e441138330877705c4331816f003a1a32049c1d30656024a1c5c16b02da1bc407f872e8663047c19887cc8583047c0b5816d05810cc60b5816d0d090a8e08f816b02da1ecc38781010d95047e0b5816d023e0eec41f8479066213b41c584f10e0a23c4390828d05260a6414e82a311ce114c47f88df11d607cc0f4858502da05bc1a8835d0e3d0cc6198847902d605b408f83bb107e13b41c5834d06a213c4473870511e2114c47f8431085a05bc1b9800d01aa07942c2c5ef0b3e129a1c5c17102da0014001806b08ce01b2198c299086213440b5816d023e240c149829d051a0a8c19888b106ee1614477816b02da) (ReplayFast.packedGroup 6 0x8d40334035852610b426a84fd0d6d00760b5816d023e00a402f806500c2006c081816f020a19ac1c881710c8e146c2138161051a00d413d82610d3e01f400e86b309ee18cc2f4832b017e1aba00ec0650a36047c030801b020604140b5816f02da19ac1c8803504f6098434f807d00f6162c11a827f02e2191c0b0829d051a00742c9860700d21a9c04983d908ba1abc09485a6812701540d84069803a05ac0b6845b00d21aba03ec16b02da01f2034c29d051a04a4248403582d605b408f806500c2006c081816f020a19ac1c8851b006a01a41ec824b00f601f61e983d10d661184353407b8c6a05ac0b0816d084213dc00e86b280d305b40b8816b0c8e05840348421064a0cac353845f0d5d01a60b5816d00d100d6032811f00c2006c081816b02de05b4082866b043e05c4323851b02c2019c1ec803500d30f4c1e886b308ce1a9a01ac11f02da05ac030801b020a0584032851b020605c4323816f0cd6087c03383d9006a118c359406784960734299403580ca047c030801b020605ac0b7816d020a19ac10f839102e2191c28d8161049e13dc299863303a607342f486af07b20c9422f86a68053019408f80610036040c0b5816f02da0414335821f072205c4323851b02c2137c1f9826500521acc1e9824f09ee18cc31a85e90a660c9419581cd0d4e1abc22f83d88053006c132806107e6137c032811f020605ac0b7816d020a19ac10f81710c8e146c0b0802907a21a9c22d84670d5e0f640e9824b012614cc21d863b0d4a141c282846f09561aa415786aa8053047c030801b0206041400e826507e6137c032816b02de05b433583910a360a640b0828d0ac218dc28284a9095a0844350401d82da05c40b58647064a0cac353845b0d5d006e030811f006a040433b801d023e01840148035020205b41e786d502e2192400d86d900ca19dc03c8066803b05b40b8801d0c91019e0b8816d0c920cac0e9821f072210c4216809b0a7a122c6cf80f4805305c40b68061023e00d4080864900361b6419581d307ea019433b821f0722146c0b084210a6a007403d809a803705c40b68061023e00d4080864907ea019433b821f0722146c213816b02c20a3405980670d7201a421085e90a6a154431980290d7a073400d86d108b601f4249825709aa135c29f805f04d6144423f86c2805302cc0b68677043e0e4414c8293053a1174249859b0d8e07ec057809501e9006e0b8816d0c9210c421a81cd00aa027400d8029058e1b3a03ec0b302da117c22d825709ee124a034c061023e00d4080816d02e219240328677043e146c0b58325063e1b44369845f0d7a01f40e6805f04da025c0344067823e018408080b302e205b432483f500ca19dc10f83910a36109c0b58161051a0264192831f0da21b4c22d84930192135426b8066819304040b681710c92058433b83f50166026419286d108b6124c22f8257004e073c03484f7028a18bc24580f2816705b41e983d10926116c3684099804e073c03d84210a6a026a034c17102da19240b08419064a1b4422f845b04ae124c299863509ed00d6032811f00c219dc10f8391086205c40b5816d085a194c35183d500fe1bf4013809900d20c9419587130e36117c1ec825500a200d42a18d9f0e2d02660b5807f0dfa05c4329806500c2047c213828d01320c9419586910e261c6c288845b09d9026633b816b02e2194c01381cf02da1a8c1ea821f0722146c0b0868f0c1a10841f88715013201f438d4099887a153a034c11f00c205ac0b6805f012e0fcc35183d500ca19dc1c8851b02c20a4c21685e90c6603740348492812f0a4c21684d509fa19e204ac01b033501fe14c829d032501f621a829d08fa125a032c11f00c20194081816b020204c438e406580c2047c218829909a605ac0b68693020a1ac2030c11f02e205b403286d70c9e01840e681d30d7e11641c5407b8286052c6f580f280ef0e4410f853a80c305b40b880650c9e05ac356807900ee0a4c216806109aa13f2030c16d00ca05bc33a81710c9e0074218829900f602640b6817100ca193c04a816b0d5a05bc33a8299051a018407082110d9901ee0b6817100ca193c04a809b0a7218dc09f86d702d61ab4131816f0cea047c254807b0662018407080e3028e1b343778505097a017a03dc07702da019436b816b0d5a098c0b0807b00fa0a1c12584630d7d01f60b680650dae047c28e8455071501ee0b7816d00ca19d410b86cd097201fa03bc09502da019436b811f02d61ab413181710c9e01dc208809700f6017c03e80c9013614e40598637023103260b7816d0cea05c400e864e816705b403286d70582093c28c816b0d5a098c0b7867508620a640b0813f050e087c04cc4d1066101f603d84eb02d605b408f8077012e0194356814311b901ee0b6816b00ca1ab40b8864f00fa1ba404c807b0dba1b1204cc06502da01f437482c100ee05ac20886d7049e146404a86ad04c605bc33a81710c9e058430d86cd09720cc410f855b050e14c42b2809b02aa00a407186e3055e1bba03ec16d00ca0b0403b83d70dda05ac08f83db0856104436b824f0a320254356826302de19d40b8864f02c201f430d86cd09720cc410f855b0a6216d404d80990052013c371854905920c1204bc2c102da019436b811f047e13cc4a3407782da019436b82c1049e)) (q (ReplayFast.packedGroup 6 0x8c6226814081eb2c541ac8b1a817f0bbc07a409b813602fa115c4c9033d08a616282b484470de41cc834a844308e46bb4211847207820f6cacd08a62b220edc48508aa139a071c7a30e12038c34141d3898a088c25f40d582de05b406a4137826e2a940f38b1a805305dc01481371635073e0bb81c784a615b20a5c87b008e037459c844d160904ee0e78ab6826f07a40f78a9a823f2c4c2298afe820b173c080cd791aae167c0bb82ab0882129207fc3a70472365206dcac515b20e9c2298d92803b007408280ff023e04040a2813701b6074c59784531611036e09b8361038e0d442f98d7d0b7e35a40f6837d06f2052c00680a9069a036c1cf813b03f2004c00c89a5156e0b0c294414b80322a4a09bc361038e0d4457b8af1152e112c00680a912620d3406d837d06f20e7c09d8aaf03f200446ae89a905f604ce16182b28203047c07f8ad715ca2b9c56f810108960dd46be847315c60dfc57486391559047e07f83510266047c59d8b310136112c6be84390492174c2e18ad3074e180208fc359026e2bca08ccae706b22b8207fc11f01fe076c10881190132052a08cc22102322a92110c35106c22a8c6be8d6908e607b41ba837f154e2a4c10584b501322aa2108c0470f79052e0a5844d08922c3a08ccb1b157e079c08c41ed92620d2c0cb81311535076e0ed80fe827f04cc2268b0506b22c2a099cb4306b22ce207fc04715f20d641b080ff15e5047e0238ae706b20d8457087bd1529041608f810502aa07b4099813f03a7112c097413f83da047c0828155026604fc08f810502aa07b409981410ae2074c0c4817703d2059a0e9c11f020a05540f6816102672be4578844b087216c4099837f15f6074c55741ed803a075610b8af6820b047c00e804703aa04140f6844d08920bd412e8b0e83db011c17a825d02972d142288b08820b011c21c87a90b620b8415584cb05b60ae41d783b9060e04144428210820b0884023814b0f520b8416d830709960ee41d7825d03da05042b885f31a9208ac1148189026a044c1bc8341020a07e2114cacf04522c1a115c88b03f20de409a414b808e22040a54229847e34fa110c04710d203dc0a5421183f20de415a41d5808e047c00e886503e2052e21c85b1055a0b8426582db075e0ee418381f906f204ca08fc01d03aa08440a6814b16722cec595844b028215c408f414b8032085c0a5844b156d086e0ca82b4842f006455e4211803a084455c8abd01f6113455842138ade05da108c01d003207520f8cae5089a2b620eacaf715e60754578844b02950756579804701ee025a0e6c3e107d20b7207bcaf7089a2baa00ec0b303aa007409f81550166075407b81cd003a076c1a883610032065c1a58abb099207c20edc13f026f0d64070401d838e0d4457c835906c22bcc54b800d015224c406d834d06fa0de409b813b03f20f3418482f7092a1224242827709ca007423441d582aa03dc0e681d5027e03dc0aa80b3039a075400c8ab7039e076a0f8c379099e2acc109820703d21e720edcd7d0b462aec30881e9156507565578af915ea1324576821303d208243ce879b0736133a0e9cd7d1ad2189457641cf88a62ac20e6cafb00322b020e4c48f08d1071e1a8888506c204120e1c30f056d07060f48736832f02a4549414b887205262d881950265051e28f82de82530efc12e81db05bd03de0598155028e03dc0a4814b038206240cb813f06a20d840948453028217c42b885a102ee127422382b9054a181415841c186a22cdc5a0837f06c224c4550414b86a22be41b0814a81ef051c07b812f032e04d42278453161e36cc1f18223073a0ad20d9c3e103f106c62d98132832f0dfc07040f7828e2bc457c8af306fe04cc2d685b30b7e165c5758453056e0bec169839f069e2bb405580f71ae5051e0a38197025e06c40b08189056a0ae41558d570b5617bc2d0844f08a6111c58784c707c506c61ba860f08a6066600c8ab0832f2bc45758453032a04cc2d785d3067a0e9415a8afd1b660f8c1ce8222832b0dd4307416780322aca0b0c019157505766bc858d1ae504d609a843882532c140948a9882ab2b5c0a6c0191559052e5798129152d05261a88b3116560d841bf89311539051e1ac814595f204fe00c8abe826b16c4099c763055504c60f482ce825f006455b412d86e210a41b7412986fe24c208fcb371b122c5208cc2050f11045e1d2844f1b2504160b7816d01b22172081c37503fa131c261410186a20d844988a9481ff1ef454b40fb808e025a07bc239158d03d617981f881e30f2c00d40ef847a0ea46ca40e180322ae206ec30f01930acc15b82db08020b7a05fca9f06c22cea059c30f0f09027616d82df05c20e7c6ce409b86b20d6c5524099877e1c1204bcd930f52024e1cf8092812b0c3c32e409385c20b7203ec449022d01de0b3807680f700241b14069832e0a5c0ca406784e6192a032c04b03e1018613c840e80bf0afc1554035845203da014c17703d2079c552401d83aa070200dc42702d605b4146811f00c2006c08181050052017c01a801d082210541f886a900ca1acc12784f70c62181c36d816d02e205ac323846b08fa1c2c357406582d605b408f8061003604140818035003a0e8c20a841100ca05bc335821f02e2191c28d816108c21a9c23183d900e2015417485cb108e) (q (ReplayFast.packedGroup 6 0x2760538655070e004400a85970a8e197401481f305c20b9404e80a701fa000c0028893050a2a544dd8a3d0746027c185831516e201b4114813903f107ce32a83870b2e173407581df03d62d9a0edc1370baa17746ae41498896086a0a3c38106260ada09bc44b087104c61e282dc81eb14240ed84e706260c2427d81f8805300540148367002a00a409b81470cba0e1c18b85710b2e0a040a4813119d603d468b413183d235cc0988179020232540d085ee829334540988cc2828f0d641404137866e2c4c1308b31070e165c0988af081eb11340a4832c805300a41eb801915ad02760f5809b817603940ef402987ae026c04e836f061e165407a8029015e029c09b8147026235cc11c8aea828f2bfc1968b18826f0bcc1968ac880530f5c1b7809d061e03d4309856f066e001419881f7026e00a42528147020210f42e787ab067a115c131414787ae0ce45838111003a28d207acb0b065a2d0a04dc3d7066e00141a8835906b6026c07a81f31616051c06e8239168611340e8825a81370d6c04d414787ae0e2c0a341f382de0a4c0b6829903e603621ecc01919210f5e0028390828f0014455814715490ce600288a50671026e19b800506b2026c455814687a7145418b8381020909660028921028e2bb205fc259077a0ecc05f43cf803a28c21e5c01d14510eee11d81e2854f0a9c1ba82b5056e0ae417d85c687470ddc10485d9087d0e762ea861c86c700641b1425985be096416e422986f608a21cdc01915ed0e5e00a8ad6872301940a3438b814e2b4a1c3c5d70b6600da1b8c35b007d086e1ad821b059d0dbe00285b10baa024e156809306790d9e00c8c6484370ae410d4363802a2bc21a0c01918d9073600281cd0cc90ce60a38aa0866300140e6839906d9051e0ec8311028d0ca61948b5286570d7419e4329814e2e92192cc3d0156329a18fcbf301562e9218ccbf301522d4a182cbbf01562e7a037c2e100dd0c0e0558c0085ff2f8c0548b5085ef30040548b5484eb09d45e84235846a050217acb4f014e2e82110c45304410bce55180a715a109b61368b7b01562d92177c239030614b46b942eb983a02a45af42cf86b600c2160cc1901562eb2152c1010b1909fe60680ab175109ce13f80a904e50a8e5ab80a918190a5e5ad80a717590a3e5a680a9177d0a165b680a7186d0a0e60e80ab17610a0600c8cc684ff2d2c07e80ab04e509f61ac828e814302846c0427b83d6078213cc361020109d60548b4e84e72d640538baa82b710340ad426d8152029c621426b8a1213ba133c18902d109961ac8bf883db08e40f6425786b6095a131c39f05b906460d7819084af0d645c7423783d6084211ac57103e1089e1e282de844b00545f741f183ce05da0f6c5810351072611c8474830708e40d4414b830600e209fc0e71b1901ee2fd8112807b15c40894035813e000c03d8035007904ee0f783610176028605082ac820b00140824119835a01ba082c09f1aa6022c07bc27502b50276002809c81b72ad400c8aee818b040422985ee814715bc039c5b10b86176c154405b82f215bc01fc5b10baa00de34482aa803b00740f28037046e00fc02d835106960d341bf839f02aa028c57c8af515e22bec2648aeb08a617bc3bb8d3d0b3a167c0d682e1054a1bec22184f10391016e00e8037007e079402d8073014705840c481771af217bc00c813a807f08dc02382f50f0a00fc6eb830702da21f42b980a280e707944348af915ea00fc080813f15e1016e00e8037046e0794573886515c600fc56f8223044e2b6422985ef0b3e1844574837f097e0d2c1a782b70c820f84205403f8f0a1c141d78257061a02fc1b381f6806f00740f280f7006e046412d814b031205dc2b68d791ad217bc07a81df040a04ea01bc01d01ee079406d81f1006e0114062803f03da114c5838b0516160e9c082403f8bde35e46ab81770556062415c8b370bfa2b3a01bc1e5006e098c238896f02ee15bc6bc85b10baa17bc01f82cd00e60afc02d89b080e70cf459b403f965a0afc4d7403783ca00246eb8037007e031403982cd0b1a25bc0c4817d03be2c5a062cb3116562cb40c4810108e2173c344403f83ca00fc22980730b9e0cf4582407383ca35e46ab8179055a06b41708073018a07da01fcb311656041459640379bae00240f285ef0f5235e46ab82e102f205dc15581ad03060ae4039803f056a0314112803683e32be45788af5020204fe2f7845315d5036e00e80f715ae2b8456f8013134e04fc02280da827f375c0f883a7027e2b120f8cd9308a62b620a5cb3706b22d0209fc0a703ed03de0f2804701660bd407b81190136096c09f800d0bde35e40bc8177035a098c03980c51bad03de0598705073e07940f880f7046a098c2388177057215bc6bc85d50bde0ad4382839f06ea0ce40a542638312061c4d942358e0a0e7c0238dd7046a173c2f7833d029503de57c8af501ee09220f8cae103e2364a12bc23706960de41be834d008e0ebc6eb8257017e0a4c0b682990aee07ea05fc047017e07e418382da84c32cc41ac8b2a84b72be41ac8af284b30c3405f4257844a0e5c6db4253857e094a12acddb00bd094e0c7847080d705b40b8806a84a30e4c1b94249820217ba082c105067908de05481f6846b000c02381e51af2355c0bc82ad035a0b84265825b00e5) (ReplayFast.packedGroup 6 0x545ea421f86b619720e6c017156d072e0098a0683930dd428a41b1847631320d0c2710a25065e653801716290566095813d95e600545e8412b802e038208cc0191819043e00a8ae081ff006464d40c98032337a062c23d1b0902f611e81d0815b2ecc1028c4a812b006464f4035802a2c12010cb47002a30aa00ec01d004200d41948021003a02b45f883d7012902b6010801d006a0c64132865d02722fdc18b809480c7005c5e54035804200745fa8021003a018c5f88035000a231406e8bf717f20a945ee406380420074031831f06b600d45fc81ef02020dc409b85cf0c262fdc2f0833b0c2212941d2837517f6131c1f18bfc813306ec2f540878ae2019a031c0fd015e00d4010801d000a23140568bf903ee0d840f7806317e20f5c06e8ab317ee003c4ea80c905f60c341838159039a1c3418a808100f22fec3ba865b021e021c04c8bfc80c7008400e8bf917ea018c2298bdc812b2f2c03bc0171565018e1b080c5006b00740108bb88053005c5e74021803a00d4010827300520a5c031835903d20e1c2b8817703120bd2031cbb1014e2d7a014c01d006a00845a680a7173d008601481e700c6019c2cb81e103be097c2b881f102f2072c1ad8547017602f412683710c26007404a8c21094a008428d8076812b00a40f3806300ce165c0f0857103e205e400e81891792068410d40638052079c07f8361006a007416081010b1a35cc116806304fe0254055826d17c5025601a801d005203fc1b081e7058204042c68d73045a018c13f826d1745018e00e82c1012a018c124844d0892087c5f140ff806a00741414095800a0c3c06e82df11620f044674029803a2edc04a837100520286229821a805300745db832d000a00a45de4095806a00741824063975e02ac60d4035803a0254050811903d200d41d3835900c603fc2b7859502ee077c0be8bc8806b04640508035012a007411082fe8233028404a801d02320e9c1ac80630cba04dc0958017176904ae5e083171559046601a801d051d028601a8095003a02845f480b788a61ad2050c01d05d500d604a80350472114c6b78095006a114c11c80b7014100d600e8bc9003a025408c812b006a29341b081e717ca04042c6860301fa005c009820704922ac44e98beb08960f4c5f3412b803a2fa208cc01d176d028600e8bc2812b007405081b106b204ac1eb813d0b2e065c11c8d73023202545e04119847214ac2268d3f0231065e09583d7003a2ac40afc017179104ae05081b106b200745de81e9070e07245f040a18256007415183d70142005c13a412b803a065c11c81b106c207ac0f085950b1a15142d880230b3e360405d80bd05560ab4252812b071e0c840af41b1803a304c1eb81b0832f00740cb8be906c207ac5db825902022f9212cc01d03d602bc07e858d03c208b411e80ad043f00145f683bf04ba118427641b1957e005c5eb4197803a2f820afc21f01e60ba42d4854c827b001409dc5d70b66024a08cc52b035606f456b4105847235ac0a0817f02bd03b600b8aac8143065c55c406786b60e1a014c8b301ba2f0200ec019005202a400e8b67003200746308019005202ac00e8c2f003200a4054801d01420d840f581f704c2019a050c019003a31b2014c0190051019e0f080ab0b2a165c2a281b101760d0c06f80e50e1a019c3cd4029803a00a4633403583de0d84050401d8032005419880a9064a03f400e81190006001412c833903de0d8400880a1079e299c4f8809f01da0b8409e806d084610a41f383ed020a00d4157834680df06b403740a185ca0282076c36103de000c09d896f01da052a19cc331015200745ba4259802a007412c8ca486630064014801d194d0c9600c8029003a0c92152c44d049109b6229824986c203160f78248803b006406281190052005413680a9054a08e46b985950b1a151400e83d7044207a45bc827919850a96054801503d22bac5b983d706c2325464c81010b1a189404d8c9f0a8a0dfc09b81db056d09b664b8af307ae088466040c5803204640f48029002a0a94055826d18762b1c1b083d7188a031462042a5823200540f4802904da2bcc64b836107ae33040628ccc803b07a454b83611b0200740f483cb146a0d84152809a8617112c0a0425b86c22e3208cc019195a006418580a904b600545c08af903ce0f5c6638011193a27f411c845303c216542c680731af20b841728179023229ca18ac37f045214841a3430b803200a466842f3862a0c2c0fc428587020c5415b427d80e610e212dc01904b5098e1e2870484b7312401480ab19a1052600a8ac6813b0054579402984b60d640a48015005200646308ad7013a19746178317027231aa12dc1490681076e57583171935052612d8359002a00a400c814904fa175413181db026e2bb465583170cb9098e65481e901fe32620a4c25b06b20054014826303b630f4576865d014e0c5c5ba81491955076e1ac81e9020216342e781da84c7096c1ac8ca9188a07a40538387050a2df212dc01500520bcc131801915f2096c32e8139062e337212dc02905e6098c1d380fd002a0cdc12d8cad0272337428a8c9d06ea1d5c19f8d8d0ba2039c2ff4139874e04e2179c01906b632b41c381e7050b151c2cb809a84c7006434c426198c208e462f41f387ca0f220edc33b01d6077a09cc44b03b5))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec482406b82e205b433080530da9009e01388d680770024035806c804f023c41e802701b2069c021803a81b30a64149800d03f5023e06c88cb07ea217c01381e5117e22cc229817102d606bc0bc856f0ad6170c6a481a900f208b40db801b029e023a06cc3f500ca217a027c16b02da01340da811c804f009c01dc3f510bd009e1478431086a10b4013804f0076223c1b980d90162019417c40b182da05bc3d386e501621a5206cc28f004e00ec4478431085a0dcc1e0816d00a60f1c364403b919210c40b8816b02da10b40b780d906d602a406a800101160bec01d82e500ca232a01dc2ad0b5a16fc032803b11961334469428f919205b40b7835106c20a3a013c83d0522223c45981ef00ca009a035c46500d5009e148888f086210b41b988c906c20f04021817102da05bc343801f034e01c400482e11166206c013896e87d704440d78288878f07ac46243c182e205b40b7865b0c9a02c432242c784720692148c43102da10b40b780d9001a0dac05480d4848707a40e741c787d6071c00888b6838f004c1f5406d82e205b4004806c83730c0422585b8836b0f041e2805e805724dc1cf817102d605b4149828d008a046c01581a7048a255400683c51136007c4a9835b00e2114c1708d5a834f05c40b6806b08ca01b20cdc1af1acd052e149828d077e006c121814b0055064e024802a82970a4c146804d048503c60f381c680bf030c0b5816d05260a3402f8245009a046a061c42701e101e622981a680bf109c149842d051a09141e3801a807705c40b58317011500ae0b5816d05260a340558425095d007e149829d036a1194015801e80731134310402b82e205b400285ba803f0fcc232829d052606d40278431053205c40b68435085a05bc269803900da0024006819b058e0dcc0fd801f007624344c1882d114a07bc1b0868700560a4201dc299052607ec0b6816f057e207c4188819081207bc3d68441052100e614e829307e606d40d6829902e205ac0b6828d02de000402183fd0072251c437803b01ae225c0fd8078807725040b8816f06a20fdc0a5856f007616c402f8822807306b414e8293036a0fcc000804307fa05b40b7803910fa25d422980c301ae0fdc2b58d49037224aa061c98308620a640b8816b052610b41b981fb114a01e60f783610e1a01e432d4039853a0a4c0da83f30002010c1fe8431053205c40b6843502de030c1a880d70802102c16381930071102e14c829303f610c42698171053a05bc01d819b0812003c418440986c220640c782bf0e9212743a94401910a0d8442e40c3835a0a7414981b507e6000402183fd02e205bc0a5803b07ea205c0c782bf0185052e2188171086a05bc15c82c70296030a1fec865002a22ca1f9c465053a0a4c0da83f300860ff443a43f7886210b40bc83f706e50ff600a88c887e705c40b6806d001200341fe43cd884e10b41e683f287fb227c413890b08620a640b68293085a0a740b7896b06e607ec0cd896503de063c14843fb8022209203fc16f00fe00e21fac01707e90fde0f280d487eb005445b43f380360a4c146824487e320d400888dc87d7208400c881a87270e4c1f581f887d3011402383cc875b158c2d283ac87cf22f400c891a842b08e410a818287cb0f9465a8cbb06ba2dda1f2c3e50df22dea1f2c36106b633420adc08902b602321cbc3130a150dee0c6817685a30b94168436795d60c3600a8bc8860708f465042dd880607e212dc35904b50b5618881f2810b0fec0424281809a0b72136c303174d033628c80cc80bb114402e422788a20b52098c04d026107ce0268226829300640a441db813e010c28a83170116354c20480f682730e5c09c413f8a12051c27781f309d104e6140813f047204e400c8c9f193209b464e4139827e08e411e822d0032328400a891d15d60a1409c8c9b03b6145428482b30b060dec27784e9066a0f940fc428186ce006464a830d050104fe1d3813f0216154c2c885d103c603ac2db413f81d204fa1cbc39100320e5c1c88019002a2bac57c830d86b208e418640d38472034a1f1c0111401040e1ac81e9094a0cec08181de87bf0c44159439180960e421eec44d0e69024e1ac809287a7362c25943059ad20c1210dc44f04350f3e1d385d70b8a1802160c2c117ce11245f643cb802626aa1e4c453089e2fb21dac44f02810e8e11c844d0cd10e3e22584531a0505d60ba8da70e710e2e229844b17cd0e06227821c86e3113c35a436f889a04121a3c01515f909c62248270868704e45ea42b1858a0ac21a0c44d0ce10bd62cb82f484c309842248a0e8673113c2298ca086630814033c1e703be165c033432988a2113469b4325864633e42278d06864711442298d2e8287050c085431f835e05a42bd8182863334042248cfc862b00444fe430d9ae6165c1c3430583c6039c08542f586b20e1a16ec307061a07e417883b505b90b9e2e18322806f0d6401b421d874a0b9c10e42eb88ea019a16ccda3157d091e0078a0081e30a342168293048e03c2160c44d08a2309a157c23b17910a962268453182100d601a8be2815b082405641c7838e07c2151c43305b10a5e18882b6851f03644474283802a2bea13fc01517ad09ce00c8be084e335f423984b484db0d641d14265802200544d4426197ce00445054259801e2742126caf70493) (ReplayFast.packedGroup 6 0x29c60381ab052604b40fb81e9022e00f4089807b0e96302c6048571073e01a4185822900da3012182c01d174d0be613d81a705ee062435a81a7074e0074229828d19ea01ee03d832a85ef069c00e82f70d6a114c63a42f7803a069c61980a705260b7417b820517750bde646842f0bee112c1ba85151915069e1eb801d034d07460e88bfe85e700645ff428d803a0a341eb81a7834e2ffa146c28d003a0bcc05b8bde85e70a3400c86b5003a114c649428d852602a400e828d05ed0bbe05380a918ad036e00e80da844b089458842dd803a0a74651406f8eee01bc09242d3803a0a7600c8bee8533081c0c48242852700745bb801d00322d52148c015164d09161028244851f0054577428d803232d2144c1af03ee1d9a140c017164109ee00e8c03003232da13bc015164109765f7827b05ed096e1d78052836707a40d9410d821a341a0d9c18f02ed02b605681b282a70c040a94257889e137201cc2310a5600e2122c209197907ee00a8bca83f31014203848c83eb06bc39841e5840e08245ea41c78586014a0daca5b040a2a1a0d9cba1040e2eca0d6cc4b00322eca0d0c4070341056e0c58a19031227ca07bc00b1b91027e0258056806f16c42ea80368087010c04f815a811b022c07b808c835706ac5af8c0706b630720d5c1ab16b20d8460041ab86ba0d645aa418b93d232240c58c62835307a424f41a7803232ca0c9c0191569035e00989ec81ab035c06a8d04807b07bc3088189007a18520b8c04b00c9045608a861082df08f41d582d30b821554182408f889e023a06ec31301b9054e225815308961302063c04b018d05b6001816b86fe0142035c04700d5053e0238064829713243c841278912049c242414386fe3052028c051069d04a61df834c824f09dc2874121861e0b5c17882ed08ae0adc1598397072a014a08ec16507aa17a208dc1bf03762c3a07cc4ff036e123207ac209040a27fa06fc205040e2d8206ec30900a5036600b8b1081af096c678835d1711035612b8cf481872e640f38d18817f114c6ba40b580322eda047c3a51ab9022619783350b05006e00d839280ff006c140407180360bca036c01b01e901ae00d80be80cb006c094405780360372017c01b005d015600d80f880a7006c0fc405180360adc20186410696088c0d94041889e0e94271403b8c4e13ba015c0090241009e00d83e106da0dfc32082dd056d007e2258608803700ac0e3842d086a006c17c8171001201fa00dc02700360a44032801b004e05c40b6816f003e01c401d884b01be0144020805300ae18fa020c17102da05bc028866d00aa18f201dc01b02e205b4038806b1095006e0138015003600ec098804100ca218a020c01b0076009c036804b0296010443d406d803600ec12e806d00ca21ea036c03b004e04e40a74041827221ca01dc041003e05c40b680710076009a020c06d05ca0102036c027003e014406f806b80da01aa028c16d02de19cc0b8816f0d020144321406d82e205ac0b6806d0d4e014432b406d82e205ac0b6805700aa191a035c17102d605b4381869d00a6194202fc1af051205a2027c2e50a8101060138019125100ee00c88448057009c00a802700320194434401b88620a640b68293085a0a741468245005601040fa8373003600ec027806b129a239c44b8947047a017a035c16d02de01b403588ff1156049c36a866f016a1b1a035c06d00d60f1c448406b82da01ac457805f824e0d8436a404f82da25ac49d88ef113e07ac03681270d8d00ee00d83cd005601941e68293004e0a34122817102da06d40238071007606b400883f11046207411d80d8803710c4216804106e60a4c14c81f50056030c02f828d048a006c213816b02da046c027819307d207ec41c8853109621641f98846808300ac061805f05260a34122801b084e05ac0b6842d0082046c027819300020fa406a81e503f6213441b8859108e113c11d81e10b2235246d48844808300ac149828d048a0f3406b804110a62164423883f08a208ec00d808f035606dc04485951ae62102020c17102da011c02040d781ae00aa071c1af05dd035e1e6802705260a34122811d004e01b400c88e3002a050c035c02700360e7c0b780d900d6155c084810b01be015c345406b88a210e2015c0c305260a34122802712a2257c49b845100d600ac0d383cc8057006c1cf816b02da05bc08d804f005600044a9884901ae02c617283511ab501ae4a8895901860a4c1468245003610c414c842d03ea0dcc44d8361016201ac027802b12a60b94424406b886210b41b98293053207d444d895112b20d84058893712be0a3412288eb035208fc03540c3803a0a4c14c80c3015207d4146824500360d14055802702d605bc4a8896b1276227c03681eb01c5030e149828d048a10c414c842d01860dac14780a703ea00744b5893b12e2258c44f823b06ba0f021f9c23b078f0d841e0c1eb0f410a4600a8874851f00744a841fb803e009c0fd801510dd07ee01381fb002a222a0fdc17102da08ec1fa887510f20b943b487010cbd06d60138015106d050e032888a81130e7c013817102d6155c0a1883700960222047c02700360e7c04740d9804e006c1cf80d883530f340138849008e00ec1fd41a7802a053e0328872823b0054032886e81b30174047c5810afe155c182406d8472)) (q (ReplayFast.packedGroup 6 0x26400b8160842f0e440108017042d082e1ba8351126106ce5d98bad0bce2ec2089c3b106d102b60568113187630fc06d845304d63122056c113015a310a0d8c41b0365049e0f483591b29044e09381128133062404c4127824e06c4105824f031200640c38ba4838700346a74127824e02b613680ac8173113c05c41c185ca1ea20dec2e51a7a06b63af87a880e301c415a40b983d21b02056c0ad035a02e46228c2f187e30f4624810786b207a4251803f0c2502e60838c591866062462880b918b5041e06d81bd038206240838207039e07a4105410798aa041c5d241c198ba0bd462981c118b906f66188453037902b605681ac830306740c040ad8386089c6228c4318922e8461e80ad0c4a163c30b843f02cb0dd40b242278386082c113820703d2073c0c4824f80322eb2113c0191749084e00c8ba2841700645d841c3836230ba0dec26b187106c600c8b9e830f0d640f4803f0425041e1bb820b020d04ce137857d0e7503760c3823480e301c415940db81b63102029c05301ba04ca0d0c1bd1b41062e63781e7170501c61bc807082b7005c626412780322eaa06dc0191751029611c81b0813f027c0df81bd1929027e57881bb1605023627681a109cd022604680a50ee60a2c3a040578312036a010c05702b60084093809f01120054564813915fd02261878089024e056c0e182b305720dd40108ba317da0ea40608be882b700845ef809f04f502ce0c5815a804302cc010418b8316093c0c78cb68043049c044830f013e008411382df009a070c1ba8293052a0a1c1464295802a2ca2149cc0b050e2e9a113c39f0042049c044830f013e015c0e18375044e0a365d380151595089e1138b290293005460540218042015e02680568043008404f828d02922aaa146c015002e2e82143c3a9044d07e600b8bda8043049c044830f013e07e416b839f0566070c15c837501820084113c451047e075c18d85d109fe352424681b7044d07e6178830f03f20acc1ca81c283f30b840938089061e027c15981c305720ccc02981f9036e0aa42d68d49044e0a1c00a813916390a1e1138bc714ba06bc1638bfc850b04842f84159967a005c6694127824e027c0ac427f86fa0de413f425b8772096a093c089061e0acc0e1839506fe0df413f82d7075e049c029427f85e20bb40294127866a049a090c6170b42177a044c30f0566070c1ca8121077e0ef41d9808900a509ee00a8b00811302241c1425f8396325a127c1870315090665a8017163d07f60098a10836b31fc61a8c8f02722ef2073c0e7149e0064533416988a2179a0b2c03d00a1041e2f1839d087d039e0738a6900322942073c0e714e6006452c4103801637ba073c27b02ca07a40738189020618642c7858d0c2e040413c835106b228fc536893104da0dd421f8a748207059413d80e7031207a4081810104f20d441ac8a3f050a24c4536410382ca09ec07381890b1a173c083820914ea09b453680370c26040a083c16504f6039c0c48a4a81cf09ec0f48165007a073c0bb856f0ada35e42b885570b6235a42d18d7304be07f415e82bb050e0d440b482ad0c221294253827f049e0a5426d83db09ee18a431886330c6e16642d482e908a60c2c16582cd0482140c08385e901ce06d402840e781d6039c1ff428784f607a40e7803d050e0cdc142834a850f059413d81fd057207a40e7827f06b20a1415a427f82ca09ec0fe82bb03d2073c0bb856d1ad235cc12f822d0b4615bc2ea85b10ae20ab430884a5094e093c14a84db07b613dc31486310b3216a417482c908a60c2c1668241067a03f45478a91027e2a320fec1e902ee15bc2d885690b42073c238826f06a207f401e8285069629b41038447098e09fa142c285040a0824536837f14e90a1652a81b59496081c1bf81b484ff00f4261834b151d09ee3158a6084db00f40b5426b806e10e20b2ca6f0032295a083c16302ca041a0b4c5190a361282043c08703e1028e22982e5014605a2004c0090f750246024809082bb05740d94265899212c212ecc5f04b3004c4f34245802e32c2031c01500c5090e0e68ca4846707ec576422f95da003c4f84215842a00641324215842a2abc00989a4842b005c00a825883ff00545e941cd803207320efc27f15f1069e00c8c0e831b329c00c8bf2823b059c57640f181c22bca072c4c906ee08241e9862481b7081c07840b9840e090a04dc45108a6348a03dc3b700d901be0098a1c807b00f406d8017007a036c00e8750807b01bc01e801d18c501be16e803d003a324c10a803d034e00742298927124a097461f80a7179a0a4c13d81e7002227cc6ba81e103be08b41178233047607fc1228cbf045209ac65c813707ba01ec2a282e714d2063404d80e5074201bc143835501720bf408e426b850a17e4044826b076e014a12ec1a708a608541468239079e079c23a4215807a007465a80a90526079c05581a704ba114c01e801d187e2f3411c8215002207840d789f30b2e29a40ed82311971097601e801d192500f601e801d035700645ef403d84f609740c4803d034e007422982d30356349c0a080a90ae207c4149425d803200745dd41ab8282165c00e81ab040a10bc6b5829304720bba0d5c26d04720972089c019174d01ee0538293046a0b7201ec2f7066e069c00e82f904f6062400c8bef060a) (q (ReplayFast.packedGroup 6 0x2d9c0f48b80810308ec3ae4005807a001203bc08100ee007c0b1814c8333114c2278cf68327113c684415388a6112c2278d0a8173114c2278c7a80ef09b4040815300ee054c040816315822afc55680b91585058e00b808082a70064040411585ca09f2080c1e902290206136808115de1d44040c08115da2b5c57a8afb15f22abc0f482090c4a163c2c6861702de040421f820b152d020606f823303fe02040a984530619054e26a815306ea00545ec88b511722f5c26481e91aee04542f3814103521ddc125835f0402080c2b884f706f61d82002c113000a0c720a9c337002a014413a8bd917ae079c1b081148103054c0408aed15fa05ac557837f059202ac15b80ad05f6058a040c0df02a607ec1bf82c902d602ac15b80ad05f600545ed80811791054e0a98bb517962f6c2278d7d1ad20abc6b98bd682a70d1c14183b50466165c104801507762baa002c00502a505be0f7827882c7113c0b740cf82c6033a013c2090f12079c0088b85004e28020a1c38d17b104ae1478bcc81c3091c57e408184720eac1c4829b0b8215546b4810b1ae6020457c40df802a2ed206acadb002a2ee2061c019177902be00f8526814f007c0b840598026011600c89ce804f02a418e401f8032007c0138be4803f003401381a7004e007c02280af00b2012405380130032066407b89dc80b3009c02c800d015a088400c8c20815f009c02c801905322d6a013c027015e030a013c0d5015e009c01e801900b20114006818916ae070c0b58a53182a06bc13380e10ada12640d18d691afd035600f8019001a3034057c0d5015e009c01e801903120164022801302d6037c0898beb040e073c0f489e102a62f7c0ba838b0379037e0c480df039e07a45af40d5815e009c01e801903120164022800d08a6004c06a816b025503560c480d48257278c5b08d5101ee296c18f80ac81ab36142f881410aea09bc0ce8738815f009c01e80190312016400f8045001a2d6400989db03860c7452a804917c602b4229831e804f006401380af0187003413940af80b206240f8856d1ad2015c0f3801f001a30340a187550185009e02c8057015e00f400c80d50256004c5f5802713a504ae14c805881ab016400c801f05322f8a061c2110159016600c803d038a01145fa818917de2f7405182c4803f00f40958045003e0164061818901aa064c2298019002608d45288d510386270a0c9c0d5003e29ec0228d51049d035602c801f0256011406a8453052a006410b801303d229646a881c31391035600c80c30312007c0958045010e29340e1801304fd030e00c812b00b2011400f828108a6085c52b8d510386004c4e340598032007c0068193008a003415e401f8032016409580c300f2007c12780790312004c0c38a0c803f016403c8bdf008a01640618189066e0b9400f85f90a2a0c5c15c82a90b561684222848f072e160c39e401f80b201e45f382e5066e0114006844b003e1ea40568049063a0352061c07917c9016600c800d03260a4c095800d17c206bc133856f0ad615b429b8d491ad201640d2823917fe011400680ad009204ac26a831d01860d6c46681b8834b078c0bf81a48187135406181be852700340d3412b803204aa145c453093104ae0958bdf008a00345ff801313ae3544149412b82560114006835b17ba2fc414582c5949e004c6a889d48517114c17281af05150af66a88a52850329fc6a88013141104ae09581c5008a0a045ef804503860a4e03c8a5085032e245cb84530312004c24c8281138504ae0e28045025601145ee81c317ea06240518a4e82572e4c5c3818901460a4c09542bb8312126213fc27f137d07160068bf0837f2e545cc88a3114207140f481bf02f10ad600989be8533079c14ac45302ed0a4e6a88a42851b354453c428b855a09bc2d942879aa229f2140cd51148909fe6a88a4084f70064600426f8ae214ac27a417d8a2a050c60640c3838a00fc1c385950a8e030c0c3817d0c31088e0e1899e82f700645ab417593a63544526412f80322fc2095c0131381011601e804481c306240ba4045844e003409580ad01c2005c097845302f601140098217090e375c4d14177828205dc3c4421783ce08d40be878882f700645158079835e114c0a084990a5605ec03c41778ae205f40bb41bf8ade06e62d885d5055a0aac19d833d07de0f441c283210759066618e8a20825700f400b812b02d600645598abb15820a6455f4193802627620a9c22302a5009e390837f0452009c1a5415380a20df40294151874e06e40df8301089616f42e1815302a211b2095c12b002e085c0c983a70332114c00c82d8849f004c5014217801a07320e2c35b06b22e62061cb99018636020b8c0191771059e1df80c681db029c18e40e1802e059a04cc017079501561628054801b0e44006801901d901ae00b8a30801b0e4410b8099004203840e2817100d2003400b80131359003601080170d36011c00b801d00d606ec0098007073226cc006818913460d6c39f41718012007400b81928133085c1c8802101c2005c04c81710501026604c80370ade0cb459f8267146d02665a18a3901322d0210bc391044d05c651980991645058600687ba813306bc2268098829f09fc29140e1842e053c00b839101c1053e01e8171029e0584113c0170331058622680e7035e) (ReplayFast.packedGroup 6 0xdd401082070062303c00d8c168063114c10380010a2a0dd42fc85e5057210dc3c48c0b185612740184043800214541ba8021062e0cdc021817d185a2ecc229823d0756086407c83648087081c0218437182d010e229804280770064002c003005e0004013851506ea17e415c8021062e0014038803b19c6339c11d8451023a02ac07b802b170629d41f58c6e8077082403284530bca10dc66d84c919c90016001802f0002009c28a83750bf20ae418b807100020144052802104121d1405f8064800700bc00080270bf20ae401d8005009237243bf808d06a208b400c80030062361460440058076000428a83750032000c6be80431ad22ecc614823700262d8400289e28007114c0014043840e361411c81b28077000428a83750bf20ae4010831700e2010c0248dc90efe02341a8822d00ee338c01d85b30b2e35cc63740778e8a16542d882ab196632ec65b8453045501c60108bd917a62f3c5eb84530509010e000804300a3338c66c8c6f004233242298c4b0472038c0ae8a7503b627fa021c0210a2a0dd42fc82b9062e08240288c4519ae330c22980d3036e12340088c690a1a27e4071804301cd0146104802100a2114c66380db024208e42c7874480a335ac2f38239189100be00080270a2a0dd4010802f00a201c45f08be917d62f941e482070bcd01c60138021000214541ba802f0032014202bc19319f5014664a8c9d1792326464f8339045500be000851506ea17e415c8317007a014400c8bdf17d22fac5f280130242274c2d5802e80a332745e48c99193e0484104858f0c32317a027c01f0169009e013804f17ee2f2c5ee80510156004c4ea802b149e07d45dc405197ee2e943ae823f17fa007c5dc404f804e1d6c00c8027192232bc6518ca9089a32b426485ef009e32c4280807d01d60992027c5f30b7e013c5ba816f18c1013e0aa8ca5000202a40e18a6705ca06b402740278002009c0288be717aa309460f80710026277c07b8b5d00ae2f02038c207175e10dc11c8c271b0a05541524051804e0004028807117b22fac6048c23089a30a42f7801313c603dc5b0816f178901c600080511b92009c044807703761134103804900261d7410c822d011a01c407b89e4811b02ac3aa83c30efe048c06883ed04a101de103800117be2f945f4801313a601dc07b808d085e2d42044c0510156009c5e48bcd17a611345eb84c901122f6c11d814300fa0e7c1ba834906a204d2044c77f06a204045da4051804e01445d98bd906de2faa028c051040e0224226834102ca06ca044c051040e2e8c5ef8be517d2004c03b8089023501de000833702aa2f8422581370bce10bc2e1837505fe0d3c0ba839f05a101465d08bc9047211345eb8d771769009e01380ff00a203240f2801919ba3354264843719c21d540aa8375198a114c0cf40518192037c07f81e50032311c662823908a635aa013c05100ee00640138001065a16c4094803b997a02ac3bf815506a2332408e82ad00560b9453a4027804e1d541e18375089a00ea03bc07701290236062800080a302c40288019011a11346718ce7189608f46bb8c6e80a3006405e844d19c6312c11c82311ad600442cb80f5046e2e0c054811300a102f60aa844d0cce02b2058c0b100ee327c6278d0d089202f203bc0b10412006403b408980020c4402582db018e1e1417683b904b602241bc82b080ef01dc65040b1812a00640aa8c9d1932324c0588c9482ab059c00040b184120004225842f04562dcc1ba80a903860d3c4988a65073e02c2094cce7047608c421b85970022078407a80f70315009e00c8001009208242268437004e31c2046c01904120e8c0468c4d0b2e0eea08ec01113fd0316062831108ed00ee10486691afa08b4239803a80e330ac2178b6280a301441be83790002071c038411b818a2f845ee8beb17da08f428083ab06c9037e1c88000818b11ac2258062805f0ae416182ab06a200ba046c231187501de2248c99193e1ec464e4065992a10dc6654063811a0c642268d32805300545e7401b82d2304a000c0010036008403b8af100ee00840e6401b8002005403b80210051000e010819c8003000408e8017002a2f2c000c00100062af400180010735000e00b82490003018c0aa80630036031406f8aaf02da2b04103811b000600040328ac281bf01dc55b40c580320314031801b02da2bec10480df023709c41ba800300a1037e001800100ca2bf2062c063003605b403b8b330412068c5788b350892004c3c489af03ce002c54e4063802e006c00a8063018a027c5e440c5800600040328bda813f11240d24063802a04a200dc01b023a018c00dc01b0103055400b80de8037006c0ea80170491006e01e801a80bb0064605401b813e006c0ad811b08921ee43dd816b00ba020456480c5161901765758ac7145a06bc118852b00b9046e57e87b902d62c3c08d8ad51692113430f415b82b6112400a815f034b08ec107415b813e006c3dc81a7034a056a0d3c0171941069611c81a0829f079c5bc412980ee2f3a04fc0770486006c03b8129156e01dc0a7808d00ee005c6628c95013e0a7a0a7c017199504a603b8362811b114418c401b807a06941df81290a461c841be808d0036053c18382d6834b01dc0d180150339068e578801f15bd06765de801f179d058e0f58c6c829b)))) (q (q (ReplayFast.packedGroup 6 0x7c03982571a3d0126229802b14c6007c54483a5002e10e451885d500921784020c31d148500ee6888c7d05762a0a017c00500360054056802f00520a74172825718e6007c676402f805629e2014c0011a1e00ac0008c81003e347422781151509006e0028029000a005400d8ca3187a00ac01a8a6680530074651401b99220016003801b0186001200dc007002a036c0028029005e006c01d8041047605ec0f382ea8083007c5cd8331182d00ee0058def003e005c0468b34805f00046908c8f003a007c0158d2f06462a2c11d805f031234b2014c0050052001c0614029800e005406d80050076006c014802f040a2f82017c067171500a60058def005d006e00382f3000b010400d8015000e036c6598c65003a00ac53581af00522de4002835b00b500a60058def005101060038c948037001c0008cc0800f015c020801b000e0174029807905ca006412b8bc680a7017400a8007003601040298453002e02b43158217011a291c0818a3a80bb0054003801b0082014c01a801f0c55014e00e805280af010400d801d000e015c02e803500d901ce0c480a280db00040468a9080af0054029c02b01590106036801b00a60104003807700ae02e4227801d005606240438b9101da005c0394077803a00ac21c85c3002e01cc0768077042e0d6c08b8c7a80ef2e4452083a505a101ce0248b0f005a28ba036c00100360074029802b008229f4192811480bb00040574053802a084c0034041809e001a00dc007003601042298083043a017200dc01b000d01060d58006806b0b942298439024a16c417d8d910a5d00ce0d78038805b113c1d282e51ac217b40204007802a001c016803d00663544056810300da014c01a406d807a35440738c63197607a464984530e6900ce056812b0066014e22584530452326c0a3805300f60ce2019c03d0056039c17282a706b2077a016c007005a114c0198c92806b039c17282a706b20d6c5c0403398be114c64f8c99020e3272016c007002a02b401e802b01ce045465e8cbb18c632dc0728bcc800f00f400a8001000e00cc0168d51015a040c65a8a6d16f6319c17281e700e615bc0bc81af192d00ce1148001089e112c0568cd3199e01b40a383b700a500b6000813c800f00040488035002a02b401e8049000e354403b802d0066012400082b70116055c39e4077807a3544159803385f600ca01ac015015a01dc2298001006901de01e802b01120bec03b82b2811300f401580338002039c0198cb480ef0ae400084390b62039c2978cb4805f005c581402980522bc200ac02f002a0192017c08f0112005403b802f0136005407e80948137007c04d8359030e07a40c480ef1a61026e67f84511a6900be6428cef003e00ba047c08900ee005404d826b0112005403b808f0137321400f8d23047a0742044c015011201da04ac0010369023e09c8c12811332cc09c8bce80ef00540008cc10077000408c4015802a00ec044808f0d6a114c03b408f816e33a2044c0010076063203bc01d18e63244146801f05ca095c676403b80ee0e9c00a80890bf2145415c83750b6e173c6ab803b003a354435a845301820aa41728a8080771ad422981990076324a044c0770d6a114c225815318f2007c64d4083800209ea03bc0150002020c2fc82b900ee0244000801d1aa202240478c768123114c19280af192d0226000801d1aa2024400f8095011235841d58d06812b3544000808f050d0246000809114d901de6788cb500ee34a4046c21902fe10da041c015011a020a048c00118ce022464b408d800200746a8838f011a023e11c85f31a9635ac6a4817f0306319c0d78a6c811b00041438c9705ca02bc086408985ca06bc03981ec810700046928cb500ee34a411e80010eba33c203ac001192d005600a807501060dc41228b1c810700040cb4075802a01d40418089047a113c09c83a7011a023c08b82571afa0d946b5835706a60b8c2aa851707f209a4067810a811b08f422783a700f9022603a8015010604e45618083027207e2041c083047a000407883ab089e01f2041c00102b101f66be8d5d0aaa020c0854075802a022403a8371165101d635a844f0291005603e8075002a035409c86b508a62eda00ac07500fa0e9c00a822901fa00046318c7d15ba0544645813f045a14240e98375041a2eea03ac01f046601d403e801f074e005407e80010272023409f822d024e2f5a046c139003e0d0a03ac01f0255005603a807d011a1ad42298bdd002a047a046c0b702720e9c5db801f011a0d640f48bd308f62f62046c01f17ad01f6000807d177e007c5e8407d8002043c000801f013901d6112808d00fa024403a827701ca0a42048c01516490236000807681130004120407d979a007c5dd4077996a007c643407183760a82032c12f19490006136800080c327d40088bce80a3006400989e480870f8c5ed403b803e31d2018c01907922f82017c44d08a2026c013c0211a55006e00f862c800b053c6324003829a079c0b140018002009c2fc80210572000c0028bcb17e22fec5ee8bf508a62fe40a58189177100160018027000a0064000851506ea17e415c8021062e32bc6548ca508a60a14656400587b2000e013802100020c5c19b802f0006001401d8043003605f461684530476352c0db809100c2123200dc0010a2a) (q (ReplayFast.packedGroup 6 0x1d60418075192601dc01f4075847201d400a4083801a30fc47288e1006a06e41ac8014801b0b24006407f80560e9c1d28043015901be1c88040806700cc020406d85c207640204069847608fc61e4067811e013a02fc00918c100c61ad8030808b29c42438b7e8087000c00e403d807a01b201bc03d02c1009e01e831c804b00f46f8401d804a29dc65f801d18e100960138cbe803b0004669801d170a0d6c012401d996232840d78037189a007404c403780de010a012c0010049009e0008cd3007e00f40008cd306b62e140e1806d01c2009c02f4025807e334a008cbcb00122f72006c0830159001e04280348007000c00382d5003e001402280130007001c16a80050002000c6538ca3195227c404a83591959001e01382330007027400a800300de001c015801b001a27cc1ac80a0800f000c037809d01ce00541e2813107221184020808109da07a411681910135000e04e800701ce000400a83e5025a07dc001802503e604c41c8807f08ca010404082290512003c00889be804b00ac0028069012202cc3a54007813a001c0128005005600041f280a2804b000400383e502620b8403d83910255001e0378067002a00ac0038c63006e0092051c00d014327cc0488996813b121c131800500020f9400d806903ee04b4001874b007e02ca04dc00f13dd00460008c9706ba000464b803f19250036008803a801300340044099801a359a04bc00d01f5014e0068052812b003412a4093801a0c9a048c00d0381023e006826e811b00340bb408b801a0372044c00d0469021e0068d4a810b00341734083801a1ad203ec00d1b4501ee00687a880eb00346bb4073801a364a038c00d0c1d01ae0068d7c80c700342f94061801a138202dc00d1ad500565eb805b0056005418a405b8722077a02ac00d059d013e0068140808f00346ee404180c601040068047145a2bb4040804d158e2bac11c819a808f011c020c04115dd00fe01f8034806f00dc01a4041801a10e40008af3028a17542d88092806b003421c4031801a025a017c00d042d009e00f8080803b08e4181400d801a007401d8bca801b0044006401d8026003600e8027003e00340278453000a27aa013c027003a006401082c0804f009c018801c804f0004228801d004e010401a4027803a01542268451004e1144226801700420ca40178b450096008c18e807080ab0084130844d00b5007600e845300aa00144fa40558042015200ec055004201546498c950002325c03b801d14ca0b941868aeb0392173200ec9ef192600746a8836680ab01540308c9300ea326c2258c95003a01ac005807280ef0d6464e40739be20d9a035c3671936112c64a802316e5018602a844d08a633140008ccf1972007403080731aa2012c538831d16fe31ac09d857100d501ce226824c80d7044466e406186b2337202ac9ef089a27ea028c2c900b10126002825880830084002805080772f345da803b179a01045ed801d000a01b40108a4b058201245e44041803a00ec002806d14962f240108bd500022f4419680330baa0154557403b80022f444e88bd706b207a41298bd28037000400d8cc080570014030400980ee00ac03d803b003a01040048098808301ac015c07b007601cc00e802b00ee004c0258041001205844e0407780ee05c2020c041133501ee002809902e200ec039801f0026001400e8a171426086c12b89c105ca070c4cd407382e200040398d130042346c0fa8a85002e032c58a403b81b200ec0fe80798196001203bc141035e09ba02ec01900b901ce0008013002a285202ac311018e07641cf83bd00aa1b7c19f402f803a00ba038c451089a2e72037c057000901b6004800480cf0e4410a40658026283a031c0050429017e00b8013137101660028058804b0004012405d80022efa017c02f089a112467b405b88a22892024cd450091015e02680ec80a7376c292404984760c9a012c025190100d60a98062805f34ac2288cf280570d6c0ca8296805330bc09c8bb4804b006c647401585920052011c311043d001e011801b004a00a4009801d003e0b240038a27089e0e9410b84391396170c00b82d1044626da014c013040e006c03380170702007400f82c9000e27344dc81c3134201e4507402580460094164800700dd0096011801f0036004c0cc82070592001c50f8a03074a005c0388dcf135a072450d402380360b240038029004600bc0158453087216c401a8a6f09320094297403588a6063c0d8849914e500be64980b3051629a2011c0290ee2006c0158453005e10e401a81e706b6008a01acb7d03622e02017c01d00360b240e18487015a04e411c83a708a610e403e8d931aba34f46a5855710d60d5c1a98085021500ae64c8c9f031e0afc0998c9c80530b24003802913de27cc01a89968053006c1648007005202b424389ef13e602844de40298592001c05b89ee80370004015801b005e012400980288093114c1648007000227dc03c899d090e085c4e2402f8002325c00082c9000e072a00dc001003600ae63380010592001c06b4029800200a200dc2c9015a0004003825f08a6041400082c9015a001c12f801b005300445e8401b8592001c0008221144500160028065002b006c00282d3002a0014056801b005e114c014802b00760124172805304ae029c641405385ca) (ReplayFast.packedGroup 4 0x1c009800f002200140068007003e2664502802d141d004600780110036005e03585d300960c441ef82b9008e0b841518296800b001c00d800f002e00640028ab10096008c0138b50803706ac0034011844e001a006c01b000e00340178ce8801b003c00d800d000e01ac2e985e106b601ec1e88055064201c41f78385009e151c1f388c10022159c04481e70916022c0c280f30175006e00d8007002e2a6403c82b48037001c007800d006e005c00d80791561006e003801f00ca001c00983811409003e006800117c5003600c8007800e006c0068003003a0e04015804d192600c45b98057193227bc007806d00a5001e00d802100fe001c015402180de00cc01a8a67035e008401c8caa806b00f4065822e80670034019823b008500ce010800d009e14ac2cb809303c2079c02281a100dd006e000800d192e329c001801b00420074667823b013e00ca006c001001a325c6538c430472006c0108ccf034200ce04c8041035e032c536400d801a00cc6518c91187a01a41d4804f00c6026403e80730ab236ac0d7835b021203340304033801a00cc0568c3b004201a4623804f013e14ac02080930196297a019c00d047a0ea401a85570baa042c0eb80e900750036006802b00ea328c64880211956005403e8359073e025c063803314cd))) (q (ReplayFast.packedGroup 2 0x402f80048003002c6318003000200a463340038016000c01583910101000e000800b000631c46338c63074a01f400a400b80ba0204028800b07223212005c081002e0162002c00b000a317c04080250091002e007800d000a0044002800b04b900465b4835b007d003e000800518ed003663a80058036) (q (ReplayFast.packedGroup 1 0x1c0018005009e15e4004808d001605cc0c0805a801700040018007000a02340bf81dd010d0026001800100ce0012003c00300120012001c0070003) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20503 : (runProg 6 (evenMask 217) (s20503,get4 s20503 0) p20503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h75 h83 h85 h89 h99 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s20503 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5865,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1364,(R Z6817 u83 83),Z1364,Z1364⟩,⟨(R u112 Z2428 112),(R (R Z7355 u75 75) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3820⟩,⟨⟨(R u3 Z317 3),Z6154,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u32 Z1632 32),(R (R Z6979 u85 85) u122 122),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2823,(R (R Z7515 u82 82) u89 89),Z2823,Z2823⟩,Z4957⟩,⟨⟨Z622,(R Z6340 u122 122),Z622,Z622⟩,⟨Z1993,(R (R Z7108 u85 85) u98 98),Z1993,Z1993⟩,⟨Z3222,(R Z7666 u85 85),Z3222,Z3222⟩,Z5211⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6660 u116 116),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u99 Z2232 99),(R (R Z7224 u83 83) u122 122),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3524,Z5548⟩⟩,⟨⟨⟨(R u3 Z149 3),(R Z5978 u83 83),(R u3 Z149 3),(R u3 Z149 3)⟩,⟨(R u96 Z1444 96),(R Z6863 u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z7385 u75 75) u116 116) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3861⟩,⟨⟨Z403,Z6201,Z403,Z403⟩,⟨(R u96 Z1657 96),(R Z7047 u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7577 u83 83) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z5061⟩,⟨⟨Z668,(R (R Z6406 u83 83) u89 89),Z668,Z668⟩,⟨(R u48 Z2041 48),(R (R Z7131 u98 98) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7741 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5267⟩,⟨⟨Z1051,Z6730,Z1051,Z1051⟩,⟨Z2306,(R (R Z7294 u75 75) u83 83),Z2306,Z2306⟩,Z3617,Z5601⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6046 u82 82),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1490,(R Z6905 u85 85),Z1490,Z1490⟩,⟨Z2648,(R Z7415 u83 83),Z2648,Z2648⟩,Z4741⟩,⟨⟨Z488,(R (R Z6247 u75 75) u85 85),Z488,Z488⟩,⟨(R Z1843 u35 35),(R Z7066 u75 75),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7605 u83 83),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5100⟩,⟨⟨Z723,(R (R Z6470 u85 85) u116 116),Z723,Z723⟩,⟨Z2110,(R (R Z7160 u116 116) u122 122),Z2110,Z2110⟩,Z3397,Z5334⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z6753 u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2339,(R (R Z7316 u75 75) u82 82),Z2339,Z2339⟩,Z3666,Z5712⟩⟩,⟨⟨⟨Z283,(R Z6108 u75 75),Z283,Z283⟩,⟨(R u32 Z1574 32),(R (R Z6946 u82 82) u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u118 (R u114 Z2777 114) 118),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u118 (R u114 Z2777 114) 118),(R u118 (R u114 Z2777 114) 118)⟩,Z4852⟩,⟨⟨Z518,(R Z6297 u83 83),Z518,Z518⟩,⟨Z1924,(R Z7088 u82 82),Z1924,Z1924⟩,⟨(R Z3130 u57 57),(R Z7629 u83 83),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z5150⟩,⟨⟨Z777,(R Z6532 u89 89),Z777,Z777⟩,⟨Z2156,(R Z7186 u75 75),Z2156,Z2156⟩,Z3456,Z5423⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6776 u75 75) u122 122),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2375 112),(R (R Z7335 u75 75) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3758,Z5785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5872,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1376,(R (R Z6823 u85 85) u116 116),Z1376,Z1376⟩,⟨(R u112 Z2434 112),(R (R Z7360 u75 75) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3830⟩,⟨⟨(R Z347 u67 67),Z6164,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1644 96),(R Z6991 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R (R Z7525 u82 82) u98 98) u116 116),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z5001⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z6356 u82 82) u85 85),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u99 Z2009 99),(R Z7114 u85 85),(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z3248,(R (R Z7677 u85 85) u116 116),Z3248,Z3248⟩,Z5236⟩,⟨⟨Z993,(R Z6672 u116 116),Z993,Z993⟩,⟨(R u48 Z2254 48),(R (R Z7228 u85 85) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3533,Z5568⟩⟩,⟨⟨⟨Z159,(R Z5992 u98 98),Z159,Z159⟩,⟨(R u96 Z1456 96),Z6884,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2477 112),(R (R Z7395 u75 75) u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3873⟩,⟨⟨(R u65 Z441 65),Z6220,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7052,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2999,(R (R (R Z7582 u83 83) u89 89) u116 116),Z2999,Z2999⟩,Z5065⟩,⟨⟨Z677,(R Z6418 u83 83),Z677,Z677⟩,⟨(R u48 Z2048 48),(R Z7136 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3322,(R Z7753 u98 98),Z3322,Z3322⟩,Z5287⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6735 u83 83),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z2314,(R Z7299 u75 75),Z2314,Z2314⟩,Z3632,Z5624⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6058 u89 89),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1516 u85 85),(R (R Z6918 u75 75) u82 82),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u49 Z2692 49),(R (R Z7420 u83 83) u122 122),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z4757⟩,⟨⟨Z496,(R (R Z6254 u75 75) u98 98),Z496,Z496⟩,⟨Z1871,(R Z7070 u85 85),Z1871,Z1871⟩,⟨Z3054,(R Z7610 u83 83),Z3054,Z3054⟩,Z5120⟩,⟨⟨Z738,(R (R Z6484 u85 85) u122 122),Z738,Z738⟩,⟨(R Z2131 u97 97),Z7172,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3433,Z5342⟩,⟨⟨(R u32 Z1209 32),(R Z6761 u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2343,(R (R (R Z7320 u75 75) u83 83) u85 85),Z2343,Z2343⟩,Z3677,Z5733⟩⟩,⟨⟨⟨Z289,(R Z6118 u83 83),Z289,Z289⟩,⟨(R u32 Z1579 32),(R (R Z6961 u83 83) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R (R Z7495 u82 82) u83 83) u116 116),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z4903⟩,⟨⟨(R u3 Z530 3),(R Z6304 u85 85),(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R Z1948 u54 54),(R Z7093 u82 82),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R Z7633 u85 85) u89 89) u98 98),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5167⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6556 u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2169,(R (R Z7203 u82 82) u85 85),Z2169,Z2169⟩,Z3489,Z5455⟩,⟨⟨Z1316,(R (R Z6796 u82 82) u98 98),Z1316,Z1316⟩,⟨(R u112 Z2385 112),(R (R (R Z7340 u75 75) u85 85) u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3762,Z5813⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),(R Z5942 u122 122),(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R Z6829 u89 89) u98 98),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2456 48),(R Z7373 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3847⟩,⟨⟨(R Z352 u67 67),Z6174,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1648 96),Z7021,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2864 u54 54),(R (R (R Z7567 u83 83) u85 85) u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z5015⟩,⟨⟨Z651,(R Z6388 u82 82),Z651,Z651⟩,⟨(R u99 Z2016 99),(R (R Z7118 u89 89) u98 98),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z3261,(R (R (R Z7691 u89 89) u98 98) u116 116),Z3261,Z3261⟩,Z5253⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z6704 u122 122),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u48 Z2261 48),(R Z7237 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3557,Z5574⟩⟩,⟨⟨⟨Z184,(R Z6018 u122 122),Z184,Z184⟩,⟨Z1476,(R Z6890 u89 89),Z1476,Z1476⟩,⟨(R u112 Z2483 112),(R (R Z7399 u82 82) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3877⟩,⟨⟨Z471,(R Z6234 u75 75),Z471,Z471⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R Z7056 u75 75) u85 85),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7587 u83 83) u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z5070⟩,⟨⟨Z694,(R (R Z6440 u83 83) u122 122),Z694,Z694⟩,⟨(R u112 Z2065 112),(R Z7149 u122 122),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3335,(R Z7807 u116 116),Z3335,Z3335⟩,Z5304⟩,⟨⟨(R Z1119 u54 54),Z6741,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2327,(R (R Z7304 u75 75) u122 122),Z2327,Z2327⟩,Z3639,Z5652⟩⟩,⟨⟨⟨Z261,Z6088,Z261,Z261⟩,⟨(R u32 Z1531 32),(R (R Z6922 u75 75) u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u49 Z2699 49),(R (R Z7434 u89 89) u98 98),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z4769⟩,⟨⟨Z503,(R (R Z6272 u75 75) u116 116),Z503,Z503⟩,⟨(R (R Z1896 u5 5) u33 33),Z7078,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z3101 u122 122),(R (R Z7615 u83 83) u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z5139⟩,⟨⟨Z742,(R (R Z6494 u89 89) u98 98),Z742,Z742⟩,⟨Z2136,(R (R Z7176 u75 75) u85 85),Z2136,Z2136⟩,Z3439,Z5374⟩,⟨⟨(R u32 Z1219 32),(R (R Z6766 u75 75) u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2350 48),(R (R Z7325 u75 75) u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3701,Z5746⟩⟩,⟨⟨⟨Z297,(R Z6124 u85 85),Z297,Z297⟩,⟨(R u96 Z1602 96),(R Z6967 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2796,(R (R Z7500 u82 82) u83 83),Z2796,Z2796⟩,Z4911⟩,⟨⟨Z588,Z6318,Z588,Z588⟩,⟨(R u118 Z1958 118),(R Z7099 u83 83),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z3158,(R (R Z7645 u85 85) u98 98),Z3158,Z3158⟩,Z5183⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6566 u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z7213 u82 82),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3496,Z5505⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R (R Z6807 u83 83) u89 89),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2403 48),(R (R Z7345 u75 75) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3767,Z5834⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5962,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1426 32),(R (R Z6842 u98 98) u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2462 48),(R (R Z7377 u75 75) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3854⟩,⟨⟨Z377,(R Z6188 u85 85),Z377,Z377⟩,⟨(R u96 Z1653 96),(R Z7041 u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2958,(R (R (R Z7572 u83 83) u85 85) u116 116),Z2958,Z2958⟩,Z5053⟩,⟨⟨Z663,(R Z6400 u82 82),Z663,Z663⟩,⟨Z2027,(R Z7124 u89 89),Z2027,Z2027⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7709 u89 89) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5263⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z6719 u85 85),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u112 Z2279 112),(R Z7269 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3589,Z5585⟩⟩,⟨⟨⟨(R Z188 u67 67),Z6034,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1483,(R Z6898 u122 122),Z1483,Z1483⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7408 u82 82) u122 122),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3881⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R Z6243 u75 75) u83 83),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1818,(R Z7061 u75 75),Z1818,Z1818⟩,⟨Z3032,(R (R Z7593 u83 83) u98 98),Z3032,Z3032⟩,Z5077⟩,⟨⟨Z706,(R (R Z6452 u85 85) u89 89),Z706,Z706⟩,⟨(R (R Z2105 u9 9) u33 33),Z7154,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3392,Z5312⟩,⟨⟨Z1160,Z6747,Z1160,Z1160⟩,⟨Z2332,(R (R (R Z7309 u75 75) u82 82) u89 89),Z2332,Z2332⟩,Z3658,Z5704⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z6098,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1535 32),(R (R Z6929 u75 75) u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u118 (R u114 Z2773 114) 118),(R (R Z7447 u98 98) u116 116),(R u118 (R u114 Z2773 114) 118),(R u118 (R u114 Z2773 114) 118)⟩,Z4779⟩,⟨⟨Z508,(R (R Z6284 u75 75) u122 122),Z508,Z508⟩,⟨(R Z1919 u97 97),(R (R Z7083 u82 82) u85 85),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z3109,(R (R Z7621 u83 83) u116 116),Z3109,Z3109⟩,Z5144⟩,⟨⟨(R Z772 u75 75),(R (R Z6522 u89 89) u122 122),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z2144,(R Z7181 u75 75),Z2144,Z2144⟩,Z3449,Z5412⟩,⟨⟨(R u96 Z1235 96),(R Z6771 u75 75),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2361 48),(R (R Z7330 u75 75) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3710,Z5764⟩⟩,⟨⟨⟨(R u3 Z305 3),Z6138,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1608 96),(R (R Z6971 u85 85) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2810 u51 51),(R (R Z7508 u82 82) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z4927⟩,⟨⟨(R Z616 u75 75),(R Z6328 u116 116),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R Z1972 u98 98),(R (R Z7104 u83 83) u122 122),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z3184 u54 54),(R Z7660 u85 85),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z5189⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6620 u122 122),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u99 Z2217 99),(R Z7219 u83 83),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3506,Z5537⟩,⟨⟨(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R Z6812 u83 83) u116 116),(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2409 48),(R (R (R Z7350 u75 75) u89 89) u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3774,Z5849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1373,(R (R Z6819 u85 85) u98 98),Z1373,Z1373⟩,⟨(R u112 Z2429 112),(R (R (R Z7356 u75 75) u98 98) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3821⟩,⟨⟨(R u3 Z318 3),Z6156,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u32 Z1633 32),(R (R Z6982 u89 89) u98 98),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2833,(R (R Z7521 u82 82) u89 89),Z2833,Z2833⟩,Z4980⟩,⟨⟨Z628,Z6342,Z628,Z628⟩,⟨Z1997,(R Z7110 u85 85),Z1997,Z1997⟩,⟨Z3233,(R Z7669 u85 85),Z3233,Z3233⟩,Z5213⟩,⟨⟨Z989,(R (R Z6662 u116 116) u122 122),Z989,Z989⟩,⟨(R Z2238 u75 75),(R Z7225 u83 83),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3525,Z5559⟩⟩,⟨⟨⟨(R u3 Z150 3),(R Z5982 u85 85),(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u96 Z1446 96),(R Z6866 u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2472 112),(R (R Z7386 u75 75) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3866⟩,⟨⟨Z404,Z6203,Z404,Z404⟩,⟨(R u96 Z1658 96),Z7049,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7578 u83 83) u89 89) u98 98),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z5062⟩,⟨⟨Z669,(R (R Z6408 u83 83) u89 89),Z669,Z669⟩,⟨(R u48 Z2044 48),(R Z7133 u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7747 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5270⟩,⟨⟨Z1057,Z6731,Z1057,Z1057⟩,⟨Z2310,(R (R Z7295 u75 75) u85 85),Z2310,Z2310⟩,Z3618,Z5602⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6048 u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6906 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7416 u83 83),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z4742⟩,⟨⟨Z489,(R (R Z6248 u75 75) u85 85),Z489,Z489⟩,⟨(R u99 Z1851 99),(R Z7067 u75 75),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7606 u83 83) u116 116),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5104⟩,⟨⟨Z735,(R (R Z6472 u85 85) u116 116),Z735,Z735⟩,⟨Z2113,(R Z7167 u122 122),Z2113,Z2113⟩,Z3399,Z5336⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z6754 u98 98),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2340,(R (R (R Z7317 u75 75) u82 82) u122 122),Z2340,Z2340⟩,Z3668,Z5720⟩⟩,⟨⟨⟨Z285,Z6110,Z285,Z285⟩,⟨(R u32 Z1575 32),(R (R Z6948 u82 82) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u118 (R u114 Z2778 114) 118),(R (R (R Z7491 u82 82) u83 83) u98 98),(R u118 (R u114 Z2778 114) 118),(R u118 (R u114 Z2778 114) 118)⟩,Z4854⟩,⟨⟨Z519,(R Z6298 u83 83),Z519,Z519⟩,⟨Z1925,(R (R Z7089 u82 82) u116 116),Z1925,Z1925⟩,⟨(R Z3131 u57 57),(R (R Z7630 u83 83) u122 122),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z5152⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6542 u98 98),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2159,(R Z7187 u75 75),Z2159,Z2159⟩,Z3460,Z5427⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6777 u75 75),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2376 112),(R (R Z7336 u75 75) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3759,Z5788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1380,(R Z6825 u85 85),Z1380,Z1380⟩,⟨(R u112 Z2435 112),(R (R Z7361 u75 75) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3831⟩,⟨⟨(R Z348 u67 67),Z6166,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1645 96),Z7009,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2838 u115 115),(R (R Z7527 u82 82) u98 98),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z5003⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6362 u82 82) u98 98),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u99 Z2010 99),(R (R Z7115 u85 85) u122 122),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z3251,(R Z7684 u85 85),Z3251,Z3251⟩,Z5237⟩,⟨⟨Z999,(R Z6692 u122 122),Z999,Z999⟩,⟨(R u48 Z2255 48),(R Z7230 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3534,Z5569⟩⟩,⟨⟨⟨Z161,Z6004,Z161,Z161⟩,⟨(R u96 Z1457 96),(R Z6885 u75 75),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2479 112),(R (R Z7396 u75 75) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3874⟩,⟨⟨(R u65 Z450 65),(R Z6222 u122 122),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7053 u75 75),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z3005,(R (R Z7584 u83 83) u89 89),Z3005,Z3005⟩,Z5067⟩,⟨⟨Z678,(R (R Z6426 u83 83) u116 116),Z678,Z678⟩,⟨(R u48 Z2050 48),Z7145,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3328,(R Z7765 u98 98),Z3328,Z3328⟩,Z5292⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6737 u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2315,(R Z7300 u75 75),Z2315,Z2315⟩,Z3633,Z5634⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6062 u98 98),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1521 32),(R (R Z6919 u75 75) u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u49 Z2693 49),(R Z7421 u83 83),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z4758⟩,⟨⟨Z497,(R Z6262 u75 75),Z497,Z497⟩,⟨Z1874,(R Z7072 u98 98),Z1874,Z1874⟩,⟨Z3055,(R Z7611 u83 83),Z3055,Z3055⟩,Z5127⟩,⟨⟨Z739,(R Z6488 u85 85),Z739,Z739⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7173 u75 75),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3434,Z5345⟩,⟨⟨(R u32 Z1212 32),Z6762,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2344,(R (R (R Z7321 u75 75) u83 83) u89 89),Z2344,Z2344⟩,Z3679,Z5743⟩⟩,⟨⟨⟨Z294,(R Z6119 u83 83),Z294,Z294⟩,⟨(R u32 Z1580 32),(R Z6963 u83 83),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2787,(R (R Z7497 u82 82) u83 83),Z2787,Z2787⟩,Z4904⟩,⟨⟨(R u3 Z532 3),(R Z6306 u89 89),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R Z1950 u54 54),(R (R Z7095 u83 83) u85 85),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z3155 u117 117),(R (R Z7635 u85 85) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5172⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6558 u98 98) u122 122),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z2183 u98 98) u122 122),(R (R Z7205 u82 82) u98 98),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3491,Z5459⟩,⟨⟨Z1317,(R Z6798 u82 82),Z1317,Z1317⟩,⟨(R u112 Z2386 112),(R (R Z7341 u75 75) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3763,Z5815⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5954,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),(R Z6831 u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2457 48),(R (R Z7374 u75 75) u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3848⟩,⟨⟨Z354,(R Z6178 u82 82),Z354,Z354⟩,⟨(R u96 Z1650 96),(R Z7037 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2866 u54 54),(R (R (R Z7568 u83 83) u85 85) u98 98),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z5016⟩,⟨⟨Z652,(R (R Z6392 u82 82) u122 122),Z652,Z652⟩,⟨(R u99 Z2020 99),(R Z7120 u89 89),(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z3262,(R Z7705 u89 89),Z3262,Z3262⟩,Z5259⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R Z6708 u122 122),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R u112 Z2269 112),(R (R Z7242 u89 89) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3559,Z5581⟩⟩,⟨⟨⟨Z185,(R Z6020 u122 122),Z185,Z185⟩,⟨Z1477,(R Z6891 u98 98),Z1477,Z1477⟩,⟨(R u112 Z2484 112),(R (R Z7401 u82 82) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3878⟩,⟨⟨Z472,(R (R Z6238 u75 75) u82 82),Z472,Z472⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R Z7057 u75 75) u89 89),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7589 u83 83) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z5071⟩,⟨⟨Z695,(R Z6444 u83 83),Z695,Z695⟩,⟨(R u112 Z2067 112),Z7150,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3337,Z7814,Z3337,Z3337⟩,Z5305⟩,⟨⟨(R Z1121 u54 54),(R Z6742 u116 116),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2329,(R Z7305 u75 75),Z2329,Z2329⟩,Z3641,Z5658⟩⟩,⟨⟨⟨Z262,(R Z6090 u122 122),Z262,Z262⟩,⟨(R u32 Z1532 32),(R Z6924 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u49 Z2700 49),(R (R Z7438 u89 89) u116 116),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z4773⟩,⟨⟨Z504,(R Z6278 u75 75),Z504,Z504⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7079 u122 122),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z7617 u83 83),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩,Z5140⟩,⟨⟨Z748,(R Z6502 u89 89),Z748,Z748⟩,⟨Z2138,(R (R Z7177 u75 75) u89 89),Z2138,Z2138⟩,Z3445,Z5379⟩,⟨⟨(R u32 Z1221 32),(R (R Z6767 u75 75) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z7326 u75 75) u83 83) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3703,Z5749⟩⟩,⟨⟨⟨Z298,(R Z6126 u89 89),Z298,Z298⟩,⟨(R u96 Z1604 96),(R (R Z6968 u83 83) u122 122),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2797,(R (R (R Z7501 u82 82) u85 85) u89 89),Z2797,Z2797⟩,Z4912⟩,⟨⟨Z590,Z6322,Z590,Z590⟩,⟨Z1959,(R Z7100 u83 83),Z1959,Z1959⟩,⟨Z3164,(R (R Z7648 u85 85) u98 98),Z3164,Z3164⟩,Z5184⟩,⟨⟨Z894,(R Z6568 u98 98),Z894,Z894⟩,⟨(R (R Z2188 u98 98) u122 122),(R (R Z7215 u83 83) u85 85),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3498,Z5508⟩,⟨⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R Z6808 u83 83) u98 98),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2404 48),(R (R Z7346 u75 75) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3769,Z5836⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z5966 u75 75),Z141,Z141⟩,⟨(R u32 Z1430 32),(R Z6844 u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2465 48),(R Z7379 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3855⟩,⟨⟨Z378,(R Z6190 u89 89),Z378,Z378⟩,⟨(R u96 Z1654 96),(R Z7042 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2959,(R (R Z7574 u83 83) u85 85),Z2959,Z2959⟩,Z5056⟩,⟨⟨Z665,(R (R Z6401 u83 83) u85 85),Z665,Z665⟩,⟨(R u48 Z2032 48),(R (R Z7125 u89 89) u122 122),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7714 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5264⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z6720 u89 89),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u112 Z2280 112),Z7271,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3613,Z5591⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6036,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1484,Z6900,Z1484,Z1484⟩,⟨Z2645,(R (R Z7411 u83 83) u85 85),Z2645,Z2645⟩,Z3886⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z6244 u75 75) u83 83),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1830,(R (R Z7062 u75 75) u116 116),Z1830,Z1830⟩,⟨Z3035,(R (R (R Z7594 u83 83) u98 98) u122 122),Z3035,Z3035⟩,Z5078⟩,⟨⟨Z715,(R (R Z6454 u85 85) u98 98),Z715,Z715⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7155 u122 122),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3393,Z5330⟩,⟨⟨Z1161,(R Z6750 u82 82),Z1161,Z1161⟩,⟨Z2333,(R (R (R Z7310 u75 75) u82 82) u98 98),Z2333,Z2333⟩,Z3661,Z5706⟩⟩,⟨⟨⟨Z276,Z6100,Z276,Z276⟩,⟨(R u96 Z1557 96),(R Z6930 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u118 Z2774 118),(R (R Z7450 u98 98) u122 122),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4831⟩,⟨⟨Z510,(R Z6288 u75 75),Z510,Z510⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7084 u82 82) u89 89),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z3114,(R (R Z7622 u83 83) u116 116),Z3114,Z3114⟩,Z5145⟩,⟨⟨(R Z773 u75 75),(R (R Z6524 u89 89) u122 122),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z2145,(R (R Z7182 u75 75) u116 116),Z2145,Z2145⟩,Z3452,Z5414⟩,⟨⟨(R u96 Z1241 96),(R Z6772 u75 75),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2362 48),(R (R Z7331 u75 75) u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3735,Z5765⟩⟩,⟨⟨⟨Z308,Z6142,Z308,Z308⟩,⟨(R u32 Z1627 32),(R (R Z6972 u85 85) u98 98),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2813 u51 51),(R (R Z7511 u82 82) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z4932⟩,⟨⟨Z617,Z6334,Z617,Z617⟩,⟨Z1977,(R Z7105 u83 83),Z1977,Z1977⟩,⟨(R u118 Z3192 118),(R (R Z7661 u85 85) u116 116),(R u118 Z3192 118),(R u118 Z3192 118)⟩,Z5192⟩,⟨⟨(R u3 Z942 3),Z6624,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u99 Z2223 99),(R Z7220 u83 83),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3517,Z5538⟩,⟨⟨(R (R Z1359 u82 82) u122 122),(R Z6814 u83 83),(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨(R u48 Z2410 48),(R (R Z7351 u75 75) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3793,Z5851⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5870,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1374,(R Z6821 u85 85),Z1374,Z1374⟩,⟨(R u112 Z2432 112),(R (R Z7358 u75 75) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3823⟩,⟨⟨Z320,(R Z6158 u122 122),Z320,Z320⟩,⟨(R u32 Z1636 32),(R Z6985 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7523 u82 82) u98 98),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z4981⟩,⟨⟨Z634,Z6346,Z634,Z634⟩,⟨(R Z1999 u35 35),(R Z7111 u85 85),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z3234,(R (R Z7670 u85 85) u122 122),Z3234,Z3234⟩,Z5217⟩,⟨⟨Z991,(R (R Z6664 u116 116) u122 122),Z991,Z991⟩,⟨(R u48 Z2247 48),(R Z7226 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3528,Z5562⟩⟩,⟨⟨⟨(R u3 Z151 3),(R Z5986 u89 89),(R u3 Z151 3),(R u3 Z151 3)⟩,⟨(R u96 Z1451 96),Z6880,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2475 112),(R Z7393 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3868⟩,⟨⟨Z405,(R Z6210 u116 116),Z405,Z405⟩,⟨Z1723,(R Z7050 u122 122),Z1723,Z1723⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7580 u83 83) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z5063⟩,⟨⟨Z671,(R (R Z6409 u83 83) u98 98),Z671,Z671⟩,⟨(R u48 Z2045 48),(R (R Z7134 u98 98) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7750 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5272⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6732 u75 75),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2312,(R (R Z7296 u75 75) u89 89),Z2312,Z2312⟩,Z3619,Z5603⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6050 u83 83),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6907 u98 98),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7417 u83 83) u116 116),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z4744⟩,⟨⟨Z491,(R (R Z6250 u75 75) u89 89),Z491,Z491⟩,⟨(R u99 Z1853 99),(R Z7068 u82 82),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7608 u83 83),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z5110⟩,⟨⟨Z736,(R Z6480 u85 85),Z736,Z736⟩,⟨Z2122,Z7169,Z2122,Z2122⟩,Z3418,Z5337⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z6757,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2341,(R (R Z7318 u75 75) u82 82),Z2341,Z2341⟩,Z3670,Z5727⟩⟩,⟨⟨⟨Z286,(R Z6114 u82 82),Z286,Z286⟩,⟨(R u32 Z1576 32),(R (R Z6959 u83 83) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u118 (R u114 Z2779 114) 118),(R (R Z7493 u82 82) u83 83),(R u118 (R u114 Z2779 114) 118),(R u118 (R u114 Z2779 114) 118)⟩,Z4861⟩,⟨⟨(R u3 Z520 3),(R Z6299 u83 83),(R u3 Z520 3),(R u3 Z520 3)⟩,⟨Z1931,(R Z7091 u82 82),Z1931,Z1931⟩,⟨Z3134,(R (R Z7631 u83 83) u122 122),Z3134,Z3134⟩,Z5158⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6546 u98 98) u116 116),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2162,(R Z7189 u83 83),Z2162,Z2162⟩,Z3465,Z5430⟩,⟨⟨Z1307,(R Z6778 u75 75),Z1307,Z1307⟩,⟨(R u112 Z2377 112),(R (R (R Z7337 u75 75) u85 85) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3760,Z5796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5895,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R Z6826 u85 85) u122 122),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨(R u112 Z2436 112),(R Z7370 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3832⟩,⟨⟨(R Z349 u67 67),Z6168,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1646 96),Z7018,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R (R Z7528 u82 82) u98 98) u122 122),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z5007⟩,⟨⟨Z645,(R (R Z6378 u82 82) u116 116),Z645,Z645⟩,⟨(R u99 Z2014 99),(R Z7116 u85 85),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z3252,(R Z7687 u85 85),Z3252,Z3252⟩,Z5240⟩,⟨⟨Z1002,Z6696,Z1002,Z1002⟩,⟨(R u48 Z2259 48),(R Z7231 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3553,Z5571⟩⟩,⟨⟨⟨Z180,(R Z6006 u116 116),Z180,Z180⟩,⟨Z1466,(R Z6888 u83 83),Z1466,Z1466⟩,⟨(R u112 Z2480 112),(R Z7397 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3875⟩,⟨⟨(R (R Z455 u75 75) u89 89),(R Z6224 u122 122),(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7054 u75 75) u82 82),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z3006,(R (R (R Z7585 u83 83) u89 89) u122 122),Z3006,Z3006⟩,Z5068⟩,⟨⟨Z679,(R (R Z6428 u83 83) u116 116),Z679,Z679⟩,⟨(R u112 Z2058 112),(R Z7146 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3331,(R Z7797 u116 116),Z3331,Z3331⟩,Z5298⟩,⟨⟨Z1095,(R Z6738 u98 98),Z1095,Z1095⟩,⟨Z2319,(R (R Z7301 u75 75) u116 116),Z2319,Z2319⟩,Z3635,Z5635⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6070,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1522 32),(R (R Z6920 u75 75) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u49 Z2694 49),(R Z7422 u83 83),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4761⟩,⟨⟨Z500,(R Z6263 u75 75),Z500,Z500⟩,⟨Z1879,Z7074,Z1879,Z1879⟩,⟨Z3075,(R (R Z7612 u83 83) u116 116),Z3075,Z3075⟩,Z5133⟩,⟨⟨Z740,(R Z6490 u85 85),Z740,Z740⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7174 u75 75) u82 82),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3436,Z5362⟩,⟨⟨(R u32 Z1215 32),Z6763,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2345,(R (R (R Z7322 u75 75) u83 83) u98 98),Z2345,Z2345⟩,Z3684,Z5744⟩⟩,⟨⟨⟨Z295,(R Z6120 u83 83),Z295,Z295⟩,⟨(R u32 Z1582 32),(R Z6964 u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2789,(R (R (R Z7498 u82 82) u83 83) u122 122),Z2789,Z2789⟩,Z4906⟩,⟨⟨Z565,(R Z6308 u89 89),Z565,Z565⟩,⟨(R u118 Z1953 118),(R (R Z7096 u83 83) u89 89),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7642 u85 85) u89 89),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5173⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6560 u98 98) u122 122),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z2184 u98 98),(R (R Z7209 u82 82) u116 116),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3493,Z5484⟩,⟨⟨Z1325,(R Z6799 u82 82),Z1325,Z1325⟩,⟨(R u112 Z2387 112),(R (R Z7342 u75 75) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3764,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5956,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R Z6832 u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R u48 Z2458 48),(R Z7375 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3849⟩,⟨⟨Z366,(R Z6180 u82 82),Z366,Z366⟩,⟨(R u96 Z1651 96),(R Z7039 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u118 Z2869 118),(R (R Z7570 u83 83) u85 85),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z5022⟩,⟨⟨Z653,(R Z6396 u82 82),Z653,Z653⟩,⟨(R u99 Z2021 99),(R Z7121 u89 89),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z3264,(R (R Z7706 u89 89) u116 116),Z3264,Z3264⟩,Z5260⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z6712,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R u112 Z2273 112),(R Z7249 u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3560,Z5583⟩⟩,⟨⟨⟨Z186,Z6026,Z186,Z186⟩,⟨Z1480,(R Z6895 u116 116),Z1480,Z1480⟩,⟨(R u112 Z2485 112),(R Z7403 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3879⟩,⟨⟨Z475,(R (R Z6241 u75 75) u83 83),Z475,Z475⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R Z7058 u75 75) u98 98),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7590 u83 83) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z5072⟩,⟨⟨Z697,(R Z6448 u83 83),Z697,Z697⟩,⟨(R u112 Z2073 112),Z7151,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3339,(R Z7816 u122 122),Z3339,Z3339⟩,Z5306⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z6744,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2330,(R (R (R Z7307 u75 75) u82 82) u83 83),Z2330,Z2330⟩,Z3654,Z5671⟩⟩,⟨⟨⟨Z263,(R Z6092 u122 122),Z263,Z263⟩,⟨(R u32 Z1533 32),(R Z6925 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u118 (R u114 Z2771 114) 118),(R (R Z7441 u89 89) u122 122),(R u118 (R u114 Z2771 114) 118),(R u118 (R u114 Z2771 114) 118)⟩,Z4774⟩,⟨⟨Z506,(R Z6280 u75 75),Z506,Z506⟩,⟨Z1899,Z7081,Z1899,Z1899⟩,⟨Z3105,(R (R Z7619 u83 83) u116 116),Z3105,Z3105⟩,Z5141⟩,⟨⟨Z749,(R Z6506 u89 89),Z749,Z749⟩,⟨Z2140,(R (R Z7178 u75 75) u98 98),Z2140,Z2140⟩,Z3446,Z5393⟩,⟨⟨(R u96 Z1229 96),(R (R Z6768 u75 75) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2352 48),(R (R Z7328 u75 75) u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3704,Z5752⟩⟩,⟨⟨⟨Z299,(R Z6130 u98 98),Z299,Z299⟩,⟨(R u96 Z1606 96),(R Z6969 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2802,(R (R (R Z7502 u82 82) u85 85) u98 98),Z2802,Z2802⟩,Z4916⟩,⟨⟨Z591,Z6324,Z591,Z591⟩,⟨(R u118 Z1960 118),(R (R Z7101 u83 83) u116 116),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3181,(R (R (R Z7649 u85 85) u98 98) u122 122),Z3181,Z3181⟩,Z5185⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6606 u116 116),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2189,(R (R Z7216 u83 83) u89 89),Z2189,Z2189⟩,Z3500,Z5514⟩,⟨⟨(R (R Z1356 u89 89) u122 122),(R Z6810 u83 83),(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u48 Z2405 48),(R (R (R Z7347 u75 75) u89 89) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3771,Z5838⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5970,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u32 Z1431 32),(R Z6846 u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2466 48),(R (R Z7380 u75 75) u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3856⟩,⟨⟨Z379,(R Z6192 u89 89),Z379,Z379⟩,⟨(R u96 Z1655 96),Z7045,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2962,(R (R (R Z7575 u83 83) u85 85) u122 122),Z2962,Z2962⟩,Z5058⟩,⟨⟨Z666,(R (R Z6402 u83 83) u85 85),Z666,Z666⟩,⟨(R u48 Z2035 48),(R Z7127 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7717 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5265⟩,⟨⟨Z1044,Z6724,Z1044,Z1044⟩,⟨(R u112 Z2285 112),Z7289,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3615,Z5595⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6038 u75 75),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1485,(R Z6903 u82 82),Z1485,Z1485⟩,⟨Z2646,(R (R Z7412 u83 83) u89 89),Z2646,Z2646⟩,Z4733⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6245 u75 75) u85 85),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1832,(R Z7064 u75 75),Z1832,Z1832⟩,⟨Z3044,(R (R Z7595 u83 83) u98 98),Z3044,Z3044⟩,Z5091⟩,⟨⟨Z720,(R (R Z6456 u85 85) u98 98),Z720,Z720⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7157,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3394,Z5332⟩,⟨⟨Z1164,(R Z6751 u83 83),Z1164,Z1164⟩,⟨Z2335,(R (R Z7312 u75 75) u82 82),Z2335,Z2335⟩,Z3663,Z5707⟩⟩,⟨⟨⟨Z281,Z6102,Z281,Z281⟩,⟨(R u96 Z1559 96),(R Z6931 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u118 Z2775 118),(R (R Z7476 u116 116) u122 122),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z4848⟩,⟨⟨Z511,(R Z6290 u75 75),Z511,Z511⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7085 u82 82) u98 98),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z3115,(R (R Z7627 u83 83) u122 122),Z3115,Z3115⟩,Z5146⟩,⟨⟨Z774,(R Z6528 u89 89),Z774,Z774⟩,⟨Z2146,(R Z7184 u75 75),Z2146,Z2146⟩,Z3454,Z5416⟩,⟨⟨Z1255,(R (R Z6773 u75 75) u116 116),Z1255,Z1255⟩,⟨(R u48 Z2363 48),(R (R (R Z7332 u75 75) u85 85) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3750,Z5769⟩⟩,⟨⟨⟨Z309,(R Z6146 u116 116),Z309,Z309⟩,⟨(R u32 Z1628 32),(R Z6975 u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2821,(R (R (R Z7512 u82 82) u89 89) u98 98),Z2821,Z2821⟩,Z4939⟩,⟨⟨Z618,Z6336,Z618,Z618⟩,⟨Z1980,(R Z7106 u83 83),Z1980,Z1980⟩,⟨(R Z3207 u122 122),(R Z7663 u85 85),(R Z3207 u122 122),(R Z3207 u122 122)⟩,Z5197⟩,⟨⟨(R u3 Z944 3),(R Z6632 u116 116),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u99 Z2226 99),(R (R Z7221 u83 83) u116 116),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3521,Z5541⟩,⟨⟨Z1360,(R (R Z6815 u83 83) u122 122),Z1360,Z1360⟩,⟨(R u48 Z2411 48),(R (R Z7352 u75 75) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3794,Z5852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5871,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1375,(R Z6822 u85 85),Z1375,Z1375⟩,⟨(R u112 Z2433 112),(R (R (R Z7359 u75 75) u98 98) u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3829⟩,⟨⟨Z336,(R Z6160 u122 122),Z336,Z336⟩,⟨(R u32 Z1642 32),(R Z6990 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7524 u82 82) u98 98),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z4984⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6348,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u99 Z2004 99),(R (R Z7112 u85 85) u116 116),(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z3235,(R Z7672 u85 85),Z3235,Z3235⟩,Z5230⟩,⟨⟨Z992,(R Z6668 u116 116),Z992,Z992⟩,⟨(R u48 Z2249 48),(R (R Z7227 u85 85) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3531,Z5563⟩⟩,⟨⟨⟨Z158,(R Z5990 u98 98),Z158,Z158⟩,⟨(R u96 Z1452 96),Z6883,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2476 112),(R Z7394 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3869⟩,⟨⟨(R u65 Z437 65),(R Z6212 u116 116),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1733 u33 33) u50 50),Z7051,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7581 u83 83) u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z5064⟩,⟨⟨Z676,(R (R Z6411 u83 83) u98 98),Z676,Z676⟩,⟨(R u48 Z2047 48),(R Z7135 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3318,(R (R Z7751 u98 98) u122 122),Z3318,Z3318⟩,Z5280⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6734 u82 82),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z2313,(R (R Z7297 u75 75) u98 98),Z2313,Z2313⟩,Z3620,Z5618⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6054 u85 85),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1515 u89 89),Z6916,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7419 u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z4751⟩,⟨⟨Z495,(R (R Z6252 u75 75) u89 89),Z495,Z495⟩,⟨(R (R Z1870 u98 98) u116 116),(R Z7069 u83 83),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z3052,(R (R Z7609 u83 83) u122 122),Z3052,Z3052⟩,Z5116⟩,⟨⟨Z737,(R (R Z6482 u85 85) u122 122),Z737,Z737⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7171 u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3420,Z5339⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z6758 u116 116),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2342,(R (R Z7319 u75 75) u82 82),Z2342,Z2342⟩,Z3675,Z5732⟩⟩,⟨⟨⟨Z288,(R Z6116 u82 82),Z288,Z288⟩,⟨(R u32 Z1578 32),(R (R Z6960 u83 83) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u118 Z2780 118),(R (R Z7494 u82 82) u83 83),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z4900⟩,⟨⟨(R u3 Z529 3),(R Z6302 u85 85),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1937,(R (R Z7092 u82 82) u122 122),Z1937,Z1937⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7632 u83 83),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5160⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6548 u98 98) u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2166,(R (R Z7202 u82 82) u83 83),Z2166,Z2166⟩,Z3488,Z5436⟩,⟨⟨Z1315,(R (R Z6794 u82 82) u85 85),Z1315,Z1315⟩,⟨(R u112 Z2378 112),(R (R Z7339 u75 75) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3761,Z5801⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z5930 u116 116),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6828 u85 85),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2437 112),(R (R Z7371 u75 75) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3842⟩,⟨⟨(R Z351 u67 67),(R Z6170 u75 75),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1647 96),Z7020,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2840,(R Z7539 u82 82),Z2840,Z2840⟩,Z5014⟩,⟨⟨Z650,(R (R Z6380 u82 82) u116 116),Z650,Z650⟩,⟨(R u99 Z2015 99),(R Z7117 u85 85),(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z3260,(R (R Z7690 u89 89) u98 98),Z3260,Z3260⟩,Z5247⟩,⟨⟨Z1005,Z6700,Z1005,Z1005⟩,⟨(R u48 Z2260 48),(R (R Z7235 u85 85) u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3555,Z5573⟩⟩,⟨⟨⟨Z183,(R Z6008 u116 116),Z183,Z183⟩,⟨Z1471,(R Z6889 u85 85),Z1471,Z1471⟩,⟨(R u112 Z2482 112),(R (R Z7398 u82 82) u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3876⟩,⟨⟨Z459,Z6230,Z459,Z459⟩,⟨(R u99 Z1796 99),(R (R Z7055 u75 75) u83 83),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7586 u83 83) u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z5069⟩,⟨⟨Z680,(R Z6436 u83 83),Z680,Z680⟩,⟨(R u112 Z2061 112),Z7148,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3333,Z7802,Z3333,Z3333⟩,Z5303⟩,⟨⟨Z1101,Z6740,Z1101,Z1101⟩,⟨Z2326,(R Z7303 u75 75),Z2326,Z2326⟩,Z3637,Z5649⟩⟩,⟨⟨⟨Z247,(R Z6080 u116 116),Z247,Z247⟩,⟨(R u32 Z1523 32),(R (R Z6921 u75 75) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u49 Z2698 49),(R Z7432 u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z4763⟩,⟨⟨Z501,(R Z6266 u75 75),Z501,Z501⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z7076 u116 116),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z3099 u116 116) u122 122),(R Z7614 u83 83),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩,Z5138⟩,⟨⟨Z741,(R Z6492 u85 85),Z741,Z741⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7175 u75 75) u83 83),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3437,Z5368⟩,⟨⟨(R u32 Z1218 32),(R (R Z6765 u75 75) u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2349 48),(R (R Z7324 u75 75) u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3697,Z5745⟩⟩,⟨⟨⟨Z296,(R Z6122 u85 85),Z296,Z296⟩,⟨(R u96 Z1599 96),(R (R Z6965 u83 83) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2795,(R (R Z7499 u82 82) u83 83),Z2795,Z2795⟩,Z4910⟩,⟨⟨Z567,(R Z6310 u98 98),Z567,Z567⟩,⟨Z1954,(R (R Z7097 u83 83) u98 98),Z1954,Z1954⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7644 u85 85) u98 98),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5178⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6564 u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z2186 u98 98) u122 122),(R (R Z7212 u82 82) u122 122),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3495,Z5487⟩,⟨⟨Z1327,(R (R Z6806 u83 83) u85 85),Z1327,Z1327⟩,⟨(R u48 Z2402 48),(R (R (R Z7343 u75 75) u89 89) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3765,Z5832⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5958,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1419 32),(R Z6838 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2461 48),(R Z7376 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3852⟩,⟨⟨Z374,(R Z6186 u85 85),Z374,Z374⟩,⟨(R u96 Z1652 96),(R Z7040 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2891 u116 116),(R (R Z7571 u83 83) u85 85),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z5036⟩,⟨⟨Z660,(R Z6398 u82 82),Z660,Z660⟩,⟨(R u99 Z2022 99),(R (R Z7122 u89 89) u116 116),(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7708 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5261⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R Z6718 u83 83),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R u112 Z2275 112),(R (R Z7251 u98 98) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3561,Z5584⟩⟩,⟨⟨⟨Z187,Z6030,Z187,Z187⟩,⟨Z1482,Z6897,Z1482,Z1482⟩,⟨(R u112 Z2487 112),(R (R Z7405 u82 82) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3880⟩,⟨⟨Z478,(R (R Z6242 u75 75) u83 83),Z478,Z478⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z7060 u75 75),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨Z3031,(R (R (R Z7591 u83 83) u98 98) u116 116),Z3031,Z3031⟩,Z5075⟩,⟨⟨Z702,(R (R Z6450 u85 85) u89 89),Z702,Z702⟩,⟨Z2083,(R Z7152 u116 116),Z2083,Z2083⟩,⟨Z3378,Z7829,Z3378,Z3378⟩,Z5309⟩,⟨⟨Z1148,Z6746,Z1148,Z1148⟩,⟨Z2331,(R (R (R Z7308 u75 75) u82 82) u85 85),Z2331,Z2331⟩,Z3656,Z5692⟩⟩,⟨⟨⟨Z267,Z6096,Z267,Z267⟩,⟨(R u32 Z1534 32),(R (R Z6926 u75 75) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u118 (R u114 Z2772 114) 118),(R Z7446 u98 98),(R u118 (R u114 Z2772 114) 118),(R u118 (R u114 Z2772 114) 118)⟩,Z4775⟩,⟨⟨Z507,(R (R Z6282 u75 75) u122 122),Z507,Z507⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7082 u82 82) u83 83),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z3108,(R (R (R Z7620 u83 83) u116 116) u122 122),Z3108,Z3108⟩,Z5143⟩,⟨⟨Z765,(R Z6520 u89 89),Z765,Z765⟩,⟨Z2141,(R Z7180 u75 75),Z2141,Z2141⟩,Z3447,Z5394⟩,⟨⟨(R u96 Z1232 96),(R (R Z6769 u75 75) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z7329 u75 75) u83 83) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3706,Z5754⟩⟩,⟨⟨⟨Z300,(R Z6132 u98 98),Z300,Z300⟩,⟨(R u96 Z1607 96),(R Z6970 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2807,(R (R Z7505 u82 82) u85 85),Z2807,Z2807⟩,Z4926⟩,⟨⟨(R Z614 u75 75),(R Z6326 u116 116),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u118 Z1966 118),(R Z7103 u83 83),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z3182 u54 54),(R (R Z7651 u85 85) u98 98),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z5186⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6616,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2205,(R (R Z7217 u83 83) u98 98),Z2205,Z2205⟩,Z3505,Z5531⟩,⟨⟨(R (R (R Z1357 u82 82) u89 89) u122 122),(R Z6811 u83 83),(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2407 48),(R (R Z7349 u75 75) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3773,Z5840⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),(R Z5974 u82 82),(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R u32 Z1432 32),(R Z6847 u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2468 48),(R (R Z7384 u75 75) u116 116),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3859⟩,⟨⟨Z380,(R Z6194 u98 98),Z380,Z380⟩,⟨(R u96 Z1656 96),Z7046,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2965,(R (R Z7576 u83 83) u85 85),Z2965,Z2965⟩,Z5059⟩,⟨⟨Z667,(R (R Z6404 u83 83) u85 85),Z667,Z667⟩,⟨(R u48 Z2039 48),(R Z7130 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7722 u89 89) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5266⟩,⟨⟨Z1046,Z6729,Z1046,Z1046⟩,⟨Z2295,(R (R Z7293 u75 75) u82 82),Z2295,Z2295⟩,Z3616,Z5597⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6042,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1486,(R Z6904 u83 83),Z1486,Z1486⟩,⟨Z2647,(R (R Z7413 u83 83) u98 98),Z2647,Z2647⟩,Z4736⟩,⟨⟨Z486,(R (R Z6246 u75 75) u85 85),Z486,Z486⟩,⟨Z1834,(R (R Z7065 u75 75) u122 122),Z1834,Z1834⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7596 u83 83) u98 98),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5097⟩,⟨⟨Z721,(R Z6468 u85 85),Z721,Z721⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7159 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3395,Z5333⟩,⟨⟨Z1167,(R Z6752 u85 85),Z1167,Z1167⟩,⟨Z2338,(R (R Z7313 u75 75) u82 82),Z2338,Z2338⟩,Z3665,Z5710⟩⟩,⟨⟨⟨Z282,(R Z6106 u75 75),Z282,Z282⟩,⟨(R u32 Z1573 32),(R Z6933 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u118 Z2776 118),(R (R (R Z7489 u82 82) u83 83) u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z4850⟩,⟨⟨(R u3 Z517 3),(R Z6294 u82 82),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7087 u82 82),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z3121,(R Z7628 u83 83),Z3121,Z3121⟩,Z5147⟩,⟨⟨(R Z775 u75 75),(R Z6530 u89 89),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z2153,(R (R Z7185 u75 75) u122 122),Z2153,Z2153⟩,Z3455,Z5417⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6775 u75 75),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2364 48),(R (R (R Z7333 u75 75) u85 85) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3756,Z5771⟩⟩,⟨⟨⟨Z310,(R Z6148 u116 116),Z310,Z310⟩,⟨(R u32 Z1629 32),(R (R Z6976 u85 85) u116 116),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2822,(R (R Z7514 u82 82) u89 89),Z2822,Z2822⟩,Z4942⟩,⟨⟨Z621,(R Z6338 u122 122),Z621,Z621⟩,⟨Z1992,(R (R Z7107 u85 85) u89 89),Z1992,Z1992⟩,⟨Z3211,(R (R Z7664 u85 85) u122 122),Z3211,Z3211⟩,Z5203⟩,⟨⟨(R u3 Z953 3),Z6640,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u99 Z2229 99),(R Z7223 u83 83),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3522,Z5547⟩,⟨⟨Z1363,(R Z6816 u83 83),Z1363,Z1363⟩,⟨Z2427,(R (R Z7354 u75 75) u98 98),Z2427,Z2427⟩,Z3799,Z5859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20503 ok20503)
